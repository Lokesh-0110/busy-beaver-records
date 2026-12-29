import Robust.Programs

/-!
# The parallel race as a bounded loop

The state holds the two reply histories and the two remaining clocks.
Servicing a query trades one unary clock tick for one reply bit, so the
total width of the state never increases.
-/
namespace Robust

variable {L : Library} {D O : Lang} {f : Selector} {S T : Strategy}

private theorem fastParallelExt {α β : Type} [Data α] [Data β] {g h : α → β}
    (hg : Fast L D g) (he : ∀ p, g p = h p) : Fast L D h :=
  (funext he) ▸ hg

private theorem fastParallelService (hO : Fast L D O)
    (hf : Fast L D (fun p : Word × Word => f p.1 p.2)) :
    Fast L D (fun p : Word × Word => service O f p.1 p.2) := by
  let Q := (Word × Word) × Bool × Word
  have right : Fast L D (fun p : Q × Bool × Word =>
      if p.2.1 then (true, O p.2.2) else f p.1.2.2 p.2.2) :=
    .cond (Fast.fst.comp .snd)
      (.pair (.const true) (hO.comp (Fast.snd.comp .snd)))
      (hf.comp (.pair (Fast.snd.comp (Fast.snd.comp .fst)) (Fast.snd.comp .snd)))
  have privateLeft := Fast.wordCase
    (show Fast L D (fun p : Q => p.1.2) from Fast.snd.comp .fst)
    (.const (true, false)) right
  have left := Fast.cond
    (show Fast L D (fun p : Q => p.2.1) from Fast.fst.comp .snd)
    (.pair (.const false) (hO.comp (Fast.snd.comp .snd))) privateLeft
  have both := Fast.wordCase (.fst (α := Word) (β := Word)) (.const (false, false)) left
  refine fastParallelExt both ?_
  rintro ⟨q, r⟩
  match q, r with
  | [], _ => rfl
  | true :: _, _ => rfl
  | false :: _, [] => rfl
  | false :: _, true :: _ => rfl
  | false :: _, false :: _ => rfl

private theorem fastParallelHead : Fast L D (fun w : Word => w.headD false) := by
  have h := Fast.wordCase (Fast.ident (L := L) (D := D) (α := Word)) (.const false)
    (Fast.fst.comp .snd)
  refine fastParallelExt h ?_
  intro w
  cases w <;> rfl

private abbrev RaceState := Word × Word × Nat × Nat
private abbrev RaceInput := Word × Nat × RaceState

private def raceStep (S T : Strategy) (O : Lang) (f : Selector) (p : RaceInput) :
    Bool × Bool × RaceState :=
  let s := p.2.2
  if decide (s.2.2.1 = 0) then (true, false, s) else
  if decide (s.2.2.2 = 0) then (true, false, s) else
  let a := S p.1 s.1
  let b := T p.1 s.2.1
  if a.1 then (true, a.2.headD false, s) else
  if b.1 then (true, b.2.headD false, s) else
  let z := service O f a.2 b.2
  if z.1 then (false, false, s.1, z.2 :: s.2.1, s.2.2.1, s.2.2.2.pred)
  else (false, false, z.2 :: s.1, s.2.1, s.2.2.1.pred, s.2.2.2)

private theorem fastRaceStep
    (hS : Fast L D (fun p : Word × Word => S p.1 p.2))
    (hT : Fast L D (fun p : Word × Word => T p.1 p.2))
    (hO : Fast L D O) (hf : Fast L D (fun p : Word × Word => f p.1 p.2)) :
    Fast L D (raceStep S T O f) := by
  have s : Fast L D (fun p : RaceInput => p.2.2) := Fast.snd.comp .snd
  have u := Fast.fst.comp s
  have v := Fast.fst.comp (Fast.snd.comp s)
  have m := Fast.fst.comp (Fast.snd.comp (Fast.snd.comp s))
  have n := Fast.snd.comp (Fast.snd.comp (Fast.snd.comp s))
  have a := hS.comp (.pair .fst u)
  have b := hT.comp (.pair .fst v)
  have z := (fastParallelService hO hf).comp (.pair (Fast.snd.comp a) (Fast.snd.comp b))
  have ans := Fast.snd.comp z
  have stop := (Fast.const true).pair ((Fast.const false).pair s)
  have advanceRight := u.pair ((Fast.cons.comp (ans.pair v)).pair (m.pair (Fast.pred.comp n)))
  have advanceLeft := (Fast.cons.comp (ans.pair u)).pair (v.pair ((Fast.pred.comp m).pair n))
  exact Fast.cond (Fast.eqN.comp (m.pair (.const 0))) stop <|
    Fast.cond (Fast.eqN.comp (n.pair (.const 0))) stop <|
    Fast.cond (Fast.fst.comp a)
      (.pair (.const true) ((fastParallelHead.comp (Fast.snd.comp a)).pair s)) <|
    Fast.cond (Fast.fst.comp b)
      (.pair (.const true) ((fastParallelHead.comp (Fast.snd.comp b)).pair s)) <|
    Fast.cond (Fast.fst.comp z)
      (.pair (.const false) (.pair (.const false) advanceRight))
      (.pair (.const false) (.pair (.const false) advanceLeft))

private theorem raceStep_width (x : Word) (i : Nat) (s : RaceState) :
    Data.width (raceStep S T O f (x,i,s)).2.2 ≤ Data.width s := by
  obtain ⟨u,v,m,n⟩ := s
  simp only [raceStep, decide_eq_true_eq]
  repeat' first | split | (simp [Nat.pred_eq_sub_one] <;> omega)

private theorem loopRun_race (x : Word) (i : Nat) (u v : Word) (m n k : Nat) :
    loopRun (raceStep S T O f) (fun _ => false) x i (u,v,m,n) k =
    raceLoop S T O f x u v m n k := by
  induction k generalizing i u v m n with
  | zero => rfl
  | succ k ih =>
    simp only [loopRun, raceStep, raceLoop, decide_eq_true_eq, Nat.pred_eq_sub_one]
    by_cases hm : m = 0
    · simp [hm]
    by_cases hn : n = 0
    · simp [hn]
    simp only [hm, hn, or_self, if_false]
    repeat' first | rfl | apply ih | split

theorem Fast.parallel {S T : Strategy} {O : Lang} {f : Selector} {m n : Word → Nat} :
    Fast L D (fun p : Word × Word => S p.1 p.2) →
    Fast L D (fun p : Word × Word => T p.1 p.2) → Fast L D O →
    Fast L D (fun p : Word × Word => f p.1 p.2) → Fast L D m → Fast L D n →
    Fast L D (fun x => race S T O f x (m x) (n x)) := by
  intro hS hT hO hf hm hn
  have start : Fast L D (fun x => (([] : Word), ([] : Word), m x, n x)) :=
    .pair (.const []) (.pair (.const []) (.pair hm hn))
  have fuel := Fast.add.comp ((Fast.add.comp (hm.pair hn)).pair (.const 1))
  have h := Fast.loop (fastRaceStep hS hT hO hf) (.const false) start fuel
    (fun x i s _ => Nat.le_trans (raceStep_width x i s) (by omega))
  simp only [loopRun_race] at h
  exact h

end Robust
