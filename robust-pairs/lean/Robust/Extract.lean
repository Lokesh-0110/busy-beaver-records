import Robust.Loops
import Robust.WordsLoop

/-!
# From robust pairs to computable languages

Apply the order condition with the shared parity oracle. The finite-prefix
argument supplies a fixed machine and table. The algorithm below performs
two simulations and converts their output into one tagged answer.

If neither language is fast, each input on one side must receive its own
answer for some partner. Bounded search over the first few layers of the
word tree gives a monotone certificate of ordinary relative computability.
-/

namespace Robust

variable {L : Library} {D A B : Lang}

private theorem fastDif {α : Type} [Data α] {f g : α → Bool} (hf : Fast L D f) (hg : Fast L D g) :
    Fast L D (fun x => f x != g x) := by
  have h : (fun x => f x != g x) =
      (fun x => if f x then (if g x then false else true) else g x) := by
    funext x
    cases f x <;> cases g x <;> rfl
  rw [h]
  exact .cond hf (.cond hg (.const false) (.const true)) hg

private theorem fastAnd {α : Type} [Data α] {f g : α → Bool} (hf : Fast L D f) (hg : Fast L D g) :
    Fast L D (fun x => f x && g x) := by
  have h : (fun x => f x && g x) = (fun x => if f x then g x else false) := by
    funext x
    cases f x <;> rfl
  rw [h]
  exact .cond hf hg (.const false)

private theorem fastNot {α : Type} [Data α] {f : α → Bool} (hf : Fast L D f) :
    Fast L D (fun x => !(f x)) := by
  have h : (fun x => !(f x)) = (fun x => if f x then false else true) := by
    funext x
    cases f x <;> rfl
  rw [h]
  exact .cond hf (.const false) (.const true)

private theorem coverParity (hL : Adequate L) (k : K (PRed L) sumL D A B)
    (active : Lang) : ∃ e, ∀ w,
      L.run e (sumL D (parityOracle A B active)) w = target A active w := by
  let Z := parityOracle A B active
  let W := sumL D Z
  have valid (C : Lang) : Fast L (sumL C W) active ∧
      Fast L (sumL C W) (fun w => Z (true :: w)) := by
    have hw : Fast L (sumL C W) W := fast_right C W
    have hz : Fast L (sumL C W) Z := (fast_right D Z).change hw
    exact ⟨hz.comp (Fast.cons.comp (.pair (.const false) .ident)),
      hz.comp (Fast.cons.comp (.pair (.const true) .ident))⟩
  have ha : Fast L (sumL A W) A := fast_left A W
  have hb : Fast L (sumL B W) B := fast_left B W
  have hl : Fast L (sumL A W) (target A active) :=
    fastAnd (valid A).1 (Fast.comp ha .leftW)
  have hr : Fast L (sumL B W) (target A active) := by
    rw [funext (target_right A B active)]
    exact fastAnd (valid B).1 (fastDif (valid B).2 (Fast.comp hb .rightW))
  have hd : Fast L W D := fast_left D Z
  obtain ⟨e, eq⟩ := hL.complete (k W (target A active) hd hl hr)
  exact ⟨e, congrFun eq.symm⟩

/-- Hardwire the finite table. A comparison with the single additional
entry handles the chosen input and its proposed parity. -/
private theorem fastPatch {α : Type} [Data α] {F : Lang} (hf : Fast L D F) {u q : α → Word}
    (hu : Fast L D u) (hq : Fast L D q) (b : Bool) :
    Fast L D (fun a => patch F (u a) b (q a)) := by
  have check (tag : Bool) : Fast L D (fun a => decide (q a = tag :: u a)) :=
    Fast.comp .eqW (.pair hq (.comp .cons (.pair (.const tag) hu)))
  have alg := Fast.cond (check false) (.const true)
    (.cond (check true) (.const b) (Fast.comp hf hq))
  simpa only [decide_eq_true_eq, patch] using alg

private theorem fastSim {F : Lang} (hf : Fast L D F) (n e : Nat) (b : Bool) :
    Fast L D (fun p : Word × Word =>
      L.run e (sumL D (patch F (encode p.1 p.2 n) b)) (encode p.1 p.2 n)) := by
  let α := Word × Word
  let u : α → Word := fun p => encode p.1 p.2 n
  let z : α × Word → Bool := fun t => sumL D (patch F (u t.1) b) t.2
  have hu : Fast L D u := .enc n
  have hz : Fast L D z := by
    let β := (α × Word) × Bool × Word
    have hc : Fast L D (fun t : β =>
        if t.2.1 then patch F (u t.1.1) b t.2.2 else D t.2.2) :=
      Fast.cond (.comp .fst .snd)
        (fastPatch hf (.comp hu (.comp .fst .fst)) (.comp .snd .snd) b)
        (.comp .ask (.comp .snd .snd))
    have alg := Fast.wordCase (p := @Prod.snd α Word) .snd (.const false) hc
    have transport {a : α × Word → Bool} (h : Fast L D a) (eq : ∀ t, a t = z t) :
        Fast L D z := (funext eq) ▸ h
    apply transport alg
    intro t
    rcases t with ⟨t, _ | ⟨tag, r⟩⟩
    · rfl
    · cases tag <;> rfl
  exact Fast.interact (S := L.strategy e) (O := z) (x := u)
    (.next e) hz hu (Fast.comp (.pow (L.exponent e)) hu)

/-- Robustness supplies one fast choice function on independent words. -/
theorem extract (hL : Adequate L) (k : K (PRed L) sumL D A B) :
    ∃ f : Selector, Fast L D (fun p : Word × Word => f p.1 p.2) ∧
      ∀ x y, Good (A x) (B y) (f x y) := by
  let run := fun e d z w => L.run e (sumL d z) w
  have localRun : ∀ e Z w, ∃ n, ∀ Z' : Lang,
      (∀ q : Word, q.length < n → Z' q = Z q) → run e D Z' w = run e D Z w :=
    fun e Z w => runS_sum_local _ D Z w _
  obtain ⟨e,n,F,small,choice⟩ := uniform (D := D) (A := A) (B := B) run localRun
    (coverParity hL k)
  let f : Selector := fun x y => answers (run e D (patch F (encode x y n) false) (encode x y n))
    (run e D (patch F (encode x y n) true) (encode x y n))
  have fast := fastSim (L := L) (D := D) (.finite F (n+1) small) n e
  exact ⟨f, Fast.pair (fastDif (fast false) (fast true)) (fast false), choice⟩


/-- Within the budget, look for a left-tagged response. If one exists,
take the disjunction of all the left-tagged bits. They necessarily agree. -/
private def searchLeft (f : Selector) : Cert := fun x t =>
  if (words t).any (fun y => !(f x y).1) then
    some ((words t).any (fun y => !(f x y).1 && (f x y).2))
  else none

private theorem searchFast {f : Selector} (hf : Fast L D (fun p : Word × Word => f p.1 p.2)) :
    Fast L D (fun p : Word × Nat => searchLeft f p.1 p.2) := by
  have pairF : Fast L D (fun p : (Word × Nat) × Word => f p.1.1 p.2) :=
    hf.comp (.pair (Fast.fst.comp .fst) .snd)
  have tag := fastNot (Fast.fst.comp pairF)
  have val := Fast.snd.comp pairF
  have time : Fast L D (@Prod.snd Word Nat) := .snd
  exact Fast.cond (Fast.anyW time tag)
    (Fast.someB.comp (Fast.anyW time (fastAnd tag val))) (.const none)

private theorem searchEq {f : Selector} (hg : ∀ x y, Good (A x) (B y) (f x y))
    (x : Word) (t : Nat) (b : Bool) :
    searchLeft f x t = some b ↔ (∃ y ∈ words t, (f x y).1 = false) ∧ b = A x := by
  unfold searchLeft
  have out (y : Word) (hy : (f x y).1 = false) : (f x y).2 = A x := by
    rcases hg x y with h | h
    · simp [h]
    · simp [h] at hy
  have tag : (words t).any (fun y => !(f x y).1) = true ↔
      ∃ y ∈ words t, (f x y).1 = false := by simp [List.any_eq_true]
  by_cases seen : ∃ y ∈ words t, (f x y).1 = false
  · have val : (words t).any (fun y => !(f x y).1 && (f x y).2) = A x := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true']
      constructor
      · rintro ⟨y, _, hy, bit⟩
        exact (out y hy).symm.trans bit
      · obtain ⟨y, mem, hy⟩ := seen
        exact fun h => ⟨y,mem,hy,(out y hy).trans h⟩
    rw [if_pos (tag.mpr seen), val]
    simp only [Option.some.injEq, seen, true_and]
    exact eq_comm
  · rw [if_neg (mt tag.mp seen)]
    simp [seen]

private theorem wordsGrow {t n : Nat} {w : Word} (le : t ≤ n) (mem : w ∈ words t) :
    w ∈ words n := by
  have h := (Nat.le_log2 (Nat.succ_ne_zero t)).mp ((mem_shortWords w _).mp mem)
  exact (mem_shortWords w _).mpr ((Nat.le_log2 (Nat.succ_ne_zero n)).mpr
    (Nat.le_trans h (Nat.succ_le_succ le)))

/-- Hard-coding an input with no left response would solve the right
language in polynomial time. Thus the left search terminates on each input. -/
private theorem leftRecursive {f : Selector} (hf : Fast L D (fun p : Word × Word => f p.1 p.2))
    (hg : ∀ x y, Good (A x) (B y) (f x y)) (hb : ¬ PRed L B D) : TRed L A D := by
  refine ⟨searchLeft f, searchFast hf, ?_, ?_, ?_⟩
  · intro x t b h
    exact ((searchEq hg x t b).mp h).2
  · intro x t n b le h
    obtain ⟨⟨y,mem,tag⟩, bit⟩ := (searchEq hg x t b).mp h
    exact (searchEq hg x n b).mpr ⟨⟨y,wordsGrow le mem,tag⟩,bit⟩
  intro x
  have response : ∃ y, (f x y).1 = false := by
    apply Classical.byContradiction
    intro none
    apply hb
    have eq : B = fun y => (f x y).2 := by
      funext y
      rcases hg x y with h | h
      · exact False.elim (none ⟨y, by simp [h]⟩)
      · simp [h]
    rw [eq]
    exact Fast.snd.comp (hf.comp (.pair (.const x) .ident))
  obtain ⟨y,tag⟩ := response
  obtain ⟨t, ht⟩ := words_cover y
  exact ⟨t,fun n le => (searchEq hg x n _).mpr ⟨⟨y,ht n le,tag⟩, rfl⟩⟩

/-- Every nontrivial robust pair over D consists of two languages computable
in D, even though the domain of the order contains arbitrary languages. -/
theorem pair_recursive (hL : Adequate L) (k : K (PRed L) sumL D A B)
    (ha : ¬ PRed L A D) (hb : ¬ PRed L B D) : TRed L A D ∧ TRed L B D := by
  obtain ⟨f, hf, hg⟩ := extract hL k
  refine ⟨leftRecursive hf hg hb, ?_⟩
  let g : Selector := fun y x => (!(f x y).1, (f x y).2)
  have fg : Fast L D (fun p : Word × Word => g p.1 p.2) := by
    have h := hf.comp (Fast.pair (.snd (α := Word) (β := Word)) .fst)
    exact Fast.pair (fastNot (Fast.fst.comp h)) (Fast.snd.comp h)
  apply leftRecursive fg _ ha
  intro y x
  rcases hg x y with h | h
  · exact .inr (by simp [g, h])
  · exact .inl (by simp [g, h])

end Robust
