import Robust.Loops
import Robust.Parallel

/-!
# Reductions on arbitrary languages

The shared oracle can answer the queries common to both machines. A selector
then makes progress on one of the two private computations. This direction
uses only completeness of the numbering of clocked strategies.
-/
namespace Robust

variable {L : Library} {A B D E X : Lang}

theorem Fast.congrFn {α β : Type} [Data α] [Data β] {f g : α → β} (h : Fast L D f) (he : g = f) : Fast L D g := he.symm ▸ h

theorem fast_sum (hA : Fast L D A) (hB : Fast L D B) : Fast L D (sumL A B) := by
  have step : Fast L D (fun p : Word × Bool × Word =>
      if p.2.1 then B p.2.2 else A p.2.2) :=
    .cond (Fast.fst.comp .snd) (hB.comp (Fast.snd.comp .snd)) (hA.comp (Fast.snd.comp .snd))
  have hh := Fast.wordCase (Fast.ident (α := Word)) (Fast.const false) step
  refine Fast.congrFn hh ?_
  funext x
  match x with
  | [] => rfl
  | true :: _ => rfl
  | false :: _ => rfl

theorem fast_union (hA : Fast L D A) (hB : Fast L D B) : Fast L D (bitUnion A B) := by
  have eq : bitUnion A B = fun w => if A w then true else B w := by
    funext w
    cases h : A w <;> simp [bitUnion, h]
  rw [eq]
  exact .cond hA (.const _) hB

def polyOrder (L : Library) : DegreeOrder (PRed L) sumL where
  refl _ := .ask
  trans h g := Fast.change h g
  lub A B _ := ⟨fun h => ⟨(fast_left A B).change h, (fast_right A B).change h⟩,
    fun h => fast_sum h.1 h.2⟩

theorem run_fast (L : Library) (e : Nat) (D : Lang) : PRed L (L.run e D) D := by
  exact Fast.interact (O := fun p : Word × Word => D p.2) (.next e)
    (Fast.ask.comp .snd) .ident (.pow (L.exponent e))

theorem large_error (hx : ¬ PRed L X D) (e s : Nat) :
    ∃ w : Word, s ≤ w.length ∧ X w ≠ L.run e D w := by
  apply Classical.byContradiction
  intro h
  have agrees (w : Word) (hw : s ≤ w.length) : X w = L.run e D w :=
    Classical.byContradiction fun he => h ⟨w,hw,he⟩
  let F : Lang := fun w => if s ≤ w.length then false else X w
  have ff : Fast L D F := .finite _ s fun w h => if_pos h
  have eq : X = (fun w : Word => if decide (s ≤ w.length) then L.run e D w else F w) := by
    funext w
    by_cases hw : s ≤ w.length
    · simp [hw, agrees w hw]
    · simp [F, hw]
  apply hx
  rw [eq]
  exact Fast.cond (Fast.le.comp (.pair (.const s) .len)) (run_fast L e D) ff

def Choice (L : Library) (D A B : Lang) : Prop :=
  ∃ f : Selector, Fast L D (fun p : Word × Word => f p.1 p.2) ∧
    ∀ x y, Good (A x) (B y) (f x y)

theorem choice_robust (hL : Adequate L) (hc : Choice L D A B) :
    K (PRed L) sumL D A B := by
  obtain ⟨f, hf, good⟩ := hc
  intro Z W dz a b
  obtain ⟨i, hi⟩ := hL.complete a
  obtain ⟨j, hj⟩ := hL.complete b
  let m := clock (L.exponent i)
  let n := clock (L.exponent j)
  have use : Fast L Z (fun x => race (L.strategy i) (L.strategy j) Z f x (m x) (n x)) :=
    .parallel (.next i) (.next j) .ask (hf.change dz) (.pow _) (.pow _)
  have eq : W = (fun x => race (L.strategy i) (L.strategy j) Z f x (m x) (n x)) := by
    funext x
    exact (congrFun hi x).trans (race_correct (S := L.strategy i) (T := L.strategy j)
      (Z := Z) (m := m x) (n := n x) good (congrFun (hi.symm.trans hj) x)).symm
  rwa [eq]

theorem over_base (h : K (PRed L) sumL D A B) :
    K (PRed L) sumL D (sumL A D) (sumL B D) := by
  intro Z W dz l r
  apply h Z W dz
  · exact (polyOrder L).trans l (fast_sum
      (fast_sum (fast_left _ _) (Fast.change dz (fast_right _ _))) (fast_right _ _))
  · exact (polyOrder L).trans r (fast_sum
      (fast_sum (fast_left _ _) (Fast.change dz (fast_right _ _))) (fast_right _ _))

end Robust
