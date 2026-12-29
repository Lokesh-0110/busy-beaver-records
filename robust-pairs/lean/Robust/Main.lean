import Robust.Reduction
import Robust.Split
import Robust.Extract
import Robust.Unbounded

/-!
# Parameter-free definability

A language below a given oracle in ordinary computability is either
polynomial-time reducible to the oracle, or its join with the oracle
splits into two opposite robust pairs. The witnesses in the second case
are the four masks, each joined with the base.
-/

namespace Robust
variable {L : Library} {X D A B : Lang}

theorem choice_iff (hL : Adequate L) : Choice L D A B ↔ K (PRed L) sumL D A B :=
  ⟨choice_robust hL, extract hL⟩

theorem split_of_recursive (hL : Adequate L) (hx : TRed L X D) :
    RepSpec (PRed L) sumL X D := by
  by_cases small : PRed L X D
  · exact .inl small
  obtain ⟨cert, hc, cs, cm, ce⟩ := hx
  let done := doneAt (L.test D) cert
  let M := mask done X
  let U := fun i => sumL (M i) D
  have hard (i : Nat) (hi : i < 4) : PRed L D (U i) ∧ ¬ PRed L (U i) D := by
    refine ⟨fast_right _ _, ?_⟩
    intro h
    have red : Fast L D (M i) := (fast_left (M i) D).change h
    obtain ⟨e, he⟩ := hL.complete red
    exact mask_ne X (L.test D) (fun j => L.run j D) cert cs ce (hL.sound D)
      (hL.eventual D) (large_error small) i hi e he
  have opp (i j : Nat) (h : i+2 = j) : K (PRed L) sumL D (U i) (U j) :=
    over_base (choice_robust hL ⟨pick done cert i j, fast_pick hc i j,
      pick_good X (L.test D) cert cs cm i j h⟩)
  refine .inr ⟨U 0,U 1,U 2,U 3,hard 0 (by decide),hard 1 (by decide),
    hard 2 (by decide),hard 3 (by decide),⟨?_,?_⟩,opp 0 2 rfl,opp 1 3 rfl⟩
  · let W := sumL (sumL (U 0) (U 1)) (sumL (U 2) (U 3))
    have h : Fast L W (sumL (U 0) (U 1)) := fast_left _ _
    have g : Fast L W (sumL (U 2) (U 3)) := fast_right _ _
    have h₀ := (fast_left _ _).change h
    have h₁ := (fast_right _ _).change h
    have h₂ := (fast_left _ _).change g
    have h₃ := (fast_right _ _).change g
    have all : Fast L W (bitUnion (bitUnion (M 0) (M 1)) (bitUnion (M 2) (M 3))) :=
      fast_union (fast_union ((fast_left _ _).change h₀) ((fast_left _ _).change h₁))
        (fast_union ((fast_left _ _).change h₂) ((fast_left _ _).change h₃))
    exact fast_sum (all.congrFn (funext fun w => (mask_union done X w).symm))
      ((fast_right _ _).change h₀)
  · have one (i : Nat) : Fast L (sumL X D) (U i) :=
      fast_sum (fast_mask hc X i) (fast_right _ _)
    exact fast_sum (fast_sum (one 0) (one 1)) (fast_sum (one 2) (one 3))

theorem criterion (hL : Adequate L) (X D : Lang) :
    TRed L X D ↔ RepSpec (PRed L) sumL X D := by
  refine ⟨split_of_recursive hL, ?_⟩
  rintro (h | ⟨a,b,c,e,ha,hb,hc,he,joins,ac,be⟩)
  · exact TRed.of_PRed h
  obtain ⟨ta,tc⟩ := pair_recursive hL ac ha.2 hc.2
  obtain ⟨tb,te⟩ := pair_recursive hL be hb.2 he.2
  exact TRed.pre hL ((polyOrder L).trans (fast_left X D) joins.1)
    ((ta.sum tb).sum (tc.sum te))

/-- The actual two-variable formula on the polynomial-time degree quotient. -/
theorem definability (hL : Adequate L) (x d : (polyOrder L).Degree) :
    parameterFree.Holds (polyOrder L).le (bindTwo x d) ↔
      (polyOrder L).descend (TRed L) x d :=
  (polyOrder L).definable (criterion hL) x d

theorem onLanguages (hL : Adequate L) (X D : Lang) :
    parameterFree.Holds (polyOrder L).le (bindTwo ((polyOrder L).deg X)
      ((polyOrder L).deg D)) ↔ TRed L X D :=
  ((polyOrder L).rep X D).trans (criterion hL X D).symm

theorem withJoin (hL : Adequate L) (x d : (polyOrder L).Degree) :
    joinFormula.EA (polyOrder L).le (polyOrder L).sup x d ↔
      (polyOrder L).descend (TRed L) x d :=
  (polyOrder L).definable_join (criterion hL) x d

theorem recursiveness (hL : Adequate L) (X : Lang) :
    recursiveFormula.Holds (polyOrder L).le (fun _ => (polyOrder L).deg X) ↔
      TRed L X nilLang :=
  (polyOrder L).recursive_rep (criterion hL) X nilLang (fun _ => Fast.const false)

end Robust
