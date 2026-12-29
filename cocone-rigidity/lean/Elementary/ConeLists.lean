/-
Adapted from Bjørn Kjos-Hanssen's tt-auto, RequestProject/TT, files
GenericList.lean. Apache-2.0. See LICENSE and NOTICE.
Modifications for the elementary-time degrees are described below.
-/
module
public import Elementary.ConeCover

/-!
# Recovering a list under an isomorphism of cones

The two alternating meet computations take place after adjoining the
respective bases. The candidate programs and the measurable meet selector
are the same as in the full degree structure.
-/

@[expose] public section

open Filter Topology OAI.TuringRigidity TT
open TT.Rigidity (Row Rows col col_pack seconds continuous_seconds shift
  continuous_shift open_shift)
open scoped TT.Rigidity Elementary.Lifting
open Elementary.Lifting (Meet sums continuous_sums replaceSums continuous_replaceSums
  replaceSums_self sums_replaceSums perturb Family PairCode ListCode step firsts
  candidate measurable_candidate selector)

namespace Elementary.Cone

variable {a b : EDegree}

/-- The two upper bounds and their meet are transported to the target cone. -/
def Steps (π : Set.Ici a ≃o Set.Ici b) (u : Rows) : Prop :=
  ∀ i, Meet (up π (deg (ojoin (u i).1 (sums u)))) (up π (deg (seconds u)))
    (up π (deg (u i).2))

theorem generic_steps (π : Set.Ici a ≃o Set.Ici b) : ∀ᶠ u in residual Rows, Steps π u := by
  unfold Steps
  refine eventually_countable_forall.mpr fun i => ?_
  refine generic_meet π (continuous_ojoin.comp ((continuous_apply i).fst.prodMk continuous_sums))
    continuous_seconds ?_ ?_
  · intro u
    constructor
    · apply deg_le.mp
      rw [deg_join]
      have he := deg_col i (sums u)
      rw [sums, col_pack] at he
      have h := deg_ox (u i).1 (ox (u i).1 (u i).2)
      rw [ox_left] at h
      exact h.trans (sup_le_sup_left he _)
    · have h := deg_col i (seconds u)
      rw [seconds,col_pack] at h
      exact h
  · intro u V ho hu
    obtain ⟨X, hV, hX⟩ := perturb (continuous_replaceSums u) ho
      (x := sums u) (by rwa [replaceSums_self])
    refine ⟨replaceSums u X, hV, rfl, ?_⟩
    apply deg_le.mp
    rw [sums_replaceSums, deg_join]
    exact sup_le ((deg_ox _ _).trans (sup_le ((deg_col i X).trans (hX _)) le_rfl)) (hX _)

theorem step_correct {π : Set.Ici a ≃o Set.Ici b} {m : Row → Oracle}
    (hs : ∀ A B c, Meet (deg A) (deg B) c → deg (m (A, B)) = c)
    {u : Rows} (hu : Steps π u) {g : Family} {e : PairCode}
    (hd : deg (g e.1 (sums u)) = up π (deg (sums u)))
    (he : deg (g e.2 (seconds u)) = up π (deg (seconds u)))
    (i : ℕ) {X : Oracle} (hx : deg X = up π (deg (u i).1)) :
    deg (step m g e u X) = up π (deg (u i).2) := by
  apply hs
  rw [map_join hx hd, he]
  exact hu i

def Images (π : Set.Ici a ≃o Set.Ici b) (u v : Row) : Prop :=
  deg v.1 = up π (deg u.1) ∧ deg v.2 = up π (deg u.2)

/-- A countable family of Borel maps suffices on a generic sequence. We never
assert that the set where a particular guess is correct is measurable. -/
theorem generic_list {π : Set.Ici a ≃o Set.Ici b} {g : Family} (h : Covers π g) :
    ∃ F : ListCode → Rows → Rows, (∀ e, Measurable (F e)) ∧
      ∀ᶠ u in residual Rows, ∃ e, ∀ i, Images π (u i) (F e u i) := by
  obtain ⟨m, hm, hs⟩ := selector
  refine ⟨candidate m g, measurable_candidate hm h.measurable, ?_⟩
  filter_upwards [generic_steps π, (tendsto_residual_of_isOpenMap continuous_shift
    open_shift).eventually (generic_steps π)] with u hu hv
  obtain ⟨a, ha⟩ := h.guess_image (u 0).1
  obtain ⟨d, hd⟩ := h.guess_image (sums u)
  obtain ⟨e, he⟩ := h.guess_image (seconds u)
  obtain ⟨d', hd'⟩ := h.guess_image (sums (shift u))
  obtain ⟨e', he'⟩ := h.guess_image (seconds (shift u))
  let c : ListCode := (a, (d, e), (d', e'))
  have even := step_correct hs hu (g := g) (e := (d, e)) hd he
  have odd := step_correct hs hv (g := g) (e := (d', e')) hd' he'
  have first : ∀ i, deg (firsts m g c u i) = up π (deg (u i).1) := by
    intro i
    induction i with
    | zero => exact ha
    | succ i ih => exact odd i (even i ih)
  exact ⟨c, fun i => ⟨first i, even i (first i)⟩⟩

end Elementary.Cone
