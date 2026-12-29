/-
Adapted from Bjørn Kjos-Hanssen's tt-auto, RequestProject/TT, files
GenericList.lean. Apache-2.0. See LICENSE and NOTICE.
Modifications for the elementary-time degrees are described below.
-/
module
public import Elementary.LiftBase

/-!
# Recovering a list by XOR
A shifted list and an unshifted one suffice. The array operations use
only coordinatewise XOR and the column operations on oracle degrees.
-/

@[expose] public section

open Filter Topology OAI.TuringRigidity TT
open TT.Rigidity (Row Rows pack col col_pack seconds continuous_seconds shift
  continuous_shift open_shift mJoin)
open scoped TT.Rigidity

namespace Elementary.Lifting

def sums (u : Rows) : Oracle := pack fun i => ox (u i).1 (u i).2
theorem continuous_sums : Continuous sums := by
  unfold sums pack
  exact continuous_pi fun n => (continuous_apply n.unpair.2).comp
    (continuous_ox (continuous_apply n.unpair.1).fst (continuous_apply n.unpair.1).snd)

/-- Vary all the sums, fixing every second entry. -/
def replaceSums (u : Rows) (X : Oracle) : Rows :=
  fun i => (ox (col i X) (u i).2, (u i).2)

theorem continuous_replaceSums (u : Rows) : Continuous (replaceSums u) := by
  refine continuous_pi fun i => Continuous.prodMk ?_ continuous_const
  exact continuous_ox (continuous_pi fun _ => continuous_apply _) continuous_const

theorem replaceSums_self (u : Rows) : replaceSums u (sums u) = u := by
  funext i
  simp only [replaceSums, sums, col_pack, ox_cancel]

theorem sums_replaceSums (u : Rows) (X : Oracle) : sums (replaceSums u X) = X := by
  funext n
  simp only [sums, pack, replaceSums, ox_cancel, col, Nat.pair_unpair]

/-- The even steps in the alternating join/meet recurrence. -/
def Steps (u : Rows) : Prop :=
  ∀ i, Meet (deg (ojoin (u i).1 (sums u))) (deg (seconds u)) (deg (u i).2)

theorem generic_steps : ∀ᶠ u in residual Rows, Steps u := by
  unfold Steps
  refine eventually_countable_forall.mpr fun i => ?_
  refine generic_meet (continuous_ojoin.comp ((continuous_apply i).fst.prodMk continuous_sums))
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

abbrev PairCode := Code × Code
abbrev ListCode := Code × PairCode × PairCode

/-- Run one join/meet step with guesses for the two parameters. -/
def step (m : Row → Oracle) (g : Family) (e : PairCode) (u : Rows) (X : Oracle) : Oracle :=
  m (ojoin X (g e.1 (sums u)), g e.2 (seconds u))

theorem mStep {m : Row → Oracle} (hm : Measurable m)
    {g : Family} (hg : ∀ e, Measurable (g e)) (e : PairCode)
    {u : Rows → Rows} {X : Rows → Oracle} (hu : Measurable u) (hX : Measurable X) :
    Measurable fun v => step m g e (u v) (X v) :=
  hm.comp ((mJoin hX ((hg e.1).comp (continuous_sums.measurable.comp hu))).prodMk
    ((hg e.2).comp (continuous_seconds.measurable.comp hu)))

theorem step_correct {π : EDegree ≃o EDegree} {m : Row → Oracle}
    (hs : ∀ A B c, Meet (deg A) (deg B) c → deg (m (A, B)) = c)
    {u : Rows} (hu : Steps u) {g : Family} {e : PairCode}
    (hd : deg (g e.1 (sums u)) = π (deg (sums u)))
    (he : deg (g e.2 (seconds u)) = π (deg (seconds u)))
    (i : ℕ) {X : Oracle} (hx : deg X = π (deg (u i).1)) :
    deg (step m g e u X) = π (deg (u i).2) := by
  apply hs
  rw [map_join hx hd, he]
  exact (hu i).map π

def firsts (m : Row → Oracle) (g : Family) (e : ListCode) (u : Rows) : ℕ → Oracle
  | 0 => g e.1 (u 0).1
  | i+1 => step m g e.2.2 (shift u) (step m g e.2.1 u (firsts m g e u i))

def candidate (m : Row → Oracle) (g : Family) (e : ListCode) (u : Rows) : Rows :=
  fun i => (firsts m g e u i, step m g e.2.1 u (firsts m g e u i))

theorem measurable_candidate {m : Row → Oracle} (hm : Measurable m)
    {g : Family} (hg : ∀ e, Measurable (g e)) (e : ListCode) :
    Measurable (candidate m g e) := by
  have h : ∀ i, Measurable fun u => firsts m g e u i := by
    intro i
    induction i with
    | zero => exact (hg e.1).comp (continuous_apply 0).fst.measurable
    | succ i ih =>
      exact mStep hm hg e.2.2 continuous_shift.measurable (mStep hm hg e.2.1 measurable_id ih)
  exact Measurable.of_eval fun i => (h i).prodMk (mStep hm hg e.2.1 measurable_id (h i))

def Images (π : EDegree ≃o EDegree) (a b : Row) : Prop :=
  deg b.1 = π (deg a.1) ∧ deg b.2 = π (deg a.2)

/-- A countable family of Borel maps suffices on a generic sequence. We never
assert that the set where a particular guess is correct is measurable. -/
theorem generic_list {π : EDegree ≃o EDegree} {g : Family} (h : Covers π g) :
    ∃ F : ListCode → Rows → Rows, (∀ e, Measurable (F e)) ∧
      ∀ᶠ u in residual Rows, ∃ e, ∀ i, Images π (u i) (F e u i) := by
  obtain ⟨m, hm, hs⟩ := selector
  refine ⟨candidate m g, measurable_candidate hm h.measurable, ?_⟩
  filter_upwards [generic_steps, (tendsto_residual_of_isOpenMap continuous_shift
    open_shift).eventually generic_steps] with u hu hv
  obtain ⟨a, ha⟩ := h.guess_image (u 0).1
  obtain ⟨d, hd⟩ := h.guess_image (sums u)
  obtain ⟨e, he⟩ := h.guess_image (seconds u)
  obtain ⟨d', hd'⟩ := h.guess_image (sums (shift u))
  obtain ⟨e', he'⟩ := h.guess_image (seconds (shift u))
  let c : ListCode := (a, (d, e), (d', e'))
  have even := step_correct hs hu (g := g) (e := (d, e)) hd he
  have odd := step_correct hs hv (g := g) (e := (d', e')) hd' he'
  have first : ∀ i, deg (firsts m g c u i) = π (deg (u i).1) := by
    intro i
    induction i with
    | zero => exact ha
    | succ i ih => exact odd i (even i ih)
  exact ⟨c, fun i => ⟨first i, even i (first i)⟩⟩

end Elementary.Lifting
