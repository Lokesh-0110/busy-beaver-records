/-
Adapted from Bjørn Kjos-Hanssen's RequestProject/TT/CompareRows.lean,
Apache-2.0. See LICENSE and NOTICE.
Modified to compare ordinary Turing degrees only at admitted inputs.
-/
module

public import Cocones.Translated
public import RequestProject.TT.CompareRows

/-!
# Eliminating the labels on a cocone

Switch one free row from an admitted label to zero. This yields a single
Borel map, row and test region valid on every admitted argument.
-/

@[expose] public section

open Filter Topology OAI.TuringRigidity TT
open TT.Rigidity (Rows Label Labels Space label move continuous_move switchRow switch_spec
  free_region descend)
open scoped TT.Rigidity

namespace Cocones

def compares (F : Rows → Rows) (j : ℕ) (X : Oracle) (u : Rows) (Y : Oracle) : Prop :=
  TestMeet (F u j) (F (move j X u) j) (degree Y)

theorem mCompares {Ω : Type} [MeasurableSpace Ω] {F : Rows → Rows} (hf : Measurable F)
    (j : ℕ) {x y : Ω → Oracle} {u : Ω → Rows}
    (hx : Measurable x) (hu : Measurable u) (hy : Measurable y) :
    MeasurableSet {w | compares F j (x w) (u w) (y w)} := by
  have h : Measurable fun w => move j (x w) (u w) := by
    simpa only [Function.comp_def] using (continuous_move j).measurable.comp (hx.prodMk hu)
  exact mTestMeet (a := fun w => F (u w) j) (b := fun w => F (move j (x w) (u w)) j)
    ((measurable_pi_apply j).comp (hf.comp hu))
    ((measurable_pi_apply j).comp (hf.comp h)) hy

variable {a b : Deletion} {π : kept a ≃o kept b}

theorem compare_at {p : Oracle → Oracle} {F K : Rows → Rows} {w : Space}
    {X : Oracle} {j : ℕ} (hx : w.2 j = ⟨X⟩)
    (ha : degree X ∈ kept a) (h : Tests a p F K w) (h' : Tests a p F K (switchRow j X w)) :
    compares F j X w.1 (p X) := by
  obtain ⟨hz, he⟩ := switch_spec hx
  have h₁ := (h j).1
  have h₂ := (h' j).2 hz
  rw [he] at h₂
  have hl : label j w = X := congrArg Label.val hx
  rw [hl] at h₁
  unfold compares TestMeet
  have eq : (switchRow j X w).1 = move j X w.1 := rfl
  rw [eq] at h₂
  unfold TestMeet at h₁
  rw [degree_ojoin, degree_ojoin, h₂.1, h₂.2]
  exact (by simpa only [degree_ojoin] using h₁ ha)

/-- A fixed Borel map, row and open set work for every admitted X.
The exceptional meager set of lists may depend on X. -/
theorem compare_all {g : Family} (ha : (⊥ : Degree) ∈ kept a) (h : Covers π g)
    {p : Oracle → Oracle} (hp : ∀ X, degree X ∈ kept a → degree (p X) = act π (degree X)) :
    ∃ F : Rows → Rows, Measurable F ∧ ∃ j, ∃ V : Set Rows, IsOpen V ∧ V.Nonempty ∧
      ∀ X, degree X ∈ kept a → ∀ᶠ u in residual Rows, u ∈ V → compares F j X u (p X) := by
  obtain ⟨F, K, hf, O, P, ho, ho', hp₁, hp₂, ht⟩ := fixed_tests ha h hp
  obtain ⟨V, hv, hv', vo, m, hm⟩ := free_region ho ho'
  obtain ⟨Q, hq, ⟨s, hs⟩, qp, n, hn⟩ := free_region hp₁ hp₂
  let j := max m n
  refine ⟨F, hf, j, V, hv, hv', fun X hX => ?_⟩
  let R : Set Labels := Q ∩ {t | t j = ⟨X⟩}
  have hr : IsOpen R := hq.inter
    ((isOpen_discrete ({Label.mk X} : Set Label)).preimage (continuous_apply (A := fun _ : ℕ => Label) j))
  have hr' : R.Nonempty := ⟨_, hn j (le_max_right _ _) s hs ⟨X⟩, Function.update_self _ _ _⟩
  refine descend hv hr hr' (s := {u | compares F j X u (p X)})
    (mCompares hf j measurable_const measurable_id measurable_const) ?_
  have hs' := (tendsto_residual_of_isOpenMap (switchRow j X).continuous
    (switchRow j X).isOpenMap).eventually ht
  filter_upwards [ht, hs'] with w hw hw' hmem
  have hvw := hmem.1
  obtain ⟨hqw, hx⟩ := hmem.2
  exact compare_at hx hX (hw ⟨vo hvw, qp hqw⟩) (hw'
    ⟨vo (hm j (le_max_left _ _) w.1 hvw _), qp (hn j (le_max_right _ _) w.2 hqw _)⟩)

end Cocones
