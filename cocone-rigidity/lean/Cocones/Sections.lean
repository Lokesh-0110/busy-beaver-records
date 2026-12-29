module

public import RequestProject.TT.CategoryQuantifier

/-! The two category section arguments used for independent oracles. -/

public section

open Filter Topology TopologicalSpace

namespace Cocones

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [SecondCountableTopology Y]

private theorem section_open_dense {U : Set (X × Y)} (ho : IsOpen U) (hd : Dense U) :
    ∀ᶠ x in residual X, ∀ᶠ y in residual Y, (x, y) ∈ U := by
  have h : ∀ᶠ x in residual X, ∀ W : countableBasis Y,
      ∃ y ∈ W.val, (x, y) ∈ U := by
    refine eventually_countable_forall.mpr fun W => ?_
    have hw := isOpen_of_mem_countableBasis W.property
    have hw' := nonempty_of_mem_countableBasis W.property
    have hp := isOpenMap_fst (U ∩ Prod.snd ⁻¹' W.val)
      (ho.inter (hw.preimage continuous_snd))
    have hp' : Dense (Prod.fst '' (U ∩ Prod.snd ⁻¹' W.val)) := by
      rw [dense_iff_inter_open]
      intro V hv hv'
      obtain ⟨p, ⟨hx, hy⟩, hu⟩ :=
        hd.inter_open_nonempty (V ×ˢ W.val) (hv.prod hw) (hv'.prod hw')
      exact ⟨p.1, hx, p, ⟨hu, hy⟩, rfl⟩
    filter_upwards [residual_of_dense_open hp hp'] with x hx
    rcases hx with ⟨⟨z, y⟩, ⟨hu, hy⟩, rfl⟩
    exact ⟨y, hy, hu⟩
  filter_upwards [h] with x hx
  have hopen : IsOpen {y : Y | (x, y) ∈ U} :=
    ho.preimage (continuous_const.prodMk continuous_id)
  refine residual_of_dense_open hopen (dense_iff_inter_open.mpr ?_)
  rintro V hv ⟨y, hy⟩
  obtain ⟨W, hw, _, hs⟩ := (isBasis_countableBasis Y).exists_subset_of_mem_open hy hv
  obtain ⟨z, hz, hu⟩ := hx ⟨W, hw⟩
  exact ⟨z, hs hz, hu⟩

/-- A residual relation has residual sections at residually many first arguments. -/
theorem section_residual {P : X → Y → Prop}
    (h : ∀ᶠ p : X × Y in residual (X × Y), P p.1 p.2) :
    ∀ᶠ x in residual X, ∀ᶠ y in residual Y, P x y := by
  obtain ⟨S, ho, hd, hc, hs⟩ := mem_residual_iff.mp h
  have hr := (eventually_countable_ball (l := residual X) hc
    (p := fun x U _ => ∀ᶠ y in residual Y, (x, y) ∈ U)).mpr
    (fun U hu => section_open_dense (ho U hu) (hd U hu))
  filter_upwards [hr] with x hx
  have hy := (eventually_countable_ball (l := residual Y) hc
    (p := fun y U _ => (x, y) ∈ U)).mpr hx
  filter_upwards [hy] with y hxy
  exact hs (show (x, y) ∈ ⋂₀ S from Set.mem_sInter.mpr hxy)

/-- The converse for Borel relations, via approximation of the exceptional set
by an open set up to a meagre error. -/
theorem residual_sections [BaireSpace X] [BaireSpace Y]
    [MeasurableSpace (X × Y)] [BorelSpace (X × Y)] {P : X → Y → Prop}
    (hm : MeasurableSet {p : X × Y | P p.1 p.2})
    (h : ∀ᶠ x in residual X, ∀ᶠ y in residual Y, P x y) :
    ∀ᶠ p : X × Y in residual (X × Y), P p.1 p.2 := by
  obtain ⟨V, hv, he⟩ := hm.compl.baireMeasurableSet.residualEq_isOpen
  rw [Filter.eventuallyEqSet_iff] at he
  have hs : ∀ᶠ x in residual X, ∀ᶠ y in residual Y, ¬ P x y ↔ (x, y) ∈ V :=
    section_residual (P := fun x y => ¬ P x y ↔ (x, y) ∈ V) he
  filter_upwards [he] with p hp
  by_contra hn
  obtain ⟨U, W, hu, hw, hx, hy, huvw⟩ := isOpen_prod_iff.mp hv p.1 p.2 (hp.mp hn)
  obtain ⟨x, hxu, hx₁, hx₂⟩ := TT.Rigidity.hit (h.and hs) hu ⟨_, hx⟩
  obtain ⟨y, hyw, hy₁, hy₂⟩ := TT.Rigidity.hit (hx₁.and hx₂) hw ⟨_, hy⟩
  exact (hy₂.mpr (huvw ⟨hxu, hyw⟩)) hy₁

end Cocones
