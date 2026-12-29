module
public import Cocones.Mask
public import Cocones.Selection
public import Cocones.Recovery

/-!
# Rigidity after deleting countably many principal upper cones

No measurability, extension, or join-preservation hypothesis on the order
isomorphism. The deleted cones include their bases and may be redundant.
Both the empty order and the whole degree structure are covered.
-/

@[expose] public section

open OAI.TuringRigidity

namespace Cocones

section
variable {a b : Deletion}

theorem borel_lift (ha : (⊥ : Degree) ∈ kept a) (hb : (⊥ : Degree) ∈ kept b)
    (e : kept a ≃o kept b) : Lift e := by
  obtain ⟨_,h⟩ := exists_cover hb e
  exact h.lift ha

private theorem kept_iso_apply_val (e : kept a ≃o kept b) (x : kept a) :
    (e x).val = x.val := by
  have ha : (⊥ : Degree) ∈ kept a := lower x.property bot_le
  have hb : (⊥ : Degree) ∈ kept b := lower (e x).property bot_le
  have h := image_ge hb ha e.symm (borel_lift hb ha e.symm) (e x)
  rw [e.symm_apply_apply] at h
  exact le_antisymm h (image_ge ha hb e (borel_lift ha hb e) x)

end

variable {S T : Set Degree}

/-- Every order isomorphism fixes every surviving degree. -/
theorem survivors_iso_apply_val (hs : S.Countable) (ht : T.Countable)
    (e : survivors S ≃o survivors T) (x : survivors S) : (e x).val = x.val :=
  kept_iso_apply_val (a := ⟨S,hs⟩) (b := ⟨T,ht⟩) e x

theorem survivors_eq (hs : S.Countable) (ht : T.Countable)
    (e : survivors S ≃o survivors T) : survivors S = survivors T := by
  ext x
  constructor
  · intro h
    have he : (e ⟨x,h⟩).val = x := survivors_iso_apply_val hs ht e _
    exact he ▸ (e ⟨x,h⟩).property
  · intro h
    have he : (e.symm ⟨x,h⟩).val = x := survivors_iso_apply_val ht hs e.symm _
    exact he ▸ (e.symm ⟨x,h⟩).property

theorem survivors_orderIso_iff (hs : S.Countable) (ht : T.Countable) :
    Nonempty (survivors S ≃o survivors T) ↔ survivors S = survivors T := by
  constructor
  · rintro ⟨e⟩
    exact survivors_eq hs ht e
  · intro h
    rw [h]
    exact ⟨OrderIso.refl _⟩

/-- In terms of the bases, the exact condition is mutual coinitiality. -/
theorem survivors_orderIso_iff_coinitial (hs : S.Countable) (ht : T.Countable) :
    Nonempty (survivors S ≃o survivors T) ↔
      (∀ s ∈ S, ∃ t ∈ T, t ≤ s) ∧ (∀ t ∈ T, ∃ s ∈ S, s ≤ t) := by
  rw [survivors_orderIso_iff hs ht]
  have f {A B : Set Degree} (h : survivors A = survivors B) (d : Degree) (hd : d ∈ A) :
      ∃ b ∈ B, b ≤ d := by
    by_contra! hn
    have hx : d ∈ survivors B := hn
    rw [← h] at hx
    exact hx _ hd le_rfl
  constructor
  · intro h
    exact ⟨f h, f h.symm⟩
  · rintro ⟨h,k⟩
    ext x
    constructor
    · intro hx t ht'
      obtain ⟨s,hs',hst⟩ := k t ht'
      exact fun l => hx s hs' (hst.trans l)
    · intro hx s hs'
      obtain ⟨t,ht',hts⟩ := h s hs'
      exact fun l => hx t ht' (hts.trans l)

theorem survivors_rigidity (hs : S.Countable) (e : survivors S ≃o survivors S) :
    e = OrderIso.refl _ := by
  ext x
  exact survivors_iso_apply_val hs hs e x

variable {a b : Degree}

/-- The one-cone specialization. -/
theorem iso_apply_val (e : cc a ≃o cc b) (x : cc a) : (e x).val = x.val := by
  have h {U V : Set Degree} (hu : survivors {a} = U) (hv : survivors {b} = V) :
      ∀ (f : U ≃o V) (y : U), (f y).val = y.val := by
    subst U V
    exact survivors_iso_apply_val (Set.countable_singleton a) (Set.countable_singleton b)
  exact h (survivors_singleton a) (survivors_singleton b) e x

theorem domain_eq (e : cc a ≃o cc b) : cc a = cc b := by
  ext x
  constructor
  · intro h
    have he : (e ⟨x,h⟩).val = x := iso_apply_val e _
    exact he ▸ (e ⟨x,h⟩).property
  · intro h
    have he : (e.symm ⟨x,h⟩).val = x := iso_apply_val e.symm _
    exact he ▸ (e.symm ⟨x,h⟩).property

/-- The empty cocone at bottom is allowed too. -/
theorem cocones_orderIso_iff (a b : Degree) : Nonempty (cc a ≃o cc b) ↔ a = b := by
  constructor
  · rintro ⟨e⟩
    have h := domain_eq e
    apply le_antisymm
    · by_contra hn
      have h' : b ∈ cc a := hn
      rw [h] at h'
      exact h' le_rfl
    · by_contra hn
      have h' : a ∈ cc b := hn
      rw [← h] at h'
      exact h' le_rfl
  · rintro rfl
    exact ⟨OrderIso.refl _⟩

theorem rigidity (a : Degree) (e : cc a ≃o cc a) : e = OrderIso.refl _ := by
  ext x
  exact iso_apply_val e x

open TT.Rigidity (hit col)

/-- Schweber's existence question, including the nonzero requirements. -/
theorem schweber : ∃ a b : Degree, a ≠ ⊥ ∧ b ≠ ⊥ ∧ ¬Nonempty (cc a ≃o cc b) := by
  obtain ⟨G,_,h⟩ := hit generic_independent isOpen_univ Set.univ_nonempty
  refine ⟨degree (col 0 G), degree (col 1 G), ?_, ?_, ?_⟩
  · exact fun e => h 0 (e.le.trans bot_le)
  · exact fun e => h 1 (e.le.trans bot_le)
  · rw [cocones_orderIso_iff]
    intro he
    apply h 0
    rw [he]
    exact preserve_bit G (omitBit 0) 1 rfl

end Cocones
