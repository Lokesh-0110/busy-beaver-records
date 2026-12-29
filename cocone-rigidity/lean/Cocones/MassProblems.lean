module

public import Cocones.Muchnik

/-! # The presentation by mass problems

We include all sets of binary oracles, including the empty mass problem.
The quantifiers allow the solution of P and the reduction to depend on the
given solution of Q.
-/

@[expose] public section

open OAI.TuringRigidity

namespace Cocones.Muchnik

/-- Muchnik (weak) reducibility. -/
def Weak (P Q : Set Oracle) : Prop := ∀ Y ∈ Q, ∃ X ∈ P, Reduces X Y

/-- The Turing degrees that can solve P. -/
def upset (P : Set Oracle) : UpperSet Degree where
  carrier := {d | ∃ X ∈ P, degree X ≤ d}
  upper' := by
    rintro x y hxy ⟨X, hx, h⟩
    exact ⟨X, hx, h.trans hxy⟩

theorem upset_le_iff (P Q : Set Oracle) : upset P ≤ upset Q ↔ Weak P Q := by
  constructor
  · exact fun h Y hy => h (show degree Y ∈ upset Q from ⟨Y, hy, le_rfl⟩)
  · rintro h d ⟨Y, hy, hd⟩
    obtain ⟨X, hx, hxy⟩ := h Y hy
    exact ⟨X, hx, (show degree X ≤ degree Y from hxy).trans hd⟩

theorem upset_surjective : Function.Surjective upset := by
  intro U
  refine ⟨{X | degree X ∈ U}, SetLike.ext fun d => ?_⟩
  constructor
  · rintro ⟨X, hx, h⟩
    exact U.upper h hx
  · intro h
    obtain ⟨X, rfl⟩ := degree_surjective d
    exact ⟨X, h, le_rfl⟩

theorem upset_singleton (A : Oracle) : upset {A} = UpperSet.Ici (degree A) := by
  apply SetLike.ext
  intro d
  change (∃ X ∈ ({A} : Set Oracle), degree X ≤ d) ↔ degree A ≤ d
  simp

instance : IsPreorder (Set Oracle) Weak where
  refl P := (upset_le_iff P P).mp le_rfl
  trans P Q R h k :=
    (upset_le_iff P R).mp (((upset_le_iff P Q).mpr h).trans ((upset_le_iff Q R).mpr k))

/-- The quotient by mutual Muchnik reducibility. -/
def MassDegree := Antisymmetrization (Set Oracle) Weak

instance : PartialOrder MassDegree :=
  @instPartialOrderAntisymmetrization (Set Oracle)
    { le := Weak
      lt P Q := Weak P Q ∧ ¬ Weak Q P
      lt_iff_le_not_ge _ _ := Iff.rfl
      le_refl := fun P => (upset_le_iff P P).mp le_rfl
      le_trans := fun P Q R h k =>
        (upset_le_iff P R).mp (((upset_le_iff P Q).mpr h).trans ((upset_le_iff Q R).mpr k)) }

def massDegree (P : Set Oracle) : MassDegree := toAntisymmetrization Weak P

theorem massDegree_le_iff (P Q : Set Oracle) : massDegree P ≤ massDegree Q ↔ Weak P Q :=
  Iff.rfl

theorem massDegree_surjective : Function.Surjective massDegree :=
  fun d => ⟨ofAntisymmetrization Weak d, toAntisymmetrization_ofAntisymmetrization _ d⟩

def represented : MassDegree → UpperSet Degree :=
  Quotient.lift (s := AntisymmRel.setoid (Set Oracle) Weak) upset
    (fun P Q h => le_antisymm ((upset_le_iff P Q).mpr h.1) ((upset_le_iff Q P).mpr h.2))

theorem represented_le_iff (d e : MassDegree) : represented d ≤ represented e ↔ d ≤ e := by
  obtain ⟨P, rfl⟩ := massDegree_surjective d
  obtain ⟨Q, rfl⟩ := massDegree_surjective e
  exact upset_le_iff P Q

/-- The usual identification of Muchnik degrees with upsets of Turing degrees. -/
noncomputable def representation : MassDegree ≃o UpperSet Degree :=
  OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff represented represented_le_iff) (by
    intro U
    obtain ⟨P, rfl⟩ := upset_surjective U
    exact ⟨massDegree P, rfl⟩)

theorem representation_singleton (A : Oracle) :
    representation (massDegree {A}) = UpperSet.Ici (degree A) :=
  upset_singleton A

/-! ## Countable mass problems

Only the upper endpoints are required to have countable presentations.
The intervals themselves contain arbitrary Muchnik degrees below them.
-/

abbrev ProblemInterval (P : Set Oracle) := Set.Iic (massDegree P)

variable {P Q : Set Oracle}

theorem upset_generated (hp : P.Countable) : Upsets.Generated (upset P) := by
  refine ⟨degree '' P, hp.image degree, ?_⟩
  ext x
  change (¬ ∃ X ∈ P, degree X ≤ x) ↔ ∀ d ∈ degree '' P, ¬ d ≤ x
  simp

noncomputable def problemRepresentation (P : Set Oracle) :
    ProblemInterval P ≃o Upsets.Interval (upset P) := by
  let f : ProblemInterval P → Upsets.Interval (upset P) := fun U =>
    ⟨representation U.val, representation.monotone U.property⟩
  have hf : ∀ x y, f x ≤ f y ↔ x ≤ y := fun _ _ => representation.le_iff_le
  apply OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff f hf)
  intro U
  obtain ⟨d, hd⟩ := representation.surjective U.val
  have h : d ≤ massDegree P := by
    apply representation.le_iff_le.mp
    rw [hd]
    exact U.property
  exact ⟨⟨d, h⟩, Subtype.ext hd⟩

private noncomputable def transport (e : ProblemInterval P ≃o ProblemInterval Q) :
    Upsets.Interval (upset P) ≃o Upsets.Interval (upset Q) :=
  (problemRepresentation P).symm.trans (e.trans (problemRepresentation Q))

theorem countableIntervals_orderIso_iff (hp : P.Countable) (hq : Q.Countable) :
    Nonempty (ProblemInterval P ≃o ProblemInterval Q) ↔ massDegree P = massDegree Q := by
  constructor
  · rintro ⟨e⟩
    exact representation.injective
      (Upsets.base_eq (upset_generated hp) (upset_generated hq) (transport e))
  · intro h
    unfold ProblemInterval
    rw [h]
    exact ⟨OrderIso.refl _⟩

theorem countable_iso_apply_val (hp : P.Countable) (hq : Q.Countable)
    (e : ProblemInterval P ≃o ProblemInterval Q) (d : ProblemInterval P) :
    (e d).val = d.val := by
  have h := Upsets.iso_apply_val (upset_generated hp) (upset_generated hq)
    (transport e) (problemRepresentation P d)
  change (problemRepresentation Q (e ((problemRepresentation P).symm
    (problemRepresentation P d)))).val = _ at h
  rw [OrderIso.symm_apply_apply] at h
  exact representation.injective h

theorem countable_rigidity (hp : P.Countable)
    (e : ProblemInterval P ≃o ProblemInterval P) : e = OrderIso.refl _ :=
  OrderIso.ext (funext fun d => Subtype.ext (countable_iso_apply_val hp hp e d))

/-- The empty mass problem is the greatest Muchnik degree. -/
theorem le_empty (d : MassDegree) : d ≤ massDegree ∅ := by
  obtain ⟨P,rfl⟩ := massDegree_surjective d
  exact (massDegree_le_iff _ _).mpr (fun _ h => h.elim)

/-- The entire Muchnik order is the interval with empty mass problem at its top. -/
theorem full_rigidity (e : MassDegree ≃o MassDegree) : e = OrderIso.refl _ := by
  let i : MassDegree ≃o ProblemInterval ∅ :=
    OrderIso.ofSurjective
      (OrderEmbedding.ofMapLEIff (fun d : MassDegree => (⟨d, le_empty d⟩ : ProblemInterval ∅))
        (fun _ _ => Iff.rfl))
      (fun x => ⟨x.val,rfl⟩)
  apply OrderIso.ext
  funext d
  have h := countable_iso_apply_val Set.countable_empty Set.countable_empty
    (i.symm.trans (e.trans i)) (i d)
  change (i (e (i.symm (i d)))).val = _ at h
  rw [OrderIso.symm_apply_apply] at h
  exact h

/-! ## Singleton mass problems -/

abbrev MassInterval (A : Oracle) := ProblemInterval {A}

noncomputable def intervalRepresentation (A : Oracle) :
    MassInterval A ≃o Interval (degree A) := by
  have f := problemRepresentation {A}
  rw [upset_singleton] at f
  exact f

variable {A B : Oracle}

theorem massIntervals_orderIso_iff (A B : Oracle) :
    Nonempty (MassInterval A ≃o MassInterval B) ↔ degree A = degree B := by
  rw [countableIntervals_orderIso_iff (Set.countable_singleton A) (Set.countable_singleton B)]
  rw [← representation.injective.eq_iff, representation_singleton, representation_singleton]
  exact UpperSet.Ici_injective.eq_iff

/-- Every isomorphism below two singleton Muchnik degrees fixes every
underlying Muchnik degree. -/
theorem mass_iso_apply_val (e : MassInterval A ≃o MassInterval B) (d : MassInterval A) :
    (e d).val = d.val :=
  countable_iso_apply_val (Set.countable_singleton A) (Set.countable_singleton B) e d

theorem mass_rigidity (A : Oracle) (e : MassInterval A ≃o MassInterval A) :
    e = OrderIso.refl _ :=
  countable_rigidity (Set.countable_singleton A) e

end Cocones.Muchnik
