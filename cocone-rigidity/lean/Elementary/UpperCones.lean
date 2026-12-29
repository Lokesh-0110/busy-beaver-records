module
public import Elementary.ConeRecovery
public import Elementary.MachineDegrees

/-! # Rigidity and classification of principal upper cones

The bases need not agree in the hypotheses. Pointwise fixation is an
equality in the ambient degree structure, so it makes sense before we
know that the two cones coincide.
-/
@[expose] public section

open OAI.TuringRigidity
namespace Elementary

namespace Cone
variable {a b : EDegree}

theorem iso_apply_val (e : Set.Ici a ≃o Set.Ici b) (x : Set.Ici a) :
    (e x).val = x.val := by
  have h := image_ge e.symm (e x)
  rw [e.symm_apply_apply] at h
  exact le_antisymm h (image_ge e x)

end Cone

namespace StackCone

/-- Restrict the two-way machine simulation to degrees above one base. -/
noncomputable def representation (a : StackDegree) :
    Set.Ici a ≃o Set.Ici (machineIso a) where
  toFun x := ⟨machineIso x.val, Set.mem_Ici.mpr (machineIso.monotone x.property)⟩
  invFun y := ⟨machineIso.symm y.val, Set.mem_Ici.mpr (machineIso.le_symm_apply.mpr y.property)⟩
  left_inv x := Subtype.ext (machineIso.symm_apply_apply x.val)
  right_inv y := Subtype.ext (machineIso.apply_symm_apply y.val)
  map_rel_iff' := by
    intro x y
    exact machineIso.le_iff_le

variable {a b : StackDegree}

/-- Every isomorphism between principal upper cones of the elementary-time
Turing degrees fixes every degree in its domain. -/
theorem iso_apply_val (e : Set.Ici a ≃o Set.Ici b) (x : Set.Ici a) :
    (e x).val = x.val := by
  let f := ((representation a).symm.trans e).trans (representation b)
  have h := Cone.iso_apply_val f (representation a x)
  unfold f at h
  rw [OrderIso.trans_apply, OrderIso.trans_apply, OrderIso.symm_apply_apply] at h
  exact machineIso.injective h

/-- In particular the two bases coincide. -/
theorem bases_eq (e : Set.Ici a ≃o Set.Ici b) : a = b := by
  have lower {d c : StackDegree} (g : Set.Ici d ≃o Set.Ici c) : c ≤ d := by
    let x : Set.Ici d := ⟨d, Set.mem_Ici.mpr le_rfl⟩
    exact (show c ≤ (g x).val from (g x).property).trans (iso_apply_val g x).le
  exact le_antisymm (lower e.symm) (lower e)

theorem orderIso_iff (a b : StackDegree) :
    Nonempty (Set.Ici a ≃o Set.Ici b) ↔ a = b := by
  constructor
  · rintro ⟨e⟩
    exact bases_eq e
  · rintro rfl
    exact ⟨OrderIso.refl _⟩

theorem rigidity (e : Set.Ici a ≃o Set.Ici a) : e = OrderIso.refl _ :=
  OrderIso.ext (funext fun x => Subtype.ext (iso_apply_val e x))

/-- The classification expressed directly in terms of reductions between
the two base languages. -/
theorem orderIso_iff_mutual (A B : Oracle) :
    Nonempty (Set.Ici (stackDeg A) ≃o Set.Ici (stackDeg B)) ↔
      StackRed A B ∧ StackRed B A := by
  rw [orderIso_iff, le_antisymm_iff, stackDeg_le, stackDeg_le]

end StackCone
end Elementary
