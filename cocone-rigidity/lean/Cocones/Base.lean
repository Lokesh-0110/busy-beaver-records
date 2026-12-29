module

public import RequestProject.TT.Closure
public import OAI.Computability.DegreeRigidity.Computability.Joins

/-!
# The order left after deleting countably many upper cones

All comparisons are in the ordinary Mathlib Turing preorder on characteristic
functions, quotiented by mutual reducibility in OAI.TuringRigidity.  The
extension act is a convenience for writing formulas outside a subtype. Its
laws below are used only on the indicated domain.
-/

@[expose] public section
open OAI.TuringRigidity Filter Topology

namespace Cocones

def cc (a : Degree) : Set Degree := {x | ¬a ≤ x}

/-- Delete every degree lying above any member of S. -/
def survivors (S : Set Degree) : Set Degree := {x | ∀ d ∈ S, ¬ d ≤ x}

theorem survivors_singleton (d : Degree) : survivors {d} = cc d := by
  ext x
  simp [survivors, cc]

/-- Countability is used for independent oracle avoidance and Borel tests. -/
abbrev Deletion := {S : Set Degree // S.Countable}

abbrev kept (a : Deletion) : Set Degree := survivors a.val

variable {a b : Deletion} {x y z : Degree}

theorem lower (hx : x ∈ kept a) (hy : y ≤ x) : y ∈ kept a :=
  fun d hd h => hx d hd (h.trans hy)

theorem measurable_kept {Ω : Type} [MeasurableSpace Ω] (a : Deletion) (f : Ω → Degree)
    (h : ∀ d, MeasurableSet {x | ¬ d ≤ f x}) :
    MeasurableSet {x | f x ∈ kept a} := by
  have he : {x | f x ∈ kept a} = ⋂ d ∈ a.val, {x | ¬ d ≤ f x} := by
    ext x
    simp only [kept, survivors, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [he]
  exact MeasurableSet.biInter a.property (fun d _ => h d)

noncomputable def act (e : kept a ≃o kept b) (x : Degree) : Degree := by
  classical
  exact if h : x ∈ kept a then (e ⟨x,h⟩).val else ⊥

theorem act_eq (e : kept a ≃o kept b) (hx : x ∈ kept a) :
    act e x = (e ⟨x,hx⟩).val := by simp [act, hx]

theorem act_mem (e : kept a ≃o kept b) (hx : x ∈ kept a) : act e x ∈ kept b := by
  rw [act_eq e hx]
  exact (e ⟨x,hx⟩).property

theorem act_le_iff (e : kept a ≃o kept b) (hx : x ∈ kept a) (hy : y ∈ kept a) :
    act e x ≤ act e y ↔ x ≤ y := by
  rw [act_eq e hx, act_eq e hy]
  exact e.le_iff_le

theorem act_symm (e : kept a ≃o kept b) (hx : x ∈ kept a) :
    act e.symm (act e x) = x := by
  rw [act_eq e hx, act_eq e.symm (e ⟨x,hx⟩).property]
  exact congrArg Subtype.val (e.symm_apply_apply ⟨x,hx⟩)

theorem act_join (e : kept a ≃o kept b) (h : x ⊔ y ∈ kept a) :
    act e (x ⊔ y) = act e x ⊔ act e y := by
  have hx := lower h (le_sup_left : x ≤ x ⊔ y)
  have hy := lower h (le_sup_right : y ≤ x ⊔ y)
  have hx' := (act_le_iff e hx h).2 le_sup_left
  have hy' := (act_le_iff e hy h).2 le_sup_right
  have hu := lower (act_mem e h) (sup_le hx' hy')
  refine le_antisymm ?_ (sup_le hx' hy')
  apply (act_le_iff e.symm (act_mem e h) hu).1
  rw [act_symm e h]
  apply sup_le
  · exact (act_symm e hx).symm.le.trans ((act_le_iff e.symm (act_mem e hx) hu).2 le_sup_left)
  · exact (act_symm e hy).symm.le.trans ((act_le_iff e.symm (act_mem e hy) hu).2 le_sup_right)

def Meet (a b c : Degree) : Prop := ∀ d, d ≤ c ↔ d ≤ a ∧ d ≤ b

theorem Meet.unique {w : Degree} (m : Meet x y z) (n : Meet x y w) : z = w :=
  le_antisymm ((n z).mpr ((m z).mp le_rfl)) ((m w).mpr ((n w).mp le_rfl))

theorem Meet.map (m : Meet x y z) (e : kept a ≃o kept b)
    (hx : x ∈ kept a) (hy : y ∈ kept a) : Meet (act e x) (act e y) (act e z) := by
  have ⟨zx,zy⟩ := (m z).mp le_rfl
  have hz := lower hx zx
  intro d
  constructor
  · intro h
    exact ⟨h.trans ((act_le_iff e hz hx).2 zx), h.trans ((act_le_iff e hz hy).2 zy)⟩
  · rintro ⟨h,k⟩
    have hd := lower (act_mem e hx) h
    have h' := (act_le_iff e.symm hd (act_mem e hx)).2 h
    have k' := (act_le_iff e.symm hd (act_mem e hy)).2 k
    rw [act_symm e hx] at h'
    rw [act_symm e hy] at k'
    apply (act_le_iff e.symm hd (act_mem e hz)).1
    rw [act_symm e hz]
    exact (m _).2 ⟨h',k'⟩

theorem ojoin_eq_join (A B : Oracle) : TT.ojoin A B = OAI.TuringRigidity.join A B := by
  funext n
  rcases Nat.even_or_odd n with ⟨m,h⟩ | ⟨m,h⟩
  · rw [show n = 2 * m by omega, TT.ojoin_even, join_even]
  · rw [show n = 2 * m + 1 by omega, TT.ojoin_odd, join_odd]

theorem degree_ojoin (A B : Oracle) : degree (TT.ojoin A B) = degree A ⊔ degree B := by
  rw [ojoin_eq_join]
  rfl

abbrev Family := ℕ → Oracle → Oracle

structure Covers (e : kept a ≃o kept b) (g : Family) : Prop where
  measurable : ∀ i, Measurable (g i)
  guess_image : ∀ᶠ X in residual Oracle, ∃ i, degree (g i X) = act e (degree X)

def Lift (e : kept a ≃o kept b) : Prop :=
  ∃ F : Oracle → Oracle, Measurable F ∧
    ∀ (X : Oracle) (hx : degree X ∈ kept a), degree (F X) = (e ⟨degree X,hx⟩).val

end Cocones
