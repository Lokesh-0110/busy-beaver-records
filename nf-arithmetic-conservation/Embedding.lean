import Source
import AddMul
import TTransfer

/-!
# Arithmetic transfer from NFU with Infinity to pure NF

No hypothesis on singleton image in the source is made. The same target
has a fixed elementary copy and numbers above it moving in both directions.
-/
set_option autoImplicit false

noncomputable section
namespace NFTransfer
variable {V : Type} [Nonempty V] (M : NFUCut.Model V) [Fact M.Infinity]

def Calib.presentation {B : Bundle} (C : Calib M B) [Fact B.N.Infinity] :
    ArithLos M B.N B.u where
  L := C.L
  surj := C.surj
  eq_iff := C.eq_iff
  zero := C.zero
  succ := C.succ
  add := C.add
  mul := C.mul

/-- The stronger elementary embedding theorem, including parameters, both
directions of motion above the whole copy, and failure of counting. -/
theorem elementary_embedding :
    ∃ (W : Type) (_ : Nonempty W) (N : NFUCut.Model W) (_ : Fact N.Infinity)
      (e : M.Num → N.Num),
      ConNF.NF.IsNF W N.mem ∧ (∀ x, N.isSet x) ∧
      Function.Injective e ∧
      (∀ (φ : AForm) (ρ : ℕ → M.Num), φ.Sat M ρ ↔ φ.Sat N (fun i => e (ρ i))) ∧
      (∀ a, N.T (e a) = e a) ∧
      (∃ b, (∀ a, e a < b) ∧ N.T b < b) ∧
      (∃ c, (∀ a, e a < c) ∧ c < N.T c) ∧
      ¬ N.AxCount := by
  obtain ⟨B,⟨C⟩,motionB⟩ := source M
  let _ : Fact B.N.Infinity := ⟨C.infinity⟩
  let D := Calib.presentation M C
  exact ⟨B.V, inferInstance, B.N, inferInstance, D.embed, B.nf.isNF,
    fun _ => trivial, D.injective, D.elementary, D.moving motionB C.T_L⟩

/-- Semantic conservation for arithmetic formulas under arbitrary assignments.
The weaker side includes all NFU models with Infinity. The stronger side
restricts these models to pure NF with failure of counting. -/
theorem arithmetic_conservation (φ : AForm) :
    (∀ (U : Type) [Nonempty U] (A : NFUCut.Model U) [Fact A.Infinity],
      ∀ ρ : ℕ → A.Num, φ.Sat A ρ) ↔
    (∀ (W : Type) [Nonempty W] (N : NFUCut.Model W) [Fact N.Infinity],
      ConNF.NF.IsNF W N.mem → (∀ x, N.isSet x) → ¬ N.AxCount →
      ∀ ρ : ℕ → N.Num, φ.Sat N ρ) := by
  constructor
  · intro h W _ N _ _ _ _ ρ
    exact h W N ρ
  intro h U _ A _ ρ
  obtain ⟨W,hw,N,hinf,e,hNF,pureNF,_,hel,_,_,_,hn⟩ := elementary_embedding A
  exact (hel φ ρ).mpr (h W N hNF pureNF hn _)

end NFTransfer

#print axioms NFTransfer.elementary_embedding
#print axioms NFTransfer.arithmetic_conservation
