import Robust.Machine

namespace Robust.VM

open Data (width)

variable {α β : Type} [a : Data α] [Data β] {D : Lang} {f : α → β}

/-- A fixed program computes f for every sufficiently large allowance.
The threshold is a polynomial of input width, independent of the input bits. -/
def Realizes (D : Lang) (f : α → β) : Prop :=
  ∃ e : Nat, ∃ p : Budget, ∀ x b, p.eval (width x) ≤ b →
    (eval b e (val x)).run D = val (f x)

theorem real_instr (tag arg : Nat) (p : Budget)
    (ok : ∀ x r, p.eval (width x) ≤ r →
      (instr r (eval r) (child r) tag arg (val x)).run D = val (f x)) :
    Realizes D f := by
  let e := joinNat tag arg
  refine ⟨e, charged (.add p (.add .arg (.fixed (e + overhead a.shape)))), ?_⟩
  intro x b hb
  have h := le_share hb
  simp only [Budget.eval] at h
  have pos : 0 < b := by
    rw [charged_eval, charge] at hb
    omega
  rw [eval_eq, if_pos ⟨pos, by omega, by rw [mass_val]; omega⟩]
  simp only [e, unpair_joinNat]
  exact ok _ _ (by omega)

end Robust.VM
