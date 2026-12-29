module
public import Elementary.RealizeRecovery
public import Elementary.Arrays
public import Elementary.FiniteSearch
public import Elementary.Cancellation

/-! # Rigidity of the elementary-time Turing degrees -/
@[expose] public section

namespace Elementary

/-- The coding, finite search and majority reductions for the
elementary oracle programming model. -/
theorem reductions : Realize.Reductions :=
  ⟨array_red, code_red, fun hp hs => search_red hp hs, measure_cancel⟩

/-- An arbitrary order automorphism of the elementary-time Turing
degrees of all binary languages is the identity. -/
theorem rigidity (e : EDegree ≃o EDegree) : e = OrderIso.refl _ :=
  reductions.rigidity e

theorem rigidity_apply (e : EDegree ≃o EDegree) (d : EDegree) : e d = d := by
  rw [rigidity e]
  rfl

end Elementary
