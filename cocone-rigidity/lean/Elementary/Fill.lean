module
public import Elementary.FairLabels

/-! # Finite substitutions into the random tape -/
@[expose] public section

open OAI.TuringRigidity

namespace Elementary

/-- Hard-code a fixed prefix, assign m more bits, then supply zero. -/
def fill {r m : ℕ} (p : Fin r → Bool) (t : Fin m → Bool) : Oracle := fun i =>
  if h : i < r then p ⟨i, h⟩ else if k : i - r < m then t ⟨i - r, k⟩ else false

end Elementary
