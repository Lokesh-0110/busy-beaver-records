import Robust.Oracle

/-!
# Polynomially bounded halting for binary stack programs

The polynomial time hypothesis here is actual termination by the clock.
An exhausted clock does not by itself count as a negative answer.
-/

namespace Robust.Stack

/-- A raw stack program returns a bit within a polynomial time bound. -/
def HaltsPoly (X D : Lang) : Prop :=
  ∃ e k, ∀ w, run e D w (clock k w) = some (X w)

theorem HaltsPoly.toPoly {X D : Lang} (h : HaltsPoly X D) : Poly X D := by
  obtain ⟨e,k,he⟩ := h
  refine ⟨e,k,?_⟩
  funext w
  rw [decideAt, he]
  rfl

theorem HaltsPoly.toTuring {X D : Lang} (h : HaltsPoly X D) : Turing X D := by
  obtain ⟨e,k,he⟩ := h
  exact ⟨e,fun w => ⟨clock k w,he w⟩⟩

end Robust.Stack
