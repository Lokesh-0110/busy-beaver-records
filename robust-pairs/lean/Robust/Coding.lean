import Robust.Coding.Arity
import Robust.Coding.Transfer

/-!
# Countable relations on the ordinary Turing degrees

All proofs are internal to this project. The main statement on the
quotient is `arity_iff`. For lists of tuples of names, use `relation_codes`.
-/

namespace Robust.Coding

variable {k : Nat}

/-- A fixed formula for each arity. This includes empty relations.
The k argument variables are separate from the 13 + k parameters. -/
theorem coding (P : (Fin k → D) → Prop) (cnt : CountableArity P) :
    ∃ p, ∀ x : Fin k → D, (arityFormula k).Holds le (Sum.elim p x) ↔ P x :=
  (arity_iff P).mp cnt

theorem list_codes (v : Nat → Fin k → D) :
    ∃ p, ∀ x : Fin k → D, (arityFormula k).Holds le (Sum.elim p x) ↔
      ∃ i, ∀ j, x j = v i j := by
  apply coding
  refine ⟨v, ?_⟩
  rintro x ⟨i,hi⟩
  exact ⟨i,(funext hi).symm⟩

/-- The formula acts on any surjective system of names for languages.
Both directions of ordinary, unclocked multitape reducibility appear
explicitly. The same row index must work in every coordinate. -/
theorem relation_codes {α : Type} (L : α → Lang) (onto : ∀ B, ∃ x, L x = B)
    (v : Nat → Fin k → α) :
    ∃ p, ∀ x : Fin k → α,
      (arityFormula k).Holds (fun X Y => Classic.Turing (L X) (L Y)) (Sum.elim p x) ↔
        ∃ i, ∀ j, Classic.Turing (L (x j)) (L (v i j)) ∧ Classic.Turing (L (v i j)) (L (x j)) :=
  pullback_list (arityFormula k) list_codes L onto v

end Robust.Coding
