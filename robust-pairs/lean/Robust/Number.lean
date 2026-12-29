import Std

/-!
# Unary indexing and bounded clocks

Traverse the diagonals of the natural-number grid one point per tick.
In the clock comparison, saturate the product after every multiplication.
-/

namespace Robust

/-- The index of the first pair with sum `n`. -/
private def offset : Nat → Nat
  | 0 => 0
  | n + 1 => offset n + n + 1

def joinNat (x y : Nat) : Nat := offset (x+y) + y

def unpair : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 =>
    match unpair n with
    | (0, y) => (y+1, 0)
    | (x+1, y) => (x, y+1)

theorem unpair_bounds (n : Nat) : (unpair n).1 ≤ n ∧ (unpair n).2 ≤ n := by
  induction n with
  | zero => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | succ n ih =>
    rw [unpair]
    split <;> rename_i e <;> rw [e] at ih <;> omega

private theorem unpair_diag (n : Nat) (start : unpair (offset n) = (n,0)) (x y : Nat)
    (sum : x+y = n) : unpair (offset n + y) = (x,y) := by
  induction y generalizing x with
  | zero => rw [show x = n by omega]; exact start
  | succ y ih =>
    rw [← Nat.add_assoc, unpair, ih (x+1) (by omega)]

private theorem unpair_offset (n : Nat) : unpair (offset n) = (n,0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [offset, unpair, unpair_diag n ih 0 n (Nat.zero_add n)]

@[simp] theorem unpair_joinNat (x y : Nat) : unpair (joinNat x y) = (x,y) :=
  unpair_diag _ (unpair_offset _) x y rfl

theorem joinNat_bounds (x y : Nat) : x ≤ joinNat x y ∧ y ≤ joinNat x y := by
  simpa using unpair_bounds (joinNat x y)

/-- Compute a power only up to a supplied threshold. The intermediate
product is bounded by `t * a` even when the exact power is very large. -/
def capPow (a : Nat) : Nat → Nat → Nat
  | 0, t => min t 1
  | k+1, t => min t (capPow a k t * a)

theorem capPow_eq (a k t : Nat) : capPow a k t = min t (a^k) := by
  induction k with
  | zero => simp [capPow]
  | succ k ih =>
    rw [capPow, ih, Nat.pow_succ]
    by_cases h : a^k ≤ t
    · rw [Nat.min_eq_right h]
    rw [Nat.min_eq_left (Nat.le_of_not_ge h)]
    by_cases ha : a = 0
    · simp [ha]
    have lb := Nat.le_mul_of_pos_right t (Nat.pos_of_ne_zero ha)
    have ub := Nat.le_trans lb (Nat.mul_le_mul_right a (Nat.le_of_not_ge h))
    rw [Nat.min_eq_left lb, Nat.min_eq_left ub]

end Robust
