import Separation.Counting
import Separation.LiftPrimitives

/-!
# Coding columns and bounding query lengths

Columns are interleaved using the number of trailing ones in a binary
index. The marker bit of a fixed column adds only a constant to the length.
-/
namespace Sep.Word

def pair : Nat → Nat → Nat
  | 0, j => 2 * j
  | i+1, j => 2 * pair i j + 1

def unpair (n : Nat) : Nat × Nat :=
  if h : n % 2 = 0 then (0, n / 2)
  else
    let q := unpair (n / 2)
    (q.1 + 1, q.2)
termination_by n
decreasing_by omega

theorem unpair_pair (i j : Nat) : unpair (pair i j) = (i,j) := by
  induction i with
  | zero => rw [pair, unpair, dif_pos (by omega)]; congr 1; omega
  | succ i ih =>
    rw [pair, unpair, dif_neg (by omega), show (2 * pair i j + 1) / 2 = pair i j by omega,
      ih]

theorem pair_unpair (n : Nat) : pair (unpair n).1 (unpair n).2 = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [unpair]
    split
    · simp only [pair]
      omega
    · simp only [pair, ih (n / 2) (by omega)]
      omega

theorem pair_ge (i j : Nat) : i ≤ pair i j ∧ j ≤ pair i j := by
  induction i with
  | zero => rw [pair]; omega
  | succ i ih => rw [pair]; omega

def codec : Codec where
  pair := pair
  fst n := (unpair n).1
  snd n := (unpair n).2
  left i j := congrArg Prod.fst (unpair_pair i j)
  right i j := congrArg Prod.snd (unpair_pair i j)
  unpair := pair_unpair
  small i j := (pair_ge i j).2

def width (k : Nat) := 2 ^ (2 ^ k)

/-- Any fixed polynomial in the maximal word length fits a constant
number of levels higher. Exponents need not be positive. -/
theorem width_pow (k d : Nat) : width k ^ d ≤ width (k+d) := by
  unfold width
  rw [← Nat.pow_mul, Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.mul_le_mul_left _ (Nat.le_of_lt Nat.lt_two_pow_self)

end Sep.Word
