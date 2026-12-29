module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Ring

/-!
# Size and work bounds for the terminal exhaustive search

The parameters are input word length n, bit position i, cylinder prefix
length c, and a common time bound p for a fixed switch call on the relevant
positions. The cost statements count work given a per-candidate bound.
They make no assumption that arbitrary continuous maps are effective.
-/

@[expose] public section

namespace Elementary

/-- Position j, followed by the tables for i+5 oracle variables.
Each table holds an initial segment of m bits. -/
abbrev SearchSpace (c i m : ℕ) :=
  Fin (c + (2*i+3)) × (Fin (i+5) → Fin m → Bool)

theorem search_card (c i m : ℕ) :
    Fintype.card (SearchSpace c i m) = (c + (2*i+3)) * 2^(m*(i+5)) := by
  simp only [SearchSpace,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool,pow_mul]

/-- The numeric search for j increases the word length by at most a
constant depending on the cylinder. -/
theorem positions_le {n i : ℕ} (hi : i < 2^(n+1)) (c : ℕ) :
    c + (2*i+3) ≤ 2^(n+c+3) := by
  have hc : c+2 < 2^(c+2) := Nat.lt_two_pow_self
  have h₁ : 2^(c+2) ≤ 2^(n+c+2) := Nat.pow_le_pow_right (by decide) (by omega)
  have h₂ : 2^(n+1) * 2 ≤ 2^(n+c+2) := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ]
  omega

theorem tables_le {n i c p : ℕ} (hi : i < 2^(n+1)) (hp : n+c+5 ≤ p) :
    c + (2*i+3) ≤ 2^(p+1) ∧ i+5 ≤ 2^(p+1) := by
  have h : 2^(n+1) * 4 ≤ 2^(p+1) := by
    rw [show 4 = 2^2 by rfl,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have ht : 1 < 2^(n+1) :=
    lt_of_lt_of_le (by decide : 1 < 2^1) (Nat.pow_le_pow_right (by decide) (by omega))
  exact ⟨(positions_le hi c).trans (Nat.pow_le_pow_right (by decide) (by omega)),by omega⟩

/-- The number of candidates times a polynomial m^k is bounded by a
fixed double exponential of the call bound. -/
theorem terminal_cost {n i c p : ℕ} (hi : i < 2^(n+1)) (hp : n+c+5 ≤ p)
    (k : ℕ) :
    Fintype.card (SearchSpace c i (2^(p+1))) * (2^(p+1))^k ≤
      2^(2^(2*p+k+3)) := by
  obtain ⟨hj,ht⟩ := tables_le hi hp
  let m : ℕ := 2^(p+1)
  have hm : m ≤ 2^m := Nat.lt_two_pow_self.le
  have hm1 : 1 ≤ m := Nat.one_le_two_pow
  have hsq : m ≤ m*m := by simpa using Nat.mul_le_mul_left m hm1
  have hlarge : m + m*m + m*k ≤ 2^(2*p+k+3) := by
    calc
      _ ≤ m*m + m*m + m*m*k := Nat.add_le_add
        (Nat.add_le_add_right hsq _) (Nat.mul_le_mul_right k hsq)
      _ = m*m*(k+2) := by ring
      _ ≤ m*m*2^(k+1) := Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n := k+1))
      _ = 2^(2*p+k+3) := by
        dsimp only [m]
        rw [← pow_add,← pow_add]
        congr 1
        omega
  rw [search_card]
  calc
    _ ≤ 2^m * 2^(m*m) * (2^m)^k := Nat.mul_le_mul
      (Nat.mul_le_mul (hj.trans hm) (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_left m ht))) (Nat.pow_le_pow_left hm k)
    _ = 2^(m+m*m+m*k) := by rw [← pow_mul, ← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hlarge


/-- Sum variable candidate costs, allowing any fixed polynomial exponent. -/
theorem total_work {n i c p : ℕ} (hi : i < 2^(n+1)) (hp : n+c+5 ≤ p)
    (k : ℕ) (work : SearchSpace c i (2^(p+1)) → ℕ)
    (hw : ∀ x, work x ≤ (2^(p+1))^k) :
    ∑ x, work x ≤ 2^(2^(2*p+k+3)) := by
  refine (Finset.sum_le_sum (fun x _ => hw x)).trans ?_
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] using terminal_cost hi hp k

/-- A concrete allowance per candidate for i+2 calls of p steps each.
Each step may scan all i+5 tables of m entries. An additional full scan
covers enumerating the next assignment. -/
theorem scan_allowance {n i c p : ℕ} (hi : i < 2^(n+1)) (hp : n+c+5 ≤ p) :
    ((i+2)*p+1)*((i+5)*2^(p+1)) ≤ (2^(p+1))^4 := by
  have ht := (tables_le hi hp).2
  have hpm : p+1 ≤ 2^(p+1) := Nat.lt_two_pow_self.le
  have h₁ : (i+2)*p+1 ≤ 2^(p+1)*2^(p+1) := by
    calc
      _ ≤ (i+2)*(p+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
      _ ≤ _ := Nat.mul_le_mul (by omega) hpm
  exact (Nat.mul_le_mul h₁ (Nat.mul_le_mul_right _ ht)).trans_eq
    (by generalize 2^(p+1) = m; ring)

end Elementary

