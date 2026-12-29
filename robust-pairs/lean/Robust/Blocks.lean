import Std

/-!
# Delayed diagonalisation by a scan of the input lengths

At length `n` the scan knows the current block number and the length where
that block started. A successful test at length `n` changes the block only
at `n + 1`. The test need not be monotone.
-/

namespace Robust

variable (done : Nat → Nat → Nat → Bool)

/-- The pair (block number, first length of that block) at length `n`. -/
def scan : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 =>
    let p := scan n
    if done p.1 p.2 n then (p.1 + 1, n + 1) else p

theorem scan_bound (n : Nat) : (scan done n).1 ≤ n ∧ (scan done n).2 ≤ n := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    simp only [scan]
    split <;> omega

theorem scan_mono {m n : Nat} (h : m ≤ n) : (scan done m).1 ≤ (scan done n).1 := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih =>
    simp only [scan]
    split
    · exact Nat.le_succ_of_le ih
    · exact ih

/-- Every length back to the recorded start is in this block. -/
theorem scan_same {i n : Nat} (lo : (scan done n).2 ≤ i) (hi : i ≤ n) :
    scan done i = scan done n := by
  induction hi with
  | refl => rfl
  | @step n h ih =>
    simp only [scan] at lo ⊢
    split at lo
    · exact False.elim (Nat.not_succ_le_self n (Nat.le_trans lo h))
    · rename_i hwait
      rw [if_neg hwait]
      exact ih lo

/-- Either we are still in the given block or its test has succeeded. -/
private theorem scan_wait {k s t : Nat} (start : scan done s = (k, s)) (st : s ≤ t) :
    scan done t = (k, s) ∨ ∃ n, scan done n = (k, s) ∧ done k s n = true := by
  induction st with
  | refl => exact .inl start
  | @step t _ ih =>
    rcases ih with live | finished
    · by_cases test : done k s t = true
      · exact .inr ⟨t, live, test⟩
      · left
        simp [scan, live, test]
    · exact .inr finished

/-- Every block finishes, provided that a fixed test eventually succeeds. -/
private theorem scan_finish (eventually : ∀ k s, ∃ t, ∀ n, t ≤ n → done k s n = true)
    (k : Nat) : ∃ s n, scan done n = (k, s) ∧ done k s n = true := by
  have finish {j s : Nat} (start : scan done s = (j, s)) :
      ∃ n, scan done n = (j, s) ∧ done j s n = true := by
    obtain ⟨t, ht⟩ := eventually j s
    rcases scan_wait done start (Nat.le_max_left _ t) with h | h
    · exact ⟨_, h, ht _ (Nat.le_max_right _ _)⟩
    · exact h
  induction k with
  | zero => exact ⟨0, finish rfl⟩
  | succ k ih =>
    obtain ⟨s, n, live, test⟩ := ih
    exact ⟨n + 1, finish (by simp [scan, live, test])⟩

/-- Every scheduled diagonalisation has a whole block for its witness. -/
theorem scan_hit (eventually : ∀ k s, ∃ t, ∀ n, t ≤ n → done k s n = true)
    (k : Nat) :
    ∃ s n, done k s n = true ∧ ∀ i, s ≤ i → i ≤ n → (scan done i).1 = k := by
  obtain ⟨s, n, live, test⟩ := scan_finish done eventually k
  refine ⟨s, n, test, ?_⟩
  intro i lo hi
  rw [scan_same done (by simpa [live] using lo) hi, live]

/-- A block two or more behind has been followed by a completed test
whose start is strictly above the queried length. -/
theorem scan_old {m n : Nat} (hmn : m ≤ n) (gap : (scan done m).1 + 2 ≤ (scan done n).1) :
    ∃ k s t, done k s t = true ∧ m < s ∧ t ≤ n := by
  induction hmn with
  | refl => omega
  | @step n h ih =>
    simp only [scan] at gap
    split at gap
    · rename_i success
      refine ⟨_, _, n, success, ?_, Nat.le_succ _⟩
      simp only at gap
      apply Nat.lt_of_not_ge
      intro lo
      rw [scan_same done lo h] at gap
      omega
    · obtain ⟨k, s, t, test, large, early⟩ := ih gap
      exact ⟨k, s, t, test, large, Nat.le_succ_of_le early⟩

/-- Two opposite colours cannot both occur in the last two blocks. -/
theorem scan_opposite {i j m l n : Nat} (op : i + 2 = j) (hmn : m ≤ n) (hln : l ≤ n)
    (hm : (scan done m).1 % 4 = i) (hl : (scan done l).1 % 4 = j) :
    (scan done m).1 + 2 ≤ (scan done n).1 ∨ (scan done l).1 + 2 ≤ (scan done n).1 := by
  have := scan_mono done hmn
  have := scan_mono done hln
  omega

end Robust
