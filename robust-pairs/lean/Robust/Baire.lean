import Std

/-!
# Uniformisation on streams

A failure visible on a finite prefix persists under arbitrary extensions of
that prefix. The cylinder lemma uses only this hypothesis and countability of
the family of tests. No topology library or effectiveness of the prefixes is
needed.
-/

namespace Robust

/-- A countable closed cover of a product of discrete nonempty spaces has a
member containing an entire prefix cylinder. The coordinates may have different
types and need not be finite. -/
theorem cylinder {α : Nat → Type} [∀ n, Nonempty (α n)]
    (ok : Nat → (∀ n, α n) → Prop)
    (cover : ∀ s, ∃ i, ok i s)
    (bad : ∀ i s, ¬ ok i s → ∃ n : Nat, ∀ t : (∀ j, α j),
      (∀ j, j < n → t j = s j) → ¬ ok i t) :
    ∃ (i n : Nat) (s : ∀ j, α j), ∀ t : (∀ j, α j),
      (∀ j, j < n → t j = s j) → ok i t := by
  classical
  apply Classical.byContradiction
  intro noCylinder
  -- Represent a prefix by its length and an arbitrary completion.
  let Box := Nat × (∀ n, α n)
  let inside (c : Box) (s : ∀ n, α n) := ∀ j, j < c.1 → s j = c.2 j
  have refineBox : ∀ i (c : Box), ∃ d : Box,
      c.1 < d.1 ∧ inside c d.2 ∧ ∀ t, inside d t → ¬ ok i t := by
    intro i c
    have counter : ∃ s, inside c s ∧ ¬ ok i s := by
      apply Classical.byContradiction
      intro none
      apply noCylinder
      refine ⟨i, c.1, c.2, ?_⟩
      intro s hs
      exact Classical.byContradiction fun fail => none ⟨s, hs, fail⟩
    obtain ⟨s, hs, fail⟩ := counter
    obtain ⟨n, hn⟩ := bad i s fail
    refine ⟨(max (c.1 + 1) n, s), Nat.le_max_left _ _, hs, ?_⟩
    intro t ht
    exact hn t fun j hj => ht j (Nat.lt_of_lt_of_le hj (Nat.le_max_right _ _))
  -- At stage i, exclude the i-th test and decide at least one more coordinate.
  let first : Box := (0, fun n => Classical.choice (inferInstance : Nonempty (α n)))
  let seq : Nat → Box := Nat.rec first fun i c => Classical.choose (refineBox i c)
  have step : ∀ i, (seq i).1 < (seq (i+1)).1 ∧ inside (seq i) (seq (i+1)).2 ∧
      ∀ t, inside (seq (i+1)) t → ¬ ok i t :=
    fun i => Classical.choose_spec (refineBox i (seq i))
  have len : ∀ i, i ≤ (seq i).1 := by
    intro i
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.lt_of_le_of_lt ih (step i).1
  have nest : ∀ i k, i ≤ k → (seq i).1 ≤ (seq k).1 ∧ inside (seq i) (seq k).2 := by
    intro i k h
    induction h with
    | refl => exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
    | @step k _ ih =>
      exact ⟨Nat.le_trans ih.1 (Nat.le_of_lt (step k).1), fun j hj =>
        ((step k).2.1 j (Nat.lt_of_lt_of_le hj ih.1)).trans (ih.2 j hj)⟩
  let diag : ∀ n, α n := fun j => (seq (j+1)).2 j
  have compatible (i : Nat) : inside (seq i) diag := by
    intro j hj
    rcases Nat.le_total i (j+1) with h | h
    · exact (nest i (j+1) h).2 j hj
    · exact ((nest (j+1) i h).2 j (len (j+1))).symm
  obtain ⟨i, hi⟩ := cover diag
  exact (step i).2.2 diag (compatible (i+1)) hi

/-- Simulate once with parity zero (u), once with parity one (v). -/
def answers (u v : Bool) : Bool × Bool := (u != v, u)

/-- A tag selects the left answer (false) or the right answer (true). -/
def Good (a b : Bool) (p : Bool × Bool) : Prop :=
  p = (false, a) ∨ p = (true, b)

/-- Only the run with the true parity must return the correct left bit. -/
theorem answers_good {a b u v : Bool} (h : (if a != b then v else u) = a) :
    Good a b (answers u v) := by
  revert h
  unfold Good
  cases a <;> cases b <;> cases u <;> cases v <;> decide

end Robust
