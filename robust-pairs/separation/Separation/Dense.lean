import Separation.Space
import Separation.Word

/-! Countable dense sequences for the spaces used as category quantifiers. -/

namespace Sep

instance : DenseSeq Bool where
  seq i := decide (i = 0)
  dense x _ := by
    cases x
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩

variable {α β : Type} [Space α] [Space β] [DenseSeq α] [DenseSeq β]

instance : DenseSeq (α × β) where
  seq i := (DenseSeq.seq (Word.unpair i).1, DenseSeq.seq (Word.unpair i).2)
  dense x n := by
    obtain ⟨i, hi⟩ := DenseSeq.dense x.1 n
    obtain ⟨j, hj⟩ := DenseSeq.dense x.2 n
    refine ⟨Word.pair i j, ?_⟩
    rw [Word.unpair_pair]
    exact ⟨hi, hj⟩

/-- Read a sequence of indices from a nested pair. -/
private def readIdx (i : Nat) : Nat → Nat
  | 0 => (Word.unpair i).1
  | j + 1 => readIdx (Word.unpair i).2 j

private theorem code_prefix (m : Nat) (f : Nat → Nat) :
    ∃ i, ∀ j, j < m → readIdx i j = f j := by
  induction m generalizing f with
  | zero => exact ⟨0, fun j h => False.elim (Nat.not_lt_zero j h)⟩
  | succ m ih =>
    obtain ⟨i, hi⟩ := ih (fun j => f (j + 1))
    refine ⟨Word.pair (f 0) i, ?_⟩
    intro j hj
    cases j with
    | zero => rw [readIdx, Word.unpair_pair]
    | succ j =>
      rw [readIdx, Word.unpair_pair]
      exact hi j (Nat.lt_of_succ_lt_succ hj)

instance : DenseSeq (Nat → α) where
  seq i j := DenseSeq.seq (readIdx i j)
  dense x n := by
    obtain ⟨f, hf⟩ := Classical.axiomOfChoice (fun j => DenseSeq.dense (x j) n)
    obtain ⟨i, hi⟩ := code_prefix n f
    refine ⟨i, ?_⟩
    intro j hj
    change ag n (x j) (DenseSeq.seq (readIdx i j))
    rw [hi j hj]
    exact hf j

end Sep
