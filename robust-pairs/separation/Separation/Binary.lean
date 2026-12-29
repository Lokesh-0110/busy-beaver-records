import Robust.ClassicDegrees
import Separation.Word

/-!
# Binary languages indexed by natural numbers

Digits are least significant first, with values one and two. Thus the
empty word denotes zero and every bit string is a canonical numeral.
-/

namespace Sep.Bin
open Robust Robust.Low

def idx : Word → Nat
  | [] => 0
  | b::w => 2 * idx w + (if b then 2 else 1)

def word (n : Nat) : Word :=
  if n = 0 then [] else decide (n % 2 = 0) :: word ((n-1)/2)
termination_by n
decreasing_by omega

@[simp] theorem idx_word (n : Nat) : idx (word n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [word]
    split
    · next h => rw [idx, h]
    · rw [idx, ih _ (by omega)]
      simp only [decide_eq_true_eq]
      split <;> omega

@[simp] theorem word_idx (w : Word) : word (idx w) = w := by
  induction w with
  | nil => rw [idx, word, if_pos rfl]
  | cons b w ih =>
    cases b <;> simp only [idx, Bool.false_eq_true, ↓reduceIte] <;>
      rw [word, if_neg (by omega)] <;> congr 1
    · exact decide_eq_false (by omega)
    · rw [show (2 * idx w + 1 - 1) / 2 = idx w by omega, ih]
    · exact decide_eq_true (by omega)
    · rw [show (2 * idx w + 2 - 1) / 2 = idx w by omega, ih]

theorem idx_bounds (w : Word) : 2 ^ w.length ≤ idx w + 1 ∧ idx w + 1 < 2 ^ (w.length+1) := by
  induction w with
  | nil => decide
  | cons b w ih =>
    simp only [List.length_cons, idx, Nat.pow_succ] at *
    split <;> omega

theorem idx_lt (w : Word) : idx w < 2 ^ (w.length+1) :=
  Nat.lt_trans (Nat.lt_succ_self _) (idx_bounds w).2

theorem len_le (n k : Nat) (h : n < 2^k) : (word n).length ≤ k := by
  have l := (idx_bounds (word n)).1
  rw [idx_word] at l
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_trans l h)

end Sep.Bin
