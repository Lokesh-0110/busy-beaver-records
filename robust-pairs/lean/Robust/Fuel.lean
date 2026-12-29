import Robust.Growth

/-!
# Splitting a unary time allowance

A single instruction can run at most r + 4 child evaluations, each
with allowance at most r. Use the largest r whose charge fits. This
keeps the universal evaluator well founded even for self simulation.
-/

namespace Robust.VM

def charge (r : Nat) := (r+4)*r + r + 1

theorem charge_strict {m n : Nat} (h : m < n) : charge m < charge n := by
  have := Nat.mul_le_mul (Nat.add_le_add_right (Nat.le_of_lt h) 4) (Nat.le_of_lt h)
  unfold charge
  omega

def share : Nat → Nat
  | 0 => 0
  | b+1 =>
    let r := share b
    if charge (r+1) ≤ b+1 then r+1 else r

theorem share_spec (b : Nat) : (b = 0 ∨ charge (share b) ≤ b) ∧ b < charge (share b + 1) := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [share]
    split
    · rename_i h
      have : charge (share b + 1) < charge (share b + 1 + 1) := charge_strict (Nat.lt_succ_self _)
      omega
    · rcases ih.1 with e | h
      · subst b; decide
      · omega

theorem charge_share {b : Nat} (h : 0 < b) : charge (share b) ≤ b :=
  (share_spec b).1.resolve_left (by omega)

theorem share_lt {b : Nat} (h : 0 < b) : share b < b := by
  have := charge_share h
  unfold charge at this
  omega

theorem le_share {m b : Nat} (h : charge m ≤ b) : m ≤ share b := by
  have hb := (share_spec b).2
  by_cases q : share b + 1 < m
  · have := charge_strict q; omega
  · by_cases e : share b + 1 = m
    · rw [e] at hb; omega
    · omega

def charged (p : Budget) : Budget :=
  .add (.add (.mul (.add p (.fixed 4)) p) p) (.fixed 1)

@[simp] theorem charged_eval (p : Budget) (n : Nat) :
    (charged p).eval n = charge (p.eval n) := rfl

end Robust.VM
