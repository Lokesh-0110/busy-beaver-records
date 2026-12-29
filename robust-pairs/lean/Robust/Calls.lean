import Robust.Fuel

/-!
# Counting nested evaluations along a path

A call with b units gives each child at most share b units. The loop
can invoke the fuel and initial-state programs, share b steps, and
one final program. This gives the largest fan-out among the opcodes.
The theorem here is about the abstract call rule. The correspondence
with the instruction cases is described in MachineModel.md.
-/

namespace Robust.VM

def callSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => callSum f n + f n

/-- Calls of zero allowance still count as one. Accounting for a list
of child counts by an upper estimate permits unused child slots. -/
inductive Calls : Nat → Nat → Prop where
  | leaf (b : Nat) : Calls b 1
  | node {b n : Nat} (hb : 0 < b) (hn : n ≤ share b + 3)
      (fuel count : Nat → Nat)
      (small : ∀ i, i < n → fuel i ≤ share b)
      (children : ∀ i, i < n → Calls (fuel i) (count i)) :
      Calls b (1 + callSum count n)

private theorem sum_bound (f : Nat → Nat) (m n : Nat) (h : ∀ i, i < n → f i ≤ m) :
    callSum f n ≤ n*m := by
  induction n with
  | zero => simp [callSum]
  | succ n ih =>
    rw [callSum, Nat.succ_mul]
    exact Nat.add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))

theorem Calls.bound {b c : Nat} (h : Calls b c) : c ≤ 4*b + 1 := by
  induction h with
  | leaf => omega
  | @node b n hb hn fuel count hc _ ih =>
    have part := sum_bound count (4*share b+1) n (by
      intro i hi
      have := hc i hi
      have small := ih i hi
      omega)
    have total := Nat.le_trans part (Nat.mul_le_mul_right _ hn)
    have room := charge_share hb
    simp only [charge, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm (share b) 4] at room total
    omega

end Robust.VM
