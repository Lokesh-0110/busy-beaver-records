module
public import RequestProject.TT.Cantor

/-! # An independent binary-stack oracle machine

A configuration stores finite control and three stacks of actual bits.
The control sees the three top symbols (with a separate empty symbol)
and the oracle answer for the word on the query stack. Each step changes
each stack by at most one symbol. Reading the query costs a step, and
writing a query of length n starting from an empty stack costs at least
n steps. Halting configurations are absorbing.

Words are indexed in length-lexicographic order from zero. The last bit of
a word is the top of its stack, so the head of the Lean list comes last
in the conventional written order.
-/

@[expose] public section
open OAI.TuringRigidity

namespace Elementary.Stack

abbrev Tape := List Bool

def index : Tape → ℕ
  | [] => 0
  | b :: w => 2 * index w + 1 + b.toNat

def input : ℕ → Tape
  | 0 => []
  | n+1 => decide (n % 2 = 1) :: input (n/2)
termination_by n => n
decreasing_by omega

theorem index_input (i : ℕ) : index (input i) = i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => rw [input, index]
    | succ i =>
      rw [input,index,ih (i/2) (by omega)]
      by_cases h : i % 2 = 1
      · rw [decide_eq_true h,Bool.toNat_true]; omega
      · rw [decide_eq_false h,Bool.toNat_false]; omega

theorem input_index (w : Tape) : input (index w) = w := by
  induction w with
  | nil => rw [index,input]
  | cons b w ih =>
    cases b
    · rw [index,Bool.toNat_false,Nat.add_zero,input]
      rw [decide_eq_false (by omega : ¬ 2*index w % 2 = 1), show 2*index w / 2 = index w by omega,ih]
    · rw [index,Bool.toNat_true,input]
      rw [decide_eq_true (by omega : (2*index w+1) % 2 = 1),
        show (2*index w+1) / 2 = index w by omega,ih]

inductive Op
  | stay
  | pop
  | push (b : Bool)

def Op.act : Op → Tape → Tape
  | .stay, w => w
  | .pop, w => w.tail
  | .push b, w => b :: w

variable {q : ℕ}

structure Command (q : ℕ) where
  next : Fin q
  left : Op
  right : Op
  query : Op

structure Config (q : ℕ) where
  state : Fin q
  left : Tape
  right : Tape
  query : Tape

structure Machine (q : ℕ) where
  initial : Fin q
  halt : Fin q → Option Bool
  instruction : Fin q → Option Bool → Option Bool → Option Bool → Bool → Command q

def Machine.start (M : Machine q) (i : ℕ) : Config q :=
  ⟨M.initial, input i, [], []⟩

def Config.act (c : Config q) (d : Command q) : Config q :=
  ⟨d.next, d.left.act c.left, d.right.act c.right, d.query.act c.query⟩

def Machine.step (M : Machine q) (X : Oracle) (c : Config q) : Config q :=
  if (M.halt c.state).isSome then c else
    c.act (M.instruction c.state c.left.head? c.right.head? c.query.head? (X (index c.query)))

def Machine.run (M : Machine q) (X : Oracle) (i t : ℕ) : Config q :=
  (M.step X)^[t] (M.start i)

theorem Machine.stable (M : Machine q) (X : Oracle) (i s t : ℕ) {b : Bool} (hst : s ≤ t)
    (hh : M.halt (M.run X i s).state = some b) :
    M.halt (M.run X i t).state = some b := by
  induction t, hst using Nat.le_induction with
  | base => exact hh
  | succ t h ih =>
    have he : M.run X i (t+1) = M.step X (M.run X i t) := Function.iterate_succ_apply' _ _ _
    rw [he]
    simp [Machine.step,ih]

def Config.code (c : Config q) : ℕ :=
  Nat.pair (Nat.pair c.state.val (index c.left)) (Nat.pair (index c.right) (index c.query))

def Config.small (c : Config q) (N : ℕ) : Prop :=
  q ≤ N ∧ index c.left < N ∧ index c.right < N ∧ index c.query < N

theorem Op.small (op : Op) {w : Tape} {N : ℕ} (h : index w < N) :
    index (op.act w) < N * 4 := by
  cases op with
  | stay => exact lt_of_lt_of_le h (by omega)
  | pop =>
    cases w with
    | nil => simp only [act,List.tail_nil,index] at *; omega
    | cons b w => simp only [act,List.tail_cons,index] at *; omega
  | push b => cases b <;> simp only [act,index,Bool.toNat_true,Bool.toNat_false] <;> omega

theorem Machine.step_small (M : Machine q) (X : Oracle) {c : Config q} {N : ℕ} (h : c.small N) :
    (M.step X c).small (N * 4) := by
  obtain ⟨hq,hl,hr,hq'⟩ := h
  unfold Machine.step
  split
  · exact ⟨by omega,by omega,by omega,by omega⟩
  · exact ⟨by omega,Op.small _ hl,Op.small _ hr,Op.small _ hq'⟩

theorem Machine.run_small (M : Machine q) (X : Oracle) (i t : ℕ) :
    (M.run X i t).small ((q+i+1) * 2^(2*t)) := by
  induction t with
  | zero =>
    simp only [Machine.run,Function.iterate_zero_apply,Machine.start,Config.small,
      index_input,index,mul_zero,pow_zero,mul_one]
    omega
  | succ t ih =>
    rw [Nat.mul_succ, pow_add, ← mul_assoc,show (2:ℕ)^2 = 4 by rfl]
    rw [show M.run X i (t+1) = M.step X (M.run X i t) from Function.iterate_succ_apply' _ _ _]
    exact M.step_small X ih

private theorem pair_bound {a b N : ℕ} (ha : a < N) (hb : b < N) :
    Nat.pair a b < N*N := by
  rw [← pow_two]
  exact (Nat.pair_lt_max_add_one_sq a b).trans_le (Nat.pow_le_pow_left (by omega) _)

theorem Machine.code_bound (M : Machine q) (X : Oracle) (i t n : ℕ) (ht : t ≤ n) :
    let N := (q+i+1) * 2^(2*n)
    (M.run X i t).code < (N*N)*(N*N) := by
  dsimp only
  obtain ⟨hq,hl,hr,hq'⟩ := M.run_small X i t
  have h : (q+i+1) * 2^(2*t) ≤ (q+i+1) * 2^(2*n) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2 ht))
  exact pair_bound (pair_bound ((M.run X i t).state.isLt.trans_le (hq.trans h)) (hl.trans_le h))
    (pair_bound (hr.trans_le h) (hq'.trans_le h))

end Elementary.Stack
