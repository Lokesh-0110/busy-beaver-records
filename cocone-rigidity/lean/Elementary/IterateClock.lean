module
public import Elementary.StackCompiler

/-!
# Clock expressions and the iterates of the paper's growth function

The translation in each direction is uniform in the input length. It works
also at length zero, so the machine equivalences need no finite exceptions.
-/

@[expose] public section
open OAI.TuringRigidity
namespace Elementary

namespace Clock

/-- The generator of the elementary time bounds. -/
def g (n : ℕ) : ℕ := 2 ^ ((n + 2) ^ 2)

/-- Realise any prescribed number of iterations by a clock expression. -/
def iter : ℕ → Clock
  | 0 => .input
  | k + 1 =>
    let x : Clock := .add (iter k) (.num 2)
    .exp (.mul x x)

theorem val_iter (k n : ℕ) : (iter k).val n = g^[k] n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simp only [iter, val, ih, g, Nat.pow_two]

private theorem double_le_square (x : ℕ) : x + x ≤ (x + 2) ^ 2 := by
  rw [Nat.pow_two, Nat.mul_add]
  omega

theorem lt_g (x : ℕ) : x < g x :=
  lt_of_le_of_lt ((Nat.le_add_right x x).trans (double_le_square x)) Nat.lt_two_pow_self

theorem mono_iter (n : ℕ) : Monotone (fun k => g^[k] n) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [Function.iterate_succ_apply']
  exact (lt_g _).le

private theorem const_le_iter (k n : ℕ) : k ≤ g^[k] n := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (lt_g _))

/-- Each arithmetic operation requires at most one more iterate than
the maximum of the heights for its arguments. -/
def height : Clock → ℕ
  | .input => 0
  | .num k => k
  | .add a b | .mul a b => max a.height b.height + 1
  | .exp a => a.height + 1

theorem val_le_iterate (c : Clock) (n : ℕ) : c.val n ≤ g^[c.height] n := by
  induction c with
  | input => exact le_rfl
  | num k => exact const_le_iter k n
  | add a b ha hb =>
    rw [val, height, Function.iterate_succ_apply']
    have ha' := ha.trans (mono_iter n (Nat.le_max_left a.height b.height))
    have hb' := hb.trans (mono_iter n (Nat.le_max_right a.height b.height))
    exact ((Nat.add_le_add ha' hb').trans (double_le_square _)).trans Nat.lt_two_pow_self.le
  | mul a b ha hb =>
    rw [val, height, Function.iterate_succ_apply']
    have ha' := ha.trans (mono_iter n (Nat.le_max_left a.height b.height))
    have hb' := hb.trans (mono_iter n (Nat.le_max_right a.height b.height))
    apply le_trans _ Nat.lt_two_pow_self.le
    rw [Nat.pow_two]
    exact Nat.mul_le_mul (ha'.trans (Nat.le_add_right _ _)) (hb'.trans (Nat.le_add_right _ _))
  | exp a ha =>
    rw [val, height, Function.iterate_succ_apply', g]
    exact Nat.pow_le_pow_right (by decide)
      (ha.trans ((Nat.le_add_right _ _).trans (double_le_square _)))

end Clock

namespace Stack.Machine
open Clock (g)

variable {q : ℕ} (M : Machine q) (A X : Oracle)

/-- A clock expression and an iterate of the paper's generator give the
same class of oracle computations, even for a fixed machine. -/
theorem decides_iff_iterate :
    (∃ c : Clock, M.Decides c A X) ↔
    ∃ k : ℕ, ∀ i, ∃ t ≤ g^[k] (input i).length, M.halt (M.run X i t).state = some (A i) := by
  constructor
  · rintro ⟨c,h⟩
    refine ⟨c.height, fun i => ?_⟩
    obtain ⟨t,ht,he⟩ := h i
    exact ⟨t,ht.trans (c.val_le_iterate _),he⟩
  · rintro ⟨k,h⟩
    refine ⟨Clock.iter k, fun i => ?_⟩
    rw [Clock.val_iter]
    exact h i

/-- Allowing a fixed positive multiplicative constant and an additive
one inside the time bound gives the same criterion. -/
theorem decides_iff_scaled_iterate :
    (∃ c : Clock, M.Decides c A X) ↔
    ∃ k K : ℕ, 0 < K ∧ ∀ i, ∃ t ≤ K * (g^[k] (input i).length + 1),
      M.halt (M.run X i t).state = some (A i) := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := (M.decides_iff_iterate A X).mp h
    refine ⟨k,1,by decide,fun i => ?_⟩
    obtain ⟨t,ht,he⟩ := hk i
    exact ⟨t,by rw [Nat.one_mul]; exact Nat.le_succ_of_le ht,he⟩
  · rintro ⟨k,K,_,h⟩
    refine ⟨.mul (.num K) (.add (Clock.iter k) (.num 1)), fun i => ?_⟩
    simp only [Clock.val, Clock.val_iter]
    exact h i

end Stack.Machine
end Elementary
