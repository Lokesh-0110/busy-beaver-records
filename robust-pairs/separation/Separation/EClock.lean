import Separation.EF

/-! # Elementary clocks on ordinary input lengths -/
namespace Sep.Bin
open Robust Robust.Low

theorem ef_pow {D : Lang} : EF D (fun n : Nat => 2^n) := by
  refine EF.iter (s := fun (_ : Nat) (i : Nat) => 2^i) .ident (.const 1)
    (FP.mul.ef.comp (.pair .ident (.const 2))) (by intros; exact Nat.pow_succ _ _) ?_
  refine ⟨.exp .arg, fun x i hi => ?_⟩
  simp only [size_nat, EB.eval]
  exact Nat.pow_le_pow_right (by decide) hi

def tower : Nat → Nat → Nat
  | 0, n => n + 2
  | k+1, n => 2 ^ tower k n

theorem ef_clock {D : Lang} (k : Nat) : EF D (fun w : Word => tower k w.length) := by
  induction k with
  | zero => exact FP.add.ef.comp (.pair .len (.const 2))
  | succ k h => exact ef_pow.comp h

theorem tower_mono {j k : Nat} (le : j ≤ k) (n : Nat) : tower j n ≤ tower k n := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt Nat.lt_two_pow_self)

theorem tower_grows (k n : Nat) : n+2+k ≤ tower k n := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k h => exact Nat.lt_of_le_of_lt h Nat.lt_two_pow_self

def Bounded (f : Nat → Nat) := ∃ k, ∀ n, f n ≤ tower k n

private theorem double (n : Nat) : 2*n ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    have := Nat.lt_two_pow_self (n := n)
    omega

private theorem combine {f g : Nat → Nat} (hf : Bounded f) (hg : Bounded g) :
    Bounded (fun n => f n + g n) ∧ Bounded (fun n => f n * g n) := by
  obtain ⟨i,hi⟩ := hf
  obtain ⟨j,hj⟩ := hg
  let k := max i j
  have a (n) := Nat.le_trans (hi n) (tower_mono (Nat.le_max_left i j) n)
  have b (n) := Nat.le_trans (hj n) (tower_mono (Nat.le_max_right i j) n)
  have sum (n) : f n + g n ≤ tower (k+1) n := by
    apply Nat.le_trans _ (double _)
    have := Nat.add_le_add (a n) (b n)
    unfold k
    omega
  refine ⟨⟨k+1,sum⟩,k+2,fun n => ?_⟩
  have lift : ∀ x : Nat, x ≤ 2^x := fun x => Nat.le_of_lt Nat.lt_two_pow_self
  apply Nat.le_trans (Nat.mul_le_mul (lift (f n)) (lift (g n)))
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (sum n)

theorem clock_bound (p : EB) : Bounded p.eval := by
  induction p with
  | arg => exact ⟨0,fun _ => Nat.le_add_right _ _⟩
  | fixed c => exact ⟨c,fun n => Nat.le_trans (Nat.le_add_left _ _) (tower_grows c n)⟩
  | add _ _ i j => exact (combine i j).1
  | mul _ _ i j => exact (combine i j).2
  | exp p i =>
    obtain ⟨k,hk⟩ := i
    exact ⟨k+1,fun n => Nat.pow_le_pow_right (by decide) (hk n)⟩
  | pow p k i =>
    induction k with
    | zero => exact ⟨0,fun n => by simp [EB.eval,tower]⟩
    | succ k h =>
      simp only [EB.eval, Nat.pow_succ]
      exact (combine h i).2

end Sep.Bin
