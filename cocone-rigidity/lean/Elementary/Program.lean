module
public import Elementary.Cube
public import RequestProject.TT.Mask
/-! # Elementary oracle programs
Arithmetic, oracle substitution, bounded sums and value-bounded iteration.
-/
@[expose] public section
open OAI.TuringRigidity
namespace Elementary
inductive Clock where
  | input
  | num (n : ℕ)
  | add (a b : Clock)
  | mul (a b : Clock)
  | exp (a : Clock)

def Clock.val : Clock → ℕ → ℕ
  | .input, n => n
  | .num k, _ => k
  | .add a b, n => a.val n + b.val n
  | .mul a b, n => a.val n * b.val n
  | .exp a, n => 2 ^ a.val n

theorem Clock.mono (a : Clock) : Monotone a.val := by
  intro n m h
  induction a with
  | input => exact h
  | num => exact le_rfl
  | add _ _ ha hb => exact Nat.add_le_add ha hb
  | mul _ _ ha hb => exact Nat.mul_le_mul ha hb
  | exp _ ha => exact Nat.pow_le_pow_right (by decide) ha

def Clock.subst (k : Clock) : Clock → Clock
  | .input => k
  | .num n => .num n
  | .add a b => .add (k.subst a) (k.subst b)
  | .mul a b => .mul (k.subst a) (k.subst b)
  | .exp a => .exp (k.subst a)

@[simp] theorem Clock.val_subst (k a : Clock) (n : ℕ) :
    (k.subst a).val n = a.val (k.val n) := by
  induction a <;> simp_all [Clock.subst,Clock.val]

def op : ℕ → ℕ → ℕ → ℕ
  | 0, x,y => x+y
  | 1, x,y => x*y
  | 2, x,y => x-y
  | 3, x,y => x/y
  | 4, x,y => x%y
  | 5, x,_ => 2^x
  | 6, x,y => Nat.pair x y
  | 7, x,_ => x.unpair.1
  | 8, x,_ => x.unpair.2
  | 9, x,y => (decide (x = y)).toNat
  | 10,x,y => (decide (x < y)).toNat
  | 11,x,y => (x.testBit y).toNat
  | _,_,_ => 0
inductive Prog where
  | input
  | num (n : ℕ)
  | bin (k : ℕ) (a b : Prog)
  | ask (a : Prog)
  | sum (n body : Prog)
  | call (f g arg : Prog)
  | loop (n cap init step : Prog)
namespace Prog

def eval : Prog → Oracle → ℕ → ℕ
  | .input, _, i => i
  | .num n, _, _ => n
  | .bin k a b, X, i => op k (a.eval X i) (b.eval X i)
  | .ask a, X, i => (X (a.eval X i)).toNat
  | .sum a b, X, i => ∑ j : Fin (a.eval X i), b.eval X (Nat.pair i j.val)
  | .call f g a, X, i =>
      f.eval (fun j => decide (g.eval X (Nat.pair i j) = 1)) (a.eval X i)
  | .loop n c a b, X, i =>
      (fun x => min (b.eval X x) (c.eval X i))^[n.eval X i] (min (a.eval X i) (c.eval X i))

def output (p : Prog) (X : Oracle) : Oracle := fun i => decide (p.eval X i = 1)
end Prog
def EFun (f : Oracle → Oracle) : Prop := ∃ p : Prog, p.output = f
end Elementary
