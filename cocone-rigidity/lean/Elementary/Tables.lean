module
public import Elementary.Expressions
public import Elementary.Interpolation

/-! # Quantifying over all assignments of a finite number of oracle bits
We implement this by a bounded sum over ordinary binary numerals.
-/
@[expose] public section
open OAI.TuringRigidity
namespace Elementary
open Interpolation (Word number)

theorem number_bit {n : ℕ} (t : Word n) (j : Fin n) :
    (number t).testBit j.val = t j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    have he : number t = Nat.bit (t 0) (number (n := n) (fun k => t k.succ)) := by
      rw [Interpolation.number,Nat.bit_val]
      cases t 0 <;> rfl
    rw [he]
    induction j using Fin.cases with
    | zero => exact Nat.testBit_bit_zero _ _
    | succ j =>
      rw [Fin.val_succ,Nat.testBit_bit_succ]
      exact ih (fun k => t k.succ) j

noncomputable def wordEquiv (n : ℕ) : Word n ≃ Fin (2^n) :=
  Equiv.ofBijective (fun p => ⟨number p,Interpolation.number_lt p⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => Interpolation.number_injective n (congrArg Fin.val h),
        by simp [Word]⟩)

def flat {r m : ℕ} (t : Fin r → Fin m → Bool) : Word (r*m) :=
  fun j => t (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

def flatEquiv (r m : ℕ) : (Fin r → Fin m → Bool) ≃ Word (r*m) where
  toFun := flat
  invFun f i j := f (finProdFinEquiv (i,j))
  left_inv t := by funext i j; simp [flat]
  right_inv t := by funext i; exact congrArg t (finProdFinEquiv.apply_symm_apply i)
noncomputable def tabEquiv (r m : ℕ) := (flatEquiv r m).trans (wordEquiv _)

def access {r m : ℕ} (t : Fin r → Fin m → Bool) (a j : ℕ) : Bool :=
  if ha : a < r then if hj : j < m then t ⟨a,ha⟩ ⟨j,hj⟩ else false else false

theorem flat_bit {r m : ℕ} (t : Fin r → Fin m → Bool) (a : Fin r) (j : Fin m) :
    (number (flat t)).testBit (j.val + m*a.val) = t a j := by
  have h := number_bit (flat t) (finProdFinEquiv (a,j))
  exact h.trans (by simp [flat])

variable {α : Type} {c : Ctx α} {r m : α → ℕ}
def Ctx.tabs (c : Ctx α) (r m : α → ℕ) :=
  c.extend (V := fun x => Fin (r x) → Fin (m x) → Bool) (fun _ t => number (flat t))

theorem tab_oracle (hr : N c r) (hm : N c m)
    {i : (Σ x, Fin (r x) → Fin (m x) → Bool) → ℕ} (hi : N (c.tabs r m) i) :
    O (c.tabs r m) (fun z => access z.2 (i z)) := by
  let d := c.tabs r m
  have he : N d (fun z => number (flat z.2)) := N.bound c _
  have hr' : N d (fun z => r z.1) := hr.weaken
  have hm' : N d (fun z => m z.1) := hm.weaken
  let j := N.snd d
  refine (((hi.up.lt hr'.up).and (j.lt hm'.up)).bite
    (he.up.bit (j.add (hm'.up.mul hi.up))) (B.const _ false)).congr ?_
  rintro ⟨z,n⟩
  by_cases ha : i z < r z.1
  · by_cases hj : n < m z.1
    · simp only [ha,hj,and_self,ite_true,access,dite_true]
      exact flat_bit z.2 ⟨_,ha⟩ ⟨_,hj⟩
    · simp [access,ha,hj]
  · simp [access,ha]

theorem N.sumTabs {f : ∀ x, (Fin (r x) → Fin (m x) → Bool) → ℕ}
    (hr : N c r) (hm : N c m) (h : N (c.tabs r m) (fun z => f z.1 z.2)) :
    N c (fun x => ∑ t, f x t) := by
  obtain ⟨a,ha⟩ := (hr.mul hm).pow2
  obtain ⟨b,hb⟩ := h
  refine ⟨.sum a b,fun x => ?_⟩
  rw [Prog.eval,ha]
  symm
  apply Fintype.sum_equiv (tabEquiv (r x) (m x))
  intro t
  exact (hb ⟨x,t⟩).symm

theorem EP.exTabs {p : ∀ x, (Fin (r x) → Fin (m x) → Bool) → Prop}
    (hr : N c r) (hm : N c m) (h : EP (c.tabs r m) (fun z => p z.1 z.2)) :
    EP c (fun x => ∃ t, p x t) := by
  classical
  have hs := N.sumTabs (f := fun x t => if p x t then 1 else 0) hr hm h.num
  exact (hs.eq (N.const _ 0)).not.congr (by intro x; simp)
end Elementary
