module
public import Elementary.Degrees
public import Elementary.Tables
public import Elementary.Bridge

/-! # Elementary functions on oracle prefixes -/
@[expose] public section
open OAI.TuringRigidity
open TT (pre)
namespace Elementary
open Interpolation (Word number)

theorem number_sum {n : ℕ} (w : Word n) :
    number w = ∑ j : Fin n, (w j).toNat * 2^j.val := by
  induction n with
  | zero => simp [number]
  | succ n ih =>
    rw [number,Fin.sum_univ_succ,ih,Finset.mul_sum]
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
    have e : (if w 0 then 1 else 0) = (w 0).toNat := by cases w 0 <;> rfl
    rw [e,add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intros
    ring

theorem prefix_code_eq {n : ℕ} (w : Word n) :
    wordCode (List.ofFn w) = 2^n + number w := by
  induction n with
  | zero => simp [number,wordCode]
  | succ n ih =>
    rw [List.ofFn_succ,wordCode,ih,number,pow_succ]
    cases w 0 <;> simp <;> omega

theorem pre_eq_ofFn (X : Oracle) (n : ℕ) :
    pre X n = List.ofFn (fun j : Fin n => X j.val) := by
  apply List.ext_getElem
  · simp [TT.length_pre]
  · intro j h k
    simp [pre]

variable {α : Type} {c : Ctx α} {n i : α → ℕ} {X Y H : α → Oracle}

theorem O.number (hx : O c X) (hn : N c n) :
    N c (fun x => Interpolation.number (n := n x) (fun j => X x j.val)) := by
  simp only [number_sum]
  apply N.sum hn
  exact (hx.weaken.read (N.finVal c n)).num.mul (N.finVal c n).pow2

theorem O.wordCode (hx : O c X) (hn : N c n) :
    N c (fun x => Elementary.wordCode (pre (X x) (n x))) := by
  simp only [pre_eq_ofFn,prefix_code_eq]
  exact hn.pow2.add (hx.number hn)

theorem code_red (k : ℕ) (X : Oracle) : ERed (Interpolation.code k X) X := by
  refine ⟨_,ef_of_B (F := Interpolation.code k) ?_,rfl⟩
  let hi := N.idx root
  have hv := (O.base root).number (hi.left.add (N.const _ 1))
  refine (((N.const root k).le hi.left).and (hi.right.eq hv)).bool ?_
  intro x
  exact decide_eq_true_iff

theorem N.chooseBound {g : α → ℕ} (hn : N c n) (hl : ∀ x, g x < n x)
    (hp : EP (c.fin n) (fun z => z.2.val = g z.1)) : N c g := by
  have ht := hp.ite (N.finVal c n) (N.const _ 0)
  refine (N.sum (f := fun x j => if j.val = g x then j.val else 0) hn ht).congr ?_
  intro x
  rw [Finset.sum_eq_single (⟨g x,hl x⟩ : Fin (n x))]
  · simp
  · intro j _ h
    exact ite_eq_right (fun he => h (Fin.ext he))
  · simp

theorem label_iff (H : Oracle) (p : List Bool) (j : ℕ) :
    j = label H p ↔ (j = p.length ∨ H (address p j) = false) ∧
      ∀ i : Fin j, ¬(i.val = p.length ∨ H (address p i) = false) := by
  let h : ∃ j, j = p.length ∨ H (address p j) = false := ⟨_,Or.inl rfl⟩
  constructor
  · rintro rfl
    exact ⟨Nat.find_spec h,fun i => Nat.find_min h i.isLt⟩
  · rintro ⟨hj,hmin⟩
    exact le_antisymm (le_of_not_gt fun he => hmin ⟨_,he⟩ (Nat.find_spec h)) (Nat.find_min' h hj)

theorem O.stop (hh : O c H) (hx : O c X) (hn : N c n) (hi : N c i) :
    EP c (fun x => i x = (pre (X x) (n x)).length ∨
      H x (address (pre (X x) (n x)) (i x)) = false) := by
  simp only [TT.length_pre]
  exact (hi.eq hn).or (hh.read ((hx.wordCode hn).pair hi)).isFalse

theorem O.label (hh : O c H) (hx : O c X) (hn : N c n) :
    N c (fun x => Elementary.label (H x) (pre (X x) (n x))) := by
  let m := fun x => n x + 1
  refine N.chooseBound (hn.add (N.const c 1)) ?_ ?_
  · intro x
    exact Nat.lt_succ_of_le ((label_le _ _).trans_eq (TT.length_pre _ _))
  simp only [label_iff]
  refine (hh.weaken.stop hx.weaken hn.weaken (N.finVal c m)).and ?_
  apply EP.allFin (N.finVal c m)
  exact (hh.weaken.weaken.stop hx.weaken.weaken hn.weaken.weaken (N.finVal _ _)).not

end Elementary
