import Separation.EF
import Separation.EClock
import Separation.BinaryFP
import Separation.Query

/-!
# Computing the large-address selector in elementary time

The index of a word may have exponential unary size. Once that index
is available, four more exponentiations supply the scan length. The scan
keeps the start address, an offset and the last offset with a positive
answer. The encoding uses only the first r bits of the fixed mask.
-/

namespace Sep.Bin
open Robust Robust.Low

variable {D : Lang}

/-- Read the digits starting with the most significant one. -/
theorem ef_idx : EF D idx := by
  let state := fun (w : Word) (i : Nat) => (w.drop i, idx (w.take i).reverse)
  let next := fun p : Word × Nat =>
    (p.1.tail, 2*p.2 + (if p.1.headD false then 2 else 1))
  have nf : FP D next :=
    .pair (.comp .tail .fst)
      (FP.add.comp (.pair (FP.mul.comp (.pair (.const 2) .snd))
        (.cond (.comp .head .fst) (.const 2) (.const 1))))
  have it : EF D (fun w => state w w.length) := by
    refine EF.iter (s := state) .len (.pair .ident (.const 0)) nf.ef ?_ ?_
    · intro w i hi
      simp only [state, next]
      rw [List.tail_drop, List.take_succ_eq_append_getElem hi, List.drop_eq_getElem_cons hi]
      simp only [List.reverse_append, List.headD_cons]
      rfl
    · refine ⟨.add (.add (.mul (.fixed 2) .arg) (.fixed 1)) (.exp (.add .arg (.fixed 1))), ?_⟩
      intro w i _
      have bound := idx_lt (w.take i).reverse
      simp only [List.length_reverse, List.length_take] at bound
      simp only [state, size_pair, size_word, size_nat, List.length_drop, EB.eval]
      exact Nat.add_le_add (by omega) (Nat.le_trans (Nat.le_of_lt bound)
        (Nat.pow_le_pow_right (by decide) (by omega)))
  exact (EF.snd.comp (it.comp FP.reverse.ef)).congr (by
    intro w
    simp only [state, List.take_length, List.reverse_reverse])

private theorem last_bound (Y : Real) (i : Nat) : lastTrue i Y ≤ i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [lastTrue]
    split <;> omega

/-- The step sees an index and calls the given decision procedure for Y.
The iteration bound is the second input, already in unary. -/
private theorem ef_scan {Y : Real} (hy : EF D Y) :
    EF D (fun p : Nat × Nat => lastTrue p.2 (fun i => Y (p.1 + i))) := by
  let state := fun p : Nat × Nat => fun i : Nat =>
    (p.1, i, lastTrue i (fun j => Y (p.1 + j)))
  let next := fun q : Nat × Nat × Nat =>
    (q.1, q.2.1 + 1, if Y (q.1 + q.2.1) then q.2.1 else q.2.2)
  have nf : EF D next :=
    .pair .fst (.pair (FP.succ.ef.comp (.comp .fst .snd))
      (.cond (hy.comp (FP.add.ef.comp (.pair .fst (.comp .fst .snd))))
        (.comp .fst .snd) (.comp .snd .snd)))
  have it : EF D (fun p : Nat × Nat => state p p.2) := by
    refine EF.iter (s := state) .snd (.pair .fst (.const (0,0))) nf ?_ ?_
    · intro p i _
      rfl
    · refine ⟨.mul (.fixed 3) .arg, ?_⟩
      rintro ⟨n,m⟩ i hi
      have b := last_bound (fun j => Y (n+j)) i
      simp only [state, size_pair, size_nat, EB.eval]
      omega
  exact .comp .snd (.comp .snd it)

private theorem ef_query {X Y : Real} (hx : EF D X) (hy : EF D Y) :
    EF D (query X Y) := by
  have length : EF D (fun n => tier (2 ^ n)) :=
    ef_pow.comp (ef_pow.comp (ef_pow.comp ef_pow))
  exact hx.comp (FP.add.ef.comp (.pair .ident ((ef_scan hy).comp (.pair .ident length))))

/-- A mask of arbitrary origin contributes just a finite table of constants. -/
private theorem fp_table (δ : Real) (r : Nat) :
    FP D (fun i => if i < r then δ i else false) := by
  induction r with
  | zero => simpa using (FP.const (D := D) (α := Nat) false)
  | succ r ih =>
    refine (FP.cond (FP.eqN.comp (.pair .ident (.const r))) (.const (δ r)) ih).congr ?_
    intro i
    simp only [decide_eq_true_eq]
    split
    · subst i
      simp
    · simp only [show i < r+1 ↔ i < r by omega]

private theorem ef_encode {Z : Real} (hz : EF D Z) (r : Nat) (hr : 0 < r) (δ : Real) :
    EF D (enc r δ Z) := by
  have dm := FP.divMod (D := D) r hr
  have table : FP D (fun i => δ (i % r)) :=
    ((fp_table δ r).comp (.comp .snd dm)).congr fun i => if_pos (Nat.mod_lt i hr)
  refine (EF.cond (hz.comp (.comp .fst dm.ef)) table.ef (.const false)).congr ?_
  intro i
  simp only [enc]
  cases Z (i/r) <;> rfl

/-- Query X at the offset selected by Y, then expand each output bit to
the zero block or the mask block. All inputs and queries are binary words. -/
theorem ef_ask {X Y : Lang} (hx : EF D X) (hy : EF D Y)
    (r : Nat) (hr : 0 < r) (δ : Real) :
    EF D (fun w => enc r δ (query (fun n => X (word n)) (fun n => Y (word n))) (idx w)) :=
  (ef_encode (ef_query (hx.comp fp_word.ef) (hy.comp fp_word.ef)) r hr δ).comp ef_idx

end Sep.Bin
