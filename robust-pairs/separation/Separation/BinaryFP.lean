import Separation.Binary

/-!
# Polynomial-time binary operations

A right-to-left pass over the digits computes increment with carry,
decrement with borrow, and the number of trailing ones in the index.
Only the conversion from unary uses an iteration as long as the number.
-/

namespace Sep.Bin
open Robust Robust.Low
variable {D : Lang}

/-- Read the reversed word from left to right. The state contains the
unread part, the suffix of the original word already processed, and its
value under f. This checks a linear bound at *every* intermediate step. -/
private theorem right_pass {α : Type} [Wire α] {f : Word → α} {g : Word × α → α}
    (hf : FP D g) (step : ∀ b w, f (b :: w) = g (b :: w, f w))
    (bound : ∀ w, size (f w) ≤ w.length + 1) : FP D f := by
  let state := fun (w : Word) i =>
    (w.drop i, (w.take i).reverse, f (w.take i).reverse)
  let restore := fun s : Word × Word × α => s.1.headD false :: s.2.1
  let next := fun s : Word × Word × α =>
    (s.1.tail, restore s, g (restore s, s.2.2))
  have fr : FP D restore := .comp .cons (.pair (.comp .head .fst) (.comp .fst .snd))
  have fn : FP D next :=
    .pair (.comp .tail .fst) (.pair fr (hf.comp (.pair fr (.comp .snd .snd))))
  have it : FP D (fun w : Word => state w w.length) := by
    refine FP.iter (s := state) .len (.pair .ident (.const ([], f []))) fn ?_ ?_
    · intro w i hi
      simp only [state, next, restore, List.tail_drop]
      rw [List.take_succ_eq_append_getElem hi, List.drop_eq_getElem_cons hi]
      simp only [List.reverse_append, List.headD_cons]
      rw [← step]
      rfl
    · refine ⟨.add (.mul (.fixed 5) .arg) (.fixed 3), ?_⟩
      intro w i hi
      have := bound (w.take i).reverse
      simp only [state, size_pair, size_word, List.length_drop, List.length_take,
        List.length_reverse, Budget.eval] at *
      omega
  exact (FP.snd.comp (FP.snd.comp (it.comp .reverse))).congr (by
    intro w; simp only [state, List.take_length, List.reverse_reverse])

def inc : Word → Word
  | [] => [false]
  | false :: w => true :: w
  | true :: w => false :: inc w

def dec : Word → Word
  | [] => []
  | true :: w => false :: w
  | false :: w => if w.isEmpty then [] else true :: dec w

theorem idx_inc (w : Word) : idx (inc w) = idx w + 1 := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [idx, inc, ih] <;> omega

theorem idx_dec (w : Word) : idx (dec w) = idx w - 1 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | true => simp [dec, idx]
    | false =>
      cases w with
      | nil => rfl
      | cons c w =>
        simp only [dec, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, idx]
        rw [ih]
        simp only [idx]
        split <;> omega

theorem fp_inc : FP D inc := by
  let step := fun p : Word × Word =>
    if p.1.headD false then false :: p.2 else true :: p.1.tail
  have h : FP D step :=
    .cond (.comp .head .fst) (.comp (.push false) .snd) (.comp (.push true) (.comp .tail .fst))
  apply right_pass h
  · intro b w
    cases b <;> rfl
  · intro w
    rw [size_word]
    induction w with
    | nil => decide
    | cons b w ih => cases b <;> simp [inc] <;> omega

theorem fp_dec : FP D dec := by
  let step := fun p : Word × Word =>
    if p.1.headD false then false :: p.1.tail
    else if p.1.tail.isEmpty then [] else true :: p.2
  have h : FP D step :=
    .cond (.comp .head .fst) (.comp (.push false) (.comp .tail .fst))
      (.cond (.comp .empty (.comp .tail .fst)) (.const []) (.comp (.push true) .snd))
  apply right_pass h
  · intro b w
    cases b <;> rfl
  · intro w
    rw [size_word]
    induction w with
    | nil => decide
    | cons b w ih =>
      cases b
      · rw [dec]; split <;> simp <;> omega
      · simp [dec]

theorem fp_word : FP D word := by
  refine FP.iter (s := fun (_ : Nat) i => word i) .ident (.const (word 0)) fp_inc ?_ ?_
  · intro x i _
    rw [← word_idx (inc (word i)), idx_inc, idx_word]
  · refine ⟨.arg, ?_⟩
    intro n i hi
    simp only [size_word, size_nat, Budget.eval]
    exact Nat.le_trans (len_le i i Nat.lt_two_pow_self) hi

theorem fp_half : FP D (fun w => word (idx w / 2)) := by
  have h : FP D (fun w : Word => if w.headD false then inc w.tail else w.tail) :=
    .cond .head (fp_inc.comp .tail) .tail
  apply h.congr
  rintro (_ | ⟨b,w⟩)
  · exact (word_idx []).symm
  · cases b <;> simp only [List.headD_cons, List.tail_cons, Bool.false_eq_true, ↓reduceIte, idx]
    · rw [show (2 * idx w + 1) / 2 = idx w by omega, word_idx]
    · rw [show (2 * idx w + 2) / 2 = idx (inc w) by rw [idx_inc]; omega, word_idx]

theorem fp_even : FP D (fun w => word (2 * idx w)) := by
  apply (fp_dec.comp (.push false)).congr
  intro w
  rw [← word_idx (dec (false :: w)), idx_dec, idx]
  simp

theorem fp_odd : FP D (fun w => word (2 * idx w + 1)) := by
  apply (FP.push false).congr
  intro w
  exact (word_idx (false :: w)).symm

theorem fp_parity : FP D (fun w => decide (idx w % 2 = 0)) := by
  have h : FP D (fun w : Word => if w.isEmpty then true else w.headD false) :=
    .cond .empty (.const true) .head
  apply h.congr
  rintro (_ | ⟨b,w⟩)
  · rfl
  · cases b <;> simp [idx, Nat.mul_add_mod]

private theorem col_cons (b : Bool) (w : Word) :
    Word.codec.fst (idx (b :: w)) = if b then 0 else Word.codec.fst (idx w) + 1 := by
  cases b
  · change (Word.unpair (2 * idx w + 1)).1 = (Word.unpair (idx w)).1 + 1
    rw [Word.unpair, dif_neg (by omega), show (2 * idx w + 1)/2 = idx w by omega]
  · change (Word.unpair (2 * idx w + 2)).1 = 0
    rw [Word.unpair, dif_pos (by omega)]

theorem fp_col : FP D (fun w => word (Word.codec.fst (idx w))) := by
  let step := fun p : Word × Nat => if p.1.headD false then 0 else p.2+1
  have h : FP D step := .cond (.comp .head .fst) (.const 0) (.comp .succ .snd)
  have f : FP D (fun w => Word.codec.fst (idx w)) := by
    apply right_pass h
    · intro b w
      exact col_cons b w
    · intro w
      rw [size_nat]
      induction w with
      | nil =>
        change (Word.unpair 0).1 ≤ 1
        rw [Word.unpair, dif_pos (by decide)]
        decide
      | cons b w ih =>
        rw [col_cons, List.length_cons]
        split <;> omega
  exact fp_word.comp f

end Sep.Bin
