import Robust.ValueFP
import Robust.WordPool

/-!
# Computing primitive instructions, uniformly in their tags

The interpreter's literal, arithmetic and word instructions reduce to
operations on wires. A finite dispatch test selects the requested code,
including a default case for arbitrary unrecognised tags.
-/

namespace Robust.Low.FP
open Robust.VM
variable {D : Lang}

theorem dispatch {α β : Type} [Wire α] [Wire β] (f : Nat → α → β) (n : Nat)
    (d : β) (lo : ∀ i, i < n → FP D (f i)) (hi : ∀ i, n ≤ i → ∀ x, f i x = d) :
    FP D (fun p : Nat × α => f p.1 p.2) := by
  induction n generalizing f with
  | zero => exact (FP.const d).congr fun p => (hi p.1 (Nat.zero_le _) p.2).symm
  | succ n ih =>
    have rest := ih (fun i => f (i+1))
      (fun i h => lo _ (Nat.succ_lt_succ h)) (fun i h => hi _ (Nat.succ_le_succ h))
    exact (FP.cond (isZero.comp .fst) ((lo 0 (Nat.succ_pos n)).comp .snd)
      (rest.comp (.pair (pred.comp .fst) .snd))).congr (by rintro ⟨_|_,x⟩ <;> rfl)

private theorem nonzero : FP D (fun n : Nat => decide (n ≠ 0)) :=
  (bnot.comp isZero).congr (by rintro (_|n) <;> rfl)

private theorem present : FP D (@some Bool) :=
  .recode id .ident (fun _ => rfl) (fun _ => rfl)

private theorem optDecode : FP D decodeOpt :=
  (FP.cond isZero (.const none) (present.comp (nonzero.comp pred))).congr
    (by rintro (_|n) <;> rfl)

private theorem valueLeft : FP D Robust.left := FP.fst.comp splitMark
private theorem valueRight : FP D Robust.right :=
  FP.fst.comp (splitMark.comp (.comp .snd splitMark))

private theorem valueEncode :
    FP D (fun p : Word × Word × Nat => encode p.1 p.2.1 p.2.2) :=
  marked.comp (.pair .fst (marked.comp (.pair (.comp .fst .snd) (wire.comp (.comp .snd .snd)))))

private abbrev Arg := Nat × Nat × Value
private def primitive (i : Nat) (p : Arg) := VM.atom i p.1 p.2.1 p.2.2

set_option maxRecDepth 4096 in
private theorem other (i : Nat) (hi : 24 ≤ i) (x : Arg) :
    primitive i x = Value.bit false := by
  obtain ⟨n,rfl⟩ : ∃ n, i = n+24 := ⟨i-24,by omega⟩
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem allPrimitive
    (hdecode : FP D VM.decodeWord)
    (hat : FP D (fun p : Nat × Nat => (words p.1).getD p.2 []))
    (hcount : FP D (fun n : Nat => (words n).length))
    (i : Nat) (h : i < 24) : FP D (primitive i) := by
  have a : FP D (fun p : Arg => p.1) := .fst
  have c : FP D (fun p : Arg => p.2.1) := .comp .fst .snd
  have v : FP D (fun p : Arg => p.2.2) := .comp .snd .snd
  have l := vFst.comp v
  have r := vSnd.comp v
  have w := vAsWord.comp v
  have n := vAsNum.comp v
  have nums := FP.pair (vAsNum.comp l) (vAsNum.comp r)
  have two := FP.pair (vAsWord.comp l) (vAsWord.comp r)
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i
  · exact vBit.comp (nonzero.comp a)
  · exact vWord.comp (hdecode.comp a)
  · exact vNum.comp a
  · exact vOpt.comp (optDecode.comp a)
  · exact l
  · exact r
  · exact vOpt.comp (present.comp (vAsBit.comp v))
  · exact vNum.comp (add.comp nums)
  · exact vWord.comp (wire.comp n)
  · exact vBit.comp (le.comp nums)
  · exact vBit.comp (eqN.comp nums)
  · exact vNum.comp (div4.comp n)
  · exact vNum.comp (mod4.comp n)
  · exact vNum.comp (lg.comp n)
  · exact vNum.comp (capPow.comp (.pair (w.length.plus (.const 2)) (.pair a c)))
  · exact vNum.comp w.length
  · exact vWord.comp (cons.comp (.pair (vAsBit.comp l) (vAsWord.comp r)))
  · exact vBit.comp (eqW.comp two)
  · exact vWord.comp (valueEncode.comp (.pair (vAsWord.comp l) (.pair (vAsWord.comp r) a)))
  · exact vWord.comp (valueLeft.comp w)
  · exact vWord.comp (valueRight.comp w)
  · exact vWord.comp (hat.comp nums)
  · exact vNum.comp (hcount.comp n)
  · exact vNum.comp (pred.comp n)
  · omega

theorem atomOf
    (hdecode : FP D VM.decodeWord)
    (hat : FP D (fun p : Nat × Nat => (words p.1).getD p.2 []))
    (hcount : FP D (fun n : Nat => (words n).length)) :
    FP D (fun p : Nat × Nat × Nat × Value => VM.atom p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  dispatch primitive 24 (.bit false) (allPrimitive hdecode hat hcount) other

theorem atom :
    FP D (fun p : Nat × Nat × Nat × Value => VM.atom p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  atomOf FP.decodeWord FP.wordAt FP.wordCount

end Robust.Low.FP
