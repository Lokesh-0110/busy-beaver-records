import Separation.TimeUse
import Separation.EQuery
import Separation.LiftMasks

/-!
# Instantiating the order-theoretic hypotheses for oracle Turing machines

All the closure laws below are derived from computations on tapes. The
two word algebras are used only to give terminating programs.
-/
namespace Sep.Bin
open Robust Robust.Low

variable {D : Lang} {e : Bool} {X Y Z : Real}

private theorem fp_left (X Y : Real) : FP (lang (join X Y)) (lang X) := by
  apply (FP.ask.comp fp_even).congr
  intro w
  simp [lang,join,Nat.mul_div_cancel_left]

private theorem fp_right (X Y : Real) : FP (lang (join X Y)) (lang Y) := by
  apply (FP.ask.comp fp_odd).congr
  intro w
  simp only [lang,idx_word,join]
  rw [if_neg (by omega),show (2*idx w+1)/2 = idx w by omega]

private theorem fp_xor (X Y : Real) : FP (lang (join X Y)) (lang (add X Y)) := by
  apply (FP.cond (fp_left X Y) (FP.bnot.comp (fp_right X Y)) (fp_right X Y)).congr
  intro w
  unfold lang add
  cases X (idx w) <;> cases Y (idx w) <;> rfl

private theorem fp_finite {n : Nat} (h : ∀ i, n ≤ i → X i = false) : FP D (lang X) := by
  induction n generalizing X with
  | zero =>
    exact (FP.const false).congr fun w => (h (idx w) (Nat.zero_le _)).symm
  | succ n ih =>
    let Y : Real := fun i => if i < n then X i else false
    have f : FP D (lang Y) := ih fun i hi => if_neg (Nat.not_lt.mpr hi)
    have test : FP D (fun w => decide (w = word n)) :=
      FP.eqW.comp (.pair .ident (.const (word n)))
    apply (FP.cond test (.const (X n)) f).congr
    intro w
    by_cases hx : w = word n
    · simp [lang,hx]
    have ne : idx w ≠ n := by
      intro he
      exact hx (by rw [← he,word_idx])
    by_cases lt : idx w < n
    · simp [lang,Y,hx,lt]
    · simp [lang,Y,hx,lt,h (idx w) (by omega)]

private theorem join_lub (a : Reduces e (lang X) D) (b : Reduces e (lang Y) D) :
    Reduces e (lang (join X Y)) D := by
  have eq (w : Word) : (if decide (idx w % 2 = 0) then lang X (word (idx w / 2))
      else lang Y (word (idx w / 2))) = lang (join X Y) w := by simp [lang, join]
  cases e
  · exact fromFP ((FP.cond fp_parity (a.fp.comp fp_half) (b.fp.comp fp_half)).congr eq)
  · exact fromEF ((EF.cond fp_parity.ef (a.ef.comp fp_half.ef) (b.ef.comp fp_half.ef)).congr eq)

def model (e : Bool) : Model where
  run := universal e
  cont := universal_cont e
  refl X := (universal_iff _ _ _).mpr (fromFP .ask)
  trans a b := (universal_iff _ _ _).mpr (((universal_iff _ _ _).mp a).trans
    ((universal_iff _ _ _).mp b))
  left X Y := (universal_iff _ _ _).mpr (fromFP (fp_left X Y))
  right X Y := (universal_iff _ _ _).mpr (fromFP (fp_right X Y))
  lub a b := (universal_iff _ _ _).mpr (join_lub ((universal_iff _ _ _).mp a)
    ((universal_iff _ _ _).mp b))
  add X Y := (universal_iff _ _ _).mpr (fromFP (fp_xor X Y))
  finite := by
    rintro X ⟨n,h⟩ Y
    exact (universal_iff _ _ _).mpr (fromFP (fp_finite h))

private theorem fp_pair (i : Nat) :
    FP D (fun w => word (Word.codec.pair i (idx w))) := by
  induction i with
  | zero => exact fp_even
  | succ i ih =>
    apply (fp_odd.comp ih).congr
    intro w
    simp [Word.codec,Word.pair]

theorem arrays (e : Bool) : ArrayOps (model e) Word.codec where
  col X i := by
    apply (universal_iff _ _ _).mpr
    apply fromFP
    apply (FP.ask.comp (fp_pair i)).congr
    intro w
    simp [lang,column]
  mask X Y := by
    apply (universal_iff _ _ _).mpr
    apply fromFP
    apply (FP.cond (fp_left X Y) ((fp_right X Y).comp fp_col) (.const false)).congr
    intro w
    simp [lang,mask]

theorem rich : Rich (model true) where
  sh X := by
    apply (universal_iff _ _ _).mpr
    apply fromFP
    apply (FP.ask.comp fp_inc).congr
    intro w
    simp [lang,shift,idx_inc]
  ask r hr δ X Y := by
    apply (universal_iff _ _ _).mpr
    apply fromEF
    apply (ef_ask (fp_left X Y).ef (fp_right X Y).ef r hr δ).congr
    intro w
    simp [lang]

end Sep.Bin

namespace Sep
open Robust

def poly := Bin.model false
def elem := Bin.model true

theorem poly_fast : Fast poly := fun i => ⟨1+Bin.height i, Bin.universal_bound i⟩
theorem elem_rich : Rich elem := Bin.rich
theorem poly_arrays : ArrayOps poly Word.codec := Bin.arrays false
theorem elem_arrays : ArrayOps elem Word.codec := Bin.arrays true

theorem poly_iff (X Y : Lang) :
    poly.le (Bin.real X) (Bin.real Y) ↔ Classic.Poly X Y := by
  rw [show poly.le = Red (Bin.universal false) from rfl, Bin.universal_iff,
    Bin.to_lang,Bin.to_lang]
  rfl

theorem elem_iff (X Y : Lang) :
    elem.le (Bin.real X) (Bin.real Y) ↔ Classic.Elementary X Y := by
  rw [show elem.le = Red (Bin.universal true) from rfl, Bin.universal_iff,
    Bin.to_lang,Bin.to_lang]
  rfl

end Sep
