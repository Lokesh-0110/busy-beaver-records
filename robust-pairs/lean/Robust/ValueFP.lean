import Robust.Fields
import Robust.Value

/-!
# A quadratic wire representation of machine values

Each node is prefixed with its mass and a tag. It takes exactly
16 times the square of its mass in bits, including its children. In a
pair, the two child strings occur verbatim. Reading the first child's
mass gives the offset of the second child. This avoids the exponential
growth from repeatedly escaping nested data.
-/

namespace Robust.Low
open Robust.VM
namespace Boxes

def space (m : Nat) := 16*m*m

def build (m tag : Nat) (w : Word) : Word :=
  let pad := space m - (2*m + 2*tag + 2 + w.length)
  marked (pack m) (marked (pack tag) (w ++ pack pad))

def serial : Value → Word
  | .bit b => build 2 0 (marked (pack b) [])
  | .word w => build (w.length+1) 1 (marked w [])
  | .num n => build (n+1) 2 (marked (pack n) [])
  | .opt o => build 3 3 (marked (pack o) [])
  | .pair x y => build (x.mass+y.mass+1) 4 (serial x ++ serial y)

theorem build_length (m tag : Nat) (w : Word)
    (fit : 2*m + 2*tag + 2 + w.length ≤ space m) :
    (build m tag w).length = space m := by
  simp only [build,marked_length,pack_nat,List.length_append,List.length_replicate]
  omega

private theorem pair_room (m n : Nat) :
    2*(m+n+1) + 2*4 + 2 + (space m + space n) ≤ space (m+n+1) := by
  simp only [space,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc]
  omega

theorem serial_length (x : Value) : (serial x).length = space x.mass := by
  induction x with
  | bit b =>
    rw [serial,Value.mass]
    apply build_length
    simp [space, marked_length]
  | word w =>
    rw [serial,Value.mass]
    apply build_length
    have h := Nat.le_mul_of_pos_right (m := w.length+1) (16*(w.length+1)) (Nat.succ_pos w.length)
    simp only [space,marked_length,List.length_nil]
    omega
  | num n =>
    rw [serial,Value.mass]
    apply build_length
    have h := Nat.le_mul_of_pos_right (m := n+1) (16*(n+1)) (Nat.succ_pos n)
    simp only [space,marked_length,pack_nat,List.length_replicate,List.length_nil]
    omega
  | opt o =>
    rw [serial,Value.mass]
    apply build_length
    cases o <;> simp [space,marked_length,show ∀ x : Option Bool, pack x = x.toList from fun _ => rfl]
  | pair x y hx hy =>
    rw [serial,Value.mass]
    apply build_length
    rw [List.length_append,hx,hy]
    exact pair_room _ _

end Boxes

instance : Wire Value := ⟨Boxes.serial⟩

theorem size_value (v : Value) : size v = 16 * v.mass * v.mass := Boxes.serial_length v


namespace Boxes

def mass (w : Word) := (splitMark w).1.length
def tag (w : Word) := mass (splitMark w).2
def body (w : Word) := (splitMark (splitMark w).2).2
def leaf (w : Word) := (splitMark (body w)).1
def first (w : Word) := (body w).take (space (mass (body w)))
def after (w : Word) := (body w).drop (space (mass (body w)))
def second (w : Word) := (after w).take (space (mass (after w)))

theorem marked_append (w v r : Word) : marked w v ++ r = marked w (v ++ r) := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [marked,List.cons_append,ih]

@[simp] theorem mass_build (m t : Nat) (w : Word) : mass (build m t w) = m := by
  simp [mass,build]

@[simp] theorem mass_serial (x : Value) : mass (serial x) = x.mass := by
  cases x <;> simp only [Value.mass,serial,mass_build]

@[simp] theorem mass_serial_append (x : Value) (r : Word) :
    mass (serial x ++ r) = x.mass := by
  cases x <;> simp [Value.mass,serial,build,marked_append,mass]

@[simp] theorem tag_build (m t : Nat) (w : Word) : tag (build m t w) = t := by
  simp [tag,build,mass]

@[simp] theorem leaf_build (m t : Nat) (w : Word) :
    leaf (build m t (marked w [])) = w := by
  simp only [leaf,body,build,splitMark_marked,marked_append]

theorem fields (x y : Value) :
    ∃ pad, body (serial (Value.pair x y)) = serial x ++ (serial y ++ pad) := by
  simp only [body,serial,build,splitMark_marked,List.append_assoc]
  exact ⟨_,rfl⟩

@[simp] theorem first_pair (x y : Value) : first (serial (Value.pair x y)) = serial x := by
  obtain ⟨pad,h⟩ := fields x y
  rw [first,h,mass_serial_append,← serial_length,List.take_left]

@[simp] theorem second_pair (x y : Value) : second (serial (Value.pair x y)) = serial y := by
  obtain ⟨pad,h⟩ := fields x y
  have eq : after (serial (Value.pair x y)) = serial y ++ pad := by
    rw [after,h,mass_serial_append,← serial_length,List.drop_left]
  rw [second,eq,mass_serial_append,← serial_length,List.take_left]

end Boxes

namespace FP
open Boxes
variable {D : Lang}

private theorem fromWord {α β : Type} [Wire α] [Wire β] {f : α → β} {g : α → Word}
    (h : FP D g) (e : ∀ x, g x = pack (f x)) : FP D f :=
  .recode id h (fun _ => rfl) e

private theorem ser : FP D serial := FP.wire

private theorem massWord : FP D mass := FP.len.comp (FP.fst.comp FP.splitMark)
private theorem tagWord : FP D tag := massWord.comp (FP.snd.comp FP.splitMark)
private theorem bodyWord : FP D body := FP.snd.comp (FP.splitMark.comp (FP.snd.comp FP.splitMark))
private theorem leafWord : FP D leaf := FP.fst.comp (FP.splitMark.comp bodyWord)
private theorem spaceN : FP D space := by unfold space; repeat' fp_base

theorem vMass : FP D Value.mass :=
  (massWord.comp ser).congr mass_serial

private theorem makeBox {α : Type} [Wire α] {m : α → Nat} {w : α → Word}
    (t : Nat) (hm : FP D m) (hw : FP D w) :
    FP D (fun a => build (m a) t (w a)) := by
  have pad : FP D (fun a => space (m a) - (2*m a + 2*t + 2 + (w a).length)) :=
    (spaceN.comp hm).minus (((((FP.const 2).times hm).plus (.const (2*t))).plus
      (.const 2)).plus hw.length)
  exact marked.comp (.pair (wire.comp hm) (marked.comp (.pair (.const (pack t))
    (append.comp (.pair hw (wire.comp pad))))))

theorem vBit : FP D Value.bit :=
  fromWord (makeBox 0 (.const 2) (marked.comp (.pair wire (.const [])))) (by intro; rfl)

theorem vWord : FP D Value.word :=
  fromWord (makeBox 1 (succ.comp .len) (marked.comp (.pair .ident (.const [])))) (by intro; rfl)

theorem vNum : FP D Value.num :=
  fromWord (makeBox 2 succ (marked.comp (.pair wire (.const [])))) (by intro; rfl)

theorem vOpt : FP D Value.opt :=
  fromWord (makeBox 3 (.const 3) (marked.comp (.pair wire (.const [])))) (by intro; rfl)

theorem vPair : FP D (fun p : Value × Value => Value.pair p.1 p.2) :=
  fromWord (makeBox 4 (succ.comp ((vMass.comp .fst).plus (vMass.comp .snd)))
    (append.comp (.pair (ser.comp .fst) (ser.comp .snd)))) (by intro; rfl)

private theorem firstWord : FP D first :=
  FP.take.comp (.pair (spaceN.comp (massWord.comp bodyWord)) bodyWord)
private theorem afterWord : FP D after :=
  FP.drop.comp (.pair (spaceN.comp (massWord.comp bodyWord)) bodyWord)
private theorem secondWord : FP D second :=
  FP.take.comp (.pair (spaceN.comp (massWord.comp afterWord)) afterWord)

private theorem getField {β : Type} [Wire β] {f : Value → β} {read : Word → Word}
    (t : Nat) (defaultVal : β) (h : FP D read)
    (e : ∀ x, (if tag (serial x) = t then read (serial x) else pack defaultVal) = pack (f x)) :
    FP D f :=
  fromWord (testEq (tagWord.comp ser) (.const t) (h.comp ser) (.const (pack defaultVal))) e

theorem vAsBit : FP D Value.asBit := by
  apply getField 0 false leafWord
  intro x
  cases x <;> simp only [serial, tag_build, leaf_build, Value.asBit] <;> rfl

theorem vAsWord : FP D Value.asWord := by
  apply getField 1 [] leafWord
  intro x
  cases x <;> simp only [serial, tag_build, leaf_build, Value.asWord] <;> rfl

theorem vAsNum : FP D Value.asNum := by
  apply getField 2 0 leafWord
  intro x
  cases x <;> simp only [serial, tag_build, leaf_build, Value.asNum] <;> rfl

theorem vAsOpt : FP D Value.asOpt := by
  apply getField 3 none leafWord
  intro x
  cases x <;> simp only [serial, tag_build, leaf_build, Value.asOpt] <;> rfl

theorem vFst : FP D Value.fst := by
  apply getField 4 (.num 0) firstWord
  intro x
  cases x with
  | pair x y =>
    rw [first_pair, if_pos (by rw [serial,tag_build])]
    rfl
  | _ => simp only [serial,tag_build] <;> rfl

theorem vSnd : FP D Value.snd := by
  apply getField 4 (.num 0) secondWord
  intro x
  cases x with
  | pair x y =>
    rw [second_pair, if_pos (by rw [serial,tag_build])]
    rfl
  | _ => simp only [serial,tag_build] <;> rfl

end FP
end Robust.Low
