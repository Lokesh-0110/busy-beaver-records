import Robust.Classic
import Robust.StackProbeFields
import Robust.Fields

/-!
# Binary coding of three-symbol tapes

A cell uses a presence bit and a data bit. Each tape is a pair of
cell lists, and a tape array is a list of marked tape encodings.
Moving the head transfers one cell between the two lists, supplying
a blank when the source list is empty.
-/

namespace Robust.Classic
open Low

private def cells : List Cell → Word
  | [] => []
  | c :: cs => c.isSome :: c.getD false :: cells cs

private theorem cells_length (cs : List Cell) : (cells cs).length = 2*cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [cells,List.length_cons,ih]; omega

local instance : Wire (List Cell) := ⟨cells⟩
instance tapeWire : Wire Tape := ⟨fun t => marked (cells t.left) (cells t.right)⟩
instance tapesWire : Wire (List Tape) := ⟨fun ts => pack (ts.map pack : List Word)⟩

@[simp] theorem tape_size (t : Tape) :
    size t = 4*t.left.length + 1 + 2*t.right.length := by
  change (marked (cells t.left) (cells t.right)).length = _
  rw [marked_length,cells_length,cells_length]
  omega

@[simp] theorem tapes_nil_size : size ([] : List Tape) = 0 := rfl

@[simp] theorem tapes_cons_size (t : Tape) (ts : List Tape) :
    size (t::ts) = 2*size t + 1 + size ts :=
  stack_cons_size (pack t) (ts.map pack)

variable {D : Lang}

private theorem headCellFP : FP D (fun cs : List Cell => cs.headD none) := by
  have test : FP D (fun w : Word => if w.headD false then [w.tail.headD false] else []) :=
    .cond .head ((FP.head.comp .tail).prepend (.const [])) (.const [])
  refine .recode cells test (fun _ => rfl) ?_
  rintro (_ | ⟨_|b,cs⟩) <;> rfl

private theorem tailCellsFP : FP D (fun cs : List Cell => cs.tail) := by
  refine .recode cells (FP.tail.comp .tail) (fun _ => rfl) ?_
  rintro (_ | ⟨c,cs⟩) <;> rfl

private theorem consCellFP : FP D (fun p : Cell × List Cell => p.1 :: p.2) := by
  have test : FP D (fun p : Word × Word =>
      (!p.1.isEmpty) :: p.1.headD false :: p.2) :=
    (FP.bnot.comp (FP.empty.comp .fst)).prepend ((FP.head.comp .fst).prepend .snd)
  refine .recode (fun p => (pack p.1,cells p.2)) test (fun _ => rfl) ?_
  rintro ⟨_|b,cs⟩ <;> rfl

private theorem sidesFP : FP D (fun t : Tape => (t.left,t.right)) :=
  .recode id .ident (fun _ => rfl) (fun _ => rfl)

private theorem mkFP : FP D (fun p : List Cell × List Cell => Tape.mk p.1 p.2) :=
  .recode id .ident (fun _ => rfl) (fun _ => rfl)

theorem scanFP : FP D Tape.scan := headCellFP.comp sidesFP.getR

theorem writeFP (b : Cell) : FP D (fun t : Tape => t.write b) :=
  mkFP.comp (.pair sidesFP.getL
    (consCellFP.comp (.pair (.const b) (tailCellsFP.comp sidesFP.getR))))

theorem moveLFP : FP D Tape.moveL :=
  mkFP.comp (.pair (tailCellsFP.comp sidesFP.getL)
    (consCellFP.comp (.pair (headCellFP.comp sidesFP.getL) sidesFP.getR)))

theorem moveRFP : FP D Tape.moveR :=
  mkFP.comp (.pair (consCellFP.comp (.pair (headCellFP.comp sidesFP.getR) sidesFP.getL))
    (tailCellsFP.comp sidesFP.getR))

private theorem consTapeFP : FP D (fun p : Tape × List Tape => p.1 :: p.2) :=
  .recode id .ident (fun _ => rfl) (fun _ => rfl)

/-- At the end of the array the default tape still has a delimiter.
Insert it explicitly before splitting off a field. -/
private theorem unconsFP : FP D (fun ts : List Tape => (ts.headD default,ts.tail)) := by
  have read : FP D (fun ws : List Word =>
      if (pack ws).isEmpty then (pack (default : Tape),[]) else (ws.headD [],ws.tail)) :=
    .cond (FP.empty.comp FP.wire) (.const _) FP.popField
  refine .recode (fun ts => ts.map pack) read (fun _ => rfl) ?_
  rintro (_ | ⟨t,ts⟩)
  · rfl
  · have nonempty : (pack (pack t :: ts.map pack)).isEmpty = false := by
      change (marked (pack t) (pack (ts.map pack))).isEmpty = false
      cases pack t <;> rfl
    simp only [List.map_cons, nonempty, Bool.false_eq_true, if_false]
    rfl

private theorem marked_input (x : Word) :
    marked x [] = cells (x.map some) ++ [false] := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [marked,ih,cells]

private theorem inputFP : FP D (fun x : Word => x.map some) := by
  have f : FP D (fun x : Word => (marked x []).reverse.tail.reverse) :=
    FP.reverse.comp (FP.tail.comp (FP.reverse.comp (FP.marked.comp (.pair .ident (.const [])))))
  refine .recode id f (fun _ => rfl) ?_
  intro x
  rw [marked_input]
  simp
  rfl

theorem initialFP : FP D (fun x : Word => [Tape.mk [] (x.map some)]) :=
  consTapeFP.comp (.pair (mkFP.comp (.pair (.const []) inputFP)) (.const []))

theorem readFP (i : Nat) : FP D (fun ts : List Tape => ts.getD i default) := by
  induction i with
  | zero => exact unconsFP.getL.congr (by rintro (_ | ⟨t,ts⟩) <;> rfl)
  | succ i ih =>
    exact (ih.comp unconsFP.getR).congr (by rintro (_ | ⟨t,ts⟩) <;> rfl)

theorem putFP (i : Nat) : FP D (fun p : Tape × List Tape => put i p.1 p.2) := by
  induction i with
  | zero =>
    refine (consTapeFP.comp (.pair .fst (unconsFP.getR.comp .snd))).congr ?_
    rintro ⟨t,_|⟨u,ts⟩⟩ <;> rfl
  | succ i ih =>
    refine (consTapeFP.comp (.pair (unconsFP.getL.comp .snd)
      (ih.comp (.pair .fst (unconsFP.getR.comp .snd))))).congr ?_
    rintro ⟨t,_|⟨u,ts⟩⟩ <;> rfl

end Robust.Classic
