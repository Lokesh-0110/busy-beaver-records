import Separation.Binary
import Separation.EClock
import Separation.ECompile
import Separation.Base

/-!
# Two clocks on the same multitape oracle machines

Both relations require a halt on each word. For the countable enumeration
of total functionals we can safely replace timeouts by false, because a
bounded simulation with that default compiles to an actual halting program.
-/
namespace Robust.Classic
open Sep.Bin

def Elementary (X D : Lang) : Prop :=
  ∃ (p : List Instr) (k : Nat), ∀ x, run p D x (tower k x.length) = some (X x)

end Robust.Classic

namespace Robust.Low
variable {D A : Lang} {α β : Type} [Wire α] [Wire β] {f : α → β}

theorem FP.subst (h : FP D f) (g : FP A D) : FP A f := by
  induction h with
  | ident => exact .ident
  | const b => exact .const b
  | pair _ _ i j => exact .pair i j
  | comp _ _ i j => exact .comp i j
  | fst => exact .fst
  | snd => exact .snd
  | cond _ _ _ i j k => exact .cond i j k
  | push b => exact .push b
  | head => exact .head
  | tail => exact .tail
  | len => exact .len
  | empty => exact .empty
  | ask => exact g
  | recode u _ a b i => exact .recode u i a b
  | iter _ _ _ step bound i j k => exact .iter i j k step bound

end Robust.Low

namespace Sep.Bin
open Robust Robust.Low Robust.Classic

def lang (X : Real) : Lang := fun w => X (idx w)
def real (X : Lang) : Real := fun n => X (word n)

@[simp] theorem to_lang (X : Lang) : lang (real X) = X := by funext w; simp [lang,real]
@[simp] theorem to_real (X : Real) : real (lang X) = X := by funext i; simp [lang,real]

def time (e : Bool) (k : Nat) (w : Word) := if e then tower k w.length else clock k w

def Reduces (e : Bool) (X D : Lang) :=
  ∃ (p : List Instr) (k : Nat), ∀ w, run p D w (time e k w) = some (X w)

def answer (e : Bool) (p : List Instr) (k : Nat) (D : Lang) : Lang :=
  fun w => (run p D w (time e k w)).getD false

variable {D X Y : Lang} {e : Bool}

private theorem getBit : FP D (fun o : Option Bool => o.getD false) :=
  .recode (fun o => Robust.Low.pack o) .head (fun _ => rfl) (by rintro (_|b) <;> rfl)

theorem ansPoly (p : List Instr) (k : Nat) : FP D (answer false p k D) :=
  getBit.comp ((runFP p).comp (.pair .ident (FP.pow k)))

theorem ansElem (p : List Instr) (k : Nat) : EF D (answer true p k D) :=
  getBit.ef.comp ((runFP p).ef.comp (.pair .ident (ef_clock k)))

theorem fromEF (h : EF D X) : Reduces true X D := by
  obtain ⟨p,c,hc⟩ := h.tape
  obtain ⟨k,hk⟩ := clock_bound c
  exact ⟨p,k,fun w => mono _ _ _ _ _ _ (hk w.length) (hc w)⟩

theorem fromFP (h : FP D X) : Reduces e X D := by
  cases e with
  | false => exact of_stack_poly h.stack
  | true => exact fromEF h.ef

theorem answer_eq {p : List Instr} {k : Nat}
    (h : ∀ w, run p D w (time e k w) = some (X w)) : answer e p k D = X := by
  funext w
  rw [answer,h]
  rfl

theorem Reduces.fp (h : Reduces false X D) : FP D X := by
  obtain ⟨p,k,hp⟩ := h
  exact (answer_eq hp) ▸ ansPoly p k

theorem Reduces.ef (h : Reduces true X D) : EF D X := by
  obtain ⟨p,k,hp⟩ := h
  exact (answer_eq hp) ▸ ansElem p k

theorem Reduces.trans (h : Reduces e X Y) (g : Reduces e Y D) : Reduces e X D := by
  cases e
  · exact fromFP (h.fp.subst g.fp)
  · exact fromEF (h.ef.subst g.ef)

theorem ansReduces (e : Bool) (p : List Instr) (k : Nat) : Reduces e (answer e p k D) D := by
  cases e
  · exact fromFP (ansPoly p k)
  · exact fromEF (ansElem p k)

end Sep.Bin
