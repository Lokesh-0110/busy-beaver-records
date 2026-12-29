import Robust.Parity

namespace Robust

/-- Data are finite. A dictionary carries a particular representation, so
a term cannot change representations by identifying two Lean types. -/
inductive SortCode
  | bit | word | counter | result | prod (s t : SortCode)

def SortCode.denote : SortCode → Type
  | .bit => Bool
  | .word => Word
  | .counter => Nat
  | .result => Option Bool
  | .prod s t => s.denote × t.denote

class Data (α : Type) where
  shape : SortCode
  represent : α = shape.denote

instance : Data Bool := ⟨.bit, rfl⟩
instance : Data Word := ⟨.word, rfl⟩
instance : Data Nat := ⟨.counter, rfl⟩
instance : Data (Option Bool) := ⟨.result, rfl⟩
instance {α β : Type} [a : Data α] [b : Data β] : Data (α × β) :=
  ⟨.prod a.shape b.shape, congr (congrArg Prod a.represent) b.represent⟩

/-- Counters are unary. Products use the sum of the widths of their fields.
Their shape is fixed in a program, so separators contribute only fixed
overhead per constructor. -/
def SortCode.width : (s : SortCode) → s.denote → Nat
  | .bit, _ => 1
  | .word, w => w.length
  | .counter, n => n
  | .result, _ => 2
  | .prod s t, p => s.width p.1 + t.width p.2

def Data.width {α : Type} [a : Data α] (x : α) : Nat :=
  a.shape.width (cast a.represent x)

open Data (width)

@[simp] theorem Data.width_bit (b : Bool) : width b = 1 := rfl
@[simp] theorem Data.width_word (w : Word) : width w = w.length := rfl
@[simp] theorem Data.width_counter (n : Nat) : width n = n := rfl
@[simp] theorem Data.width_result (b : Option Bool) : width b = 2 := rfl

@[simp] theorem Data.width_pair {α β : Type} [a : Data α] [b : Data β] (x : α) (y : β) :
    width (x, y) = width x + width y := by
  cases a with
  | mk s hs =>
    cases b with
    | mk t ht =>
      subst α
      subst β
      rfl

end Robust
