import Robust.Fields
import Robust.BlockCodeSize

/-!
# A stack of pending computations

The next frame is delimited once, independently of how many other
frames the stack contains. This ensures linear growth in stack depth.
-/
namespace Robust.Low

inductive Frames (α : Type) where
  | nil
  | cons (x : α) (xs : Frames α)

namespace Frames
variable {α : Type} [Wire α] {D : Lang}

def serial : Frames α → Word
  | .nil => []
  | .cons v s => marked (pack v) (serial s)

instance : Wire (Frames α) := ⟨serial⟩

def peek (d : α) : Frames α → α
  | .nil => d
  | .cons x _ => x

def rest : Frames α → Frames α
  | .nil => .nil
  | .cons _ s => s

def isEmpty : Frames α → Bool
  | .nil => true
  | .cons _ _ => false

@[simp] theorem size_nil : size (nil : Frames α) = 0 := rfl
@[simp] theorem size_cons (x : α) (s : Frames α) :
    size (.cons x s : Frames α) = 2*size x + 1 + size s := marked_length _ _

theorem fpEmpty : FP D (@isEmpty α) := by
  refine (FP.empty.comp FP.wire).congr ?_
  intro z; cases z with
  | nil => rfl
  | cons x s =>
    change (marked (pack x) (serial s)).isEmpty = false
    cases pack x <;> rfl

theorem fpCons : FP D (fun z : α × Frames α => cons z.1 z.2) :=
  .recode (fun z => z) .ident (fun _ => rfl) (fun _ => rfl)

theorem fpRest : FP D (@rest α) := by
  refine FP.recode (fun z => pack z) (FP.snd.comp FP.splitMark) (fun _ => rfl) ?_
  intro z; cases z with
  | nil => rfl
  | cons x s =>
    change (splitMark (marked (pack x) (serial s))).2 = serial s
    rw [splitMark_marked]

theorem fpPeek (d : α) : FP D (peek d) := by
  refine FP.recode (fun z : Frames α => z)
    (FP.cond fpEmpty (.const (pack d)) (.comp .snd (.pair (.const false)
      (FP.fst.comp (FP.splitMark.comp FP.wire))))) (fun _ => rfl) ?_
  intro z; cases z with
  | nil => rfl
  | cons x s =>
    change (splitMark (marked (pack x) (serial s))).1 = pack x
    rw [splitMark_marked]

end Frames

def rounds {σ : Type} (f : σ → σ) (s : σ) : Nat → σ
  | 0 => s
  | n+1 => f (rounds f s n)

theorem rounds_start {σ : Type} (f : σ → σ) (s : σ) (n : Nat) :
    rounds f s (n+1) = rounds f (f s) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rounds, ih]; rfl

theorem rounds_add {σ : Type} (f : σ → σ) (s : σ) (n m : Nat) :
    rounds f s (n+m) = rounds f (rounds f s n) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.add_succ, rounds, ih]; rfl

end Robust.Low
