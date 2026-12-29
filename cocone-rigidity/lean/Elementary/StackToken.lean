module
public import Elementary.StackFlow

/-! Unary work values on binary stacks. -/
@[expose] public section
namespace Elementary.Stack

def tok (n : ℕ) (l : Tape) := List.replicate n true ++ false :: l

@[simp] theorem tok_zero (l : Tape) : tok 0 l = false :: l := rfl
theorem tok_succ (n : ℕ) (l : Tape) : tok (n+1) l = true :: tok n l := by
  simp [tok,List.replicate_succ]

end Elementary.Stack
