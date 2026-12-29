import Robust.Resources

namespace Robust.VM

instance : Inhabited Value := ⟨blank⟩

/-- Consume answers in chronological order. Return a result with its unused
suffix, or the first unanswered question. -/
def Tree.feed {α : Type} [Inhabited α] (t : Tree α) (h : Word) : Bool × α × Word :=
  match t with
  | .ret v => (true,v,h)
  | .ask q k =>
    match h with
    | [] => (false,default,q)
    | b :: t => (k b).feed t

end Robust.VM
