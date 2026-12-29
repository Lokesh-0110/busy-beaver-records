import Robust.Dispatch

namespace Robust.VM.Tree
variable {α β : Type} [Inhabited α] [Inhabited β]

theorem feed_bind (t : Tree α) (f : α → Tree β) (h : Word) :
    (t.bind f).feed h = if (t.feed h).1 then (f (t.feed h).2.1).feed (t.feed h).2.2
      else (false,default,(t.feed h).2.2) := by
  induction t generalizing h with
  | ret => rfl
  | ask q k ih =>
    cases h with
    | nil => rfl
    | cons b h => exact ih b _

theorem feed_convert (t : Tree α) (f : α → β) (h : Word) :
    (t.convert f).feed h = if (t.feed h).1 then (true, f (t.feed h).2.1,(t.feed h).2.2)
      else (false,default,(t.feed h).2.2) := by
  exact feed_bind t _ h

theorem feed_spec {t : Tree α} {n a : Nat} {P : α → Prop} (bd : t.within n a) (all : t.All P)
    (h : Word) :
    let z := t.feed h
    (z.1 = true → z.2.2.length ≤ h.length ∧ P z.2.1) ∧
    (z.1 = false → z.2.2.length ≤ a ∧ z.2.1 = default) := by
  induction t generalizing n h with
  | ret x => exact ⟨fun _ => ⟨Nat.le_refl _, all⟩, fun e => Bool.noConfusion e⟩
  | ask q k ih =>
    cases h with
    | nil => exact ⟨fun e => Bool.noConfusion e, fun _ => ⟨bd.1,rfl⟩⟩
    | cons b h =>
      have r := ih b (bd.2.2 b) (all b) h
      exact ⟨fun hh => ⟨Nat.le_succ_of_le (r.1 hh).1, (r.1 hh).2⟩, r.2⟩

end Robust.VM.Tree

namespace Robust.Low.Sim
open VM

theorem feed_bounds (r e : Nat) (v : Value) (h : Word) :
    let z := (eval r e v).feed h
    z.2.1.mass ≤ 4*r+2 ∧ (z.1 = true → z.2.2.length ≤ h.length) ∧
      (z.1 = false → z.2.2.length ≤ r ∧ z.2.1 = blank) := by
  have hspec := Tree.feed_spec (eval_bounded r e v) (eval_leaf_mass r e v) h
  refine ⟨?_,fun hz => (hspec.1 hz).1,hspec.2⟩
  cases hz : ((eval r e v).feed h).1 with
  | false =>
    rw [(hspec.2 hz).2]
    change 2 ≤ _
    omega
  | true => exact (hspec.1 hz).2

end Robust.Low.Sim
