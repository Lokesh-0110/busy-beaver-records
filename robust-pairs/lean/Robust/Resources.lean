import Robust.EngineBound

/-!
# Bounding the size of the interpreter's output

Every value returned by a child call has bounded mass, regardless of
input shape or program validity. A pair adds two such masses and one tag.
An iteration returns a subvalue of the step result or the output of its
final call, so its result obeys the same bound as its children.
-/

namespace Robust.VM

namespace Tree

variable {α β : Type} {P : α → Prop} {Q : β → Prop} {t : Tree α}

/-- Every leaf satisfies P. In particular, the two branches of a query
are both checked even if that query has already been asked earlier. -/
def All (t : Tree α) (P : α → Prop) : Prop :=
  match t with
  | .ret v => P v
  | .ask _ k => ∀ b, All (k b) P

theorem all_run (h : t.All P) (D : Lang) : P (t.run D) := by
  induction t with
  | ret => exact h
  | ask q k ih => exact ih (D q) (h _)

theorem all_imp {R : α → Prop} (h : t.All P) (f : ∀ x, P x → R x) : t.All R := by
  induction t with
  | ret v => exact f v h
  | ask q k ih => exact fun b => ih _ (h b)

theorem all_bind {f : α → Tree β} (h : t.All P) (hf : ∀ x, P x → (f x).All Q) :
    (t.bind f).All Q := by
  induction t with
  | ret v => exact hf v h
  | ask q k ih => exact fun b => ih _ (h b)

theorem all_bind_any {f : α → Tree β} (hf : ∀ x, (f x).All Q) :
    (t.bind f).All Q := by
  induction t with
  | ret v => exact hf v
  | ask q k ih => exact fun b => ih b

end Tree

theorem iterate_mass {step out : Value → Tree Value} {m : Nat}
    (hs : ∀ v, (step v).All (fun x => x.mass ≤ m))
    (ho : ∀ v, (out v).All (fun x => x.mass ≤ m))
    (a : Value) (i : Nat) (s : Value) (n : Nat) :
    (iterate step out a i s n).All (fun x => x.mass ≤ m) := by
  induction n generalizing i s with
  | zero => exact ho _
  | succ n ih =>
    rw [iterate]
    apply Tree.all_bind (hs _)
    intro p hp
    split
    · rw [Tree.All]
      exact Nat.le_trans (Value.mass_fst_le _)
        (Nat.le_trans (Value.mass_snd_le _) hp)
    · exact ih _ _

theorem child_bounded (r i : Nat) (w : Word) : (child r i w).bounded r := by
  unfold child
  split
  · rename_i fit
    have le := (ticks_le i w r).mp fit
    exact Tree.bounded_mono (tree_bounded i w) (by omega)
  · exact Tree.bounded_ret _ _

theorem instr_mass {r : Nat} {low : Engine} {inner : Inner}
    (hl : ∀ e v, (low e v).All (fun x => x.mass ≤ 4*r+2))
    (hi : ∀ i w, (inner i w).bounded r)
    (tag arg : Nat) (ha : arg ≤ r) {v : Value} (hv : v.mass ≤ r) :
    (instr r low inner tag arg v).All (fun x => x.mass ≤ 4*charge r+2) := by
  have room : 2*(4*r+2)+1 ≤ 4*charge r+2 := by
    rw [charge, Nat.add_mul]
    omega
  have sub (i : Nat) (z : Value) : (low i z).All (fun x => x.mass ≤ 4*charge r+2) :=
    Tree.all_imp (hl i z) (by intro x hx; omega)
  have opt (t : Tree (Option Bool)) :
      (t.convert Value.opt).All (fun x => x.mass ≤ 4*charge r+2) := by
    unfold Tree.convert
    apply Tree.all_bind_any
    intro b
    rw [Tree.All, Value.mass]
    omega
  simp only [instr]
  split
  · rw [Tree.All]
    have h := mass_atom (unpair arg).1 (unpair arg).2 r v
    have := (unpair_bounds arg).2
    omega
  · rw [Tree.All]
    omega
  · apply Tree.all_bind (hl _ _)
    intro x hx
    unfold Tree.convert
    apply Tree.all_bind (hl _ _)
    intro y hy
    rw [Tree.All, Value.mass]
    omega
  · exact Tree.all_bind_any (sub _)
  · apply Tree.all_bind_any
    intro u
    split <;> exact sub _ _
  · apply Tree.all_bind_any
    intro u
    split <;> exact sub _ _
  · apply Tree.all_bind_any
    intro u
    split <;> exact sub _ _
  · rw [Tree.All]
    intro b
    rw [Tree.All, Value.mass]
    omega
  · split
    · exact opt _
    · rw [Tree.All, blank, Value.mass]
      omega
  · rw [Tree.All]
    have mass (p : Bool × Word) : (val p).mass = 2 + (p.2.length + 1) + 1 := by
      cases p
      rw [val_pair, val_bit, val_word, Value.mass, Value.mass, Value.mass]
    rw [mass]
    have := Tree.action_length (hi arg v.fst.asWord) v.snd.asWord
    omega
  · exact opt _
  · apply Tree.all_bind_any
    intro fuel
    split
    · apply Tree.all_bind_any
      intro state
      exact iterate_mass (sub _) (sub _) _ _ _ _
    · rw [Tree.All, blank, Value.mass]
      omega

/-- Uniform in the program number, input and reply history, including
histories inconsistent with any single fixed oracle. The additive two
pays for the default bit, including at budget zero. -/
theorem eval_leaf_mass (b e : Nat) (v : Value) :
    (eval b e v).All (fun x => x.mass ≤ 4*b+2) := by
  induction b using Nat.strongRecOn generalizing e v with
  | ind b ih =>
    rw [eval_eq]
    split
    · rename_i h
      have le := Nat.le_trans (unpair_bounds e).2 h.2.1
      have out := instr_mass (ih _ (share_lt h.1)) (child_bounded _) (unpair e).1 _ le h.2.2
      have := charge_share h.1
      exact Tree.all_imp out (by intro x hx; omega)
    · rw [Tree.All, blank, Value.mass]
      omega

theorem eval_mass (b e : Nat) (v : Value) (D : Lang) :
    ((eval b e v).run D).mass ≤ 4*b+2 :=
  Tree.all_run (eval_leaf_mass b e v) D

end Robust.VM

