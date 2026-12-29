import Robust.Machine

/-!
# Oracle bounds for the clocked interpreter

Each child is allowed r queries of length at most r. Two sequential
calls add their bounds. Running one child as the oracle of another
multiplies their bounds. The iteration instruction can use at most r
step calls, in addition to its initialisation and final output.
-/

namespace Robust.VM

theorem trial_bounded {r : Nat} {inner : Inner}
    (hi : ∀ i w, (inner i w).bounded r) (i : Nat) (w : Word) (t : Nat) :
    (trial inner i w t).bounded r := by
  unfold trial
  split
  · exact Tree.bounded_convert (hi i w) some
  · exact Tree.bounded_ret _ _

theorem instr_bounded {r : Nat} {low : Engine} {inner : Inner}
    (hl : ∀ e v, (low e v).bounded r) (hi : ∀ i w, (inner i w).bounded r)
    (tag arg : Nat) {v : Value} (hv : v.mass ≤ r) :
    (instr r low inner tag arg v).bounded (charge r) := by
  have sum : r+r ≤ charge r := by rw [charge, Nat.add_mul]; omega
  have prod : r*r ≤ charge r := by rw [charge, Nat.add_mul]; omega
  have oracle (e : Nat) (q : Word) : (askBy low e q).bounded r :=
    Tree.bounded_convert (hl _ _) _
  simp only [instr]
  split
  · exact Tree.bounded_ret _ _
  · exact Tree.bounded_ret _ _
  · apply Tree.bounded_mono _ sum
    exact Tree.bounded_bind (hl _ _) (fun u => Tree.bounded_convert (hl _ _) _)
  · apply Tree.bounded_mono _ sum
    exact Tree.bounded_bind (hl _ _) (hl _)
  · apply Tree.bounded_mono _ sum
    apply Tree.bounded_bind (hl _ _)
    intro u
    split <;> exact hl _ _
  · apply Tree.bounded_mono _ sum
    apply Tree.bounded_bind (hl _ _)
    intro u
    split <;> exact hl _ _
  · apply Tree.bounded_mono _ sum
    apply Tree.bounded_bind (hl _ _)
    intro u
    split <;> exact hl _ _
  · have len := Nat.le_trans v.word_le_mass hv
    apply Tree.bounded_mono (n := r+1) _ (by unfold charge; omega)
    exact Tree.bounded_ask (Nat.le_succ_of_le len) (fun _ => Tree.bounded_ret _ _)
  · split
    · rename_i h
      apply Tree.bounded_mono _ prod
      apply Tree.bounded_convert
      exact Tree.bounded_subst (Tree.bounded_mono (bounded_stackTree _ _ _) h)
        (fun q _ => oracle _ q)
    · exact Tree.bounded_ret _ _
  · exact Tree.bounded_ret _ _
  · apply Tree.bounded_mono _ prod
    apply Tree.bounded_convert
    exact Tree.bounded_subst (trial_bounded hi _ _ _) (fun q _ => oracle _ q)
  · have room : r+(r+(r+1)*r) ≤ charge r := by
      rw [charge, Nat.succ_mul, Nat.add_mul]
      omega
    apply Tree.bounded_mono _ room
    apply Tree.bounded_bind (hl _ _)
    intro fuel
    split
    · rename_i fit
      apply Tree.bounded_bind (hl _ _)
      intro state
      exact Tree.bounded_mono (iterate_bounded (hl _) (hl _) _ _ _ _)
        (Nat.mul_le_mul_right r (Nat.succ_le_succ fit))
    · exact Tree.bounded_ret _ _

/-- Every input and every program index have a uniform bound. Child
simulations recurse on a smaller budget, even for a self-reference. -/
theorem eval_bounded (b e : Nat) (v : Value) : (eval b e v).bounded b := by
  induction b using Nat.strongRecOn generalizing e v with
  | ind b ih =>
    rw [eval_eq]
    split
    · rename_i h
      have small := share_lt h.1
      apply Tree.bounded_mono _ (charge_share h.1)
      apply instr_bounded (ih (share b) small) _ _ _ h.2.2
      intro i w
      unfold child
      split
      · rename_i fits
        have le := (ticks_le i w (share b)).mp fits
        unfold tree
        exact Tree.bounded_mono (Tree.bounded_convert (ih _ (by omega) _ _) _) (by omega)
      · exact Tree.bounded_ret _ _
    · exact Tree.bounded_ret _ _

theorem tree_bounded (i : Nat) (w : Word) :
    (tree i w).bounded (price i w - 1) :=
  Tree.bounded_convert (eval_bounded _ _ _) _

end Robust.VM

