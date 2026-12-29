import Robust.SimSpec

/-!
# Simulating the iteration instruction

A single call obtains the fuel and a second obtains the initial state.
Each continuation either finishes the whole loop or consumes exactly one
unit of its remaining fuel. The transcript passed to the next procedure
is the unused suffix returned by the previous call.
-/
namespace Robust.Low.Sim
open VM

variable {m r a : Nat} {v : Value}

/-- Every phase of the loop propagates a missing answer unchanged. -/
private theorem loop_call {e j i n : Nat} {x u : Value} {h : Word}
    (ih : Ready m r) (hr : r ≤ m) (ha : a ≤ r) (hv : v.mass ≤ r)
    (he : e ≤ r) (hx : x.mass ≤ limit m) (hh : h.length ≤ m)
    (hj : j ≤ 10) (hi : i ≤ r) (hu : u.mass ≤ limit m) (hn : 1 ≤ n)
    (f : Value → Tree Value)
    (bad : ∀ w, stage j r a v [] i u [] (false,blank,w) = finish (false,blank,w))
    (good : ∀ s w, s.mass ≤ 4*r+2 → w.length ≤ m →
      Performs m (stage j r a v [] i u [] (true,s,w)) ((f s).feed w) n) :
    Performs m (more r e x h (frame r a v [] j i u []))
      (((eval r e x).bind f).feed h) (1+fee r+n) := by
  have bounds := feed_bounds r e x h
  dsimp only at bounds
  rw [Tree.feed_bind]
  apply Performs.next (ih r e x h (Nat.le_refl _) (by unfold limit; omega) hx hh)
  · rw [resume_frame]
    have l : ((eval r e x).feed h).2.2.length ≤ m := by
      cases q : ((eval r e x).feed h).1 with
      | false => exact Nat.le_trans (bounds.2.2 q).1 hr
      | true => exact Nat.le_trans (bounds.2.1 q) hh
    apply frame_size <;> simp only [limit,List.length_nil] at * <;> omega
  · rw [resume_frame, op_frame]
    generalize hz : (eval r e x).feed h = z at bounds ⊢
    obtain ⟨flag,s,w⟩ := z
    cases flag with
    | true => exact good _ _ bounds.1 (Nat.le_trans (bounds.2.1 rfl) hh)
    | false =>
      have e : s = blank := (bounds.2.2 rfl).2
      subst s
      rw [bad]
      exact (Performs.done _ _).weaken hn

private def iterTree (r a : Nat) (v : Value) (i k : Nat) (s : Value) :=
  iterate (eval r (unpair a).1) (eval r (unpair (unpair a).2).1) v i s k

private theorem loopAct_run (ih : Ready m r) (hr : r ≤ m) (ha : a ≤ r) (hv : v.mass ≤ r)
    (i k : Nat) (s : Value) (h : Word) (hk : i+k ≤ r)
    (hs : s.mass ≤ 4*r+2) (hh : h.length ≤ m) :
    Performs m (loopAct r a v h i k s)
      ((iterTree r a v i k s).feed h) ((k+1)*(fee r+1)+1) := by
  induction k generalizing i s h with
  | zero =>
    have le := (unpair_bounds a).2
    have le' := (unpair_bounds (unpair a).2).1
    simp only [loopAct, if_true, iterTree, iterate, Nat.zero_add, Nat.one_mul]
    apply Performs.weaken (Performs.pass_run ih (Nat.le_refl _) (by unfold limit; omega)
      (by rw [Value.mass]; unfold limit; omega) hh hr)
    omega
  | succ k rec =>
    simp only [loopAct, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, iterTree, iterate]
    have le := (unpair_bounds a).1
    have room : 1+fee r+((k+1)*(fee r+1)+1) ≤ (k+1+1)*(fee r+1)+1 := by
      rw [Nat.succ_mul (k+1)]
      omega
    apply Performs.weaken _ room
    apply loop_call ih hr ha hv (by omega)
      (by simp only [Value.mass, limit]; omega) hh
      (by decide) (by omega) (by rw [Value.mass]; unfold limit; omega)
      (by omega) _ (fun _ => rfl)
    intro p w hp hw
    simp only [stage, loopNext, if_true, Value.asNum_num]
    split
    · exact (Performs.done _ _).weaken (by omega)
    · exact rec (i+1) p.snd.snd w (by omega)
        (Nat.le_trans p.snd.mass_snd_le (Nat.le_trans p.mass_snd_le hp)) hw

private theorem loopFuel_run (ih : Ready m r) (hr : r ≤ m) (ha : a ≤ r) (hv : v.mass ≤ r)
    (s : Value) (h : Word) (hh : h.length ≤ m) :
    Performs m (loopFuel r a v (true,s,h))
      ((if s.asNum ≤ r then
          (eval r (unpair (unpair (unpair a).2).2).1 v).bind
            (fun x => iterTree r a v 0 s.asNum x)
        else Tree.ret blank).feed h) ((r+2)*(fee r+1)+1) := by
  simp only [loopFuel, if_true]
  split
  · rename_i fuel
    have space : 1+fee r+((s.asNum+1)*(fee r+1)+1) ≤ (r+2)*(fee r+1)+1 := by
      have := Nat.mul_le_mul_right (fee r+1)
        (show s.asNum+1 ≤ r+1 from Nat.succ_le_succ fuel)
      rw [Nat.succ_mul (r+1)]
      omega
    have l₁ := (unpair_bounds a).2
    have l₂ := (unpair_bounds (unpair a).2).2
    have l₃ := (unpair_bounds (unpair (unpair a).2).2).1
    apply Performs.weaken _ space
    apply loop_call ih hr ha hv (by omega) (by unfold limit; omega)
      hh (by decide) fuel (by simp only [blank,Value.mass,limit]; omega) (by omega) _ (fun _ => rfl)
    intro p w hp hw
    exact loopAct_run ih hr ha hv 0 _ p w (by omega) hp hw
  · exact (Performs.done _ _).weaken (by omega)

/-- The iteration instruction is shared by all tags from 11 upwards. -/
theorem handles_loop (m r tag : Nat) (high : 11 ≤ tag) : Handles m r tag := by
  intro a v h hr ha hv hh ih
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le high
  rw [show tag = d+11 by omega]
  simp only [initial, instr]
  have space : 1+fee r+((r+2)*(fee r+1)+1) ≤ slots r := by
    unfold slots
    have est := Nat.mul_le_mul_right (fee r+1) (show r+4 ≤ 2*r+7 by omega)
    rw [Nat.succ_mul (r+3), Nat.succ_mul (r+2)] at est
    omega
  have l₁ := (unpair_bounds a).2
  have l₂ := (unpair_bounds (unpair a).2).2
  have l₃ := (unpair_bounds (unpair (unpair a).2).2).2
  apply Performs.weaken _ space
  apply loop_call ih hr ha hv (by omega) (by unfold limit; omega)
    hh (by decide) (Nat.zero_le _) (by simp only [blank,Value.mass,limit]; omega)
    (by omega) _ (fun _ => rfl)
  intro p w _ hw
  exact loopFuel_run ih hr ha hv p w hw

end Robust.Low.Sim
