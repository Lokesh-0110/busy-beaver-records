import Robust.SimSpec

/-!
# Simulating the basic instructions and transcript replay

The first child of a binding instruction either returns a value and
a residual transcript or exposes an unanswered query. Only in the first
case does the machine have to schedule a second call.
-/

namespace Robust.Low.Sim
open VM

variable {m r : Nat}

private theorem available (r : Nat) : 1 + fee r + (1 + fee r + 1) ≤ slots r := by
  have room := Nat.mul_le_mul_right (fee r + 1) (show 7 ≤ 2*r+7 by omega)
  unfold slots
  omega

/-- The first call in a pair, composition or case analysis. -/
private theorem binding {a e j i : Nat} {v : Value} {h : Word}
    (ih : Ready m r) (hr : r ≤ m) (ha : a ≤ r) (he : e ≤ r)
    (hv : v.mass ≤ r) (hh : h.length ≤ m) (hj : j ≤ 4) (hi : i ≤ 6)
    (f : Value → Tree Value)
    (bad : ∀ w, stage j r a v [] i blank [] (false,blank,w) = finish (false,blank,w))
    (good : ∀ u w, u.mass ≤ 4*r+2 → w.length ≤ m →
      Performs m (stage j r a v [] i blank [] (true,u,w)) ((f u).feed w) (1 + fee r + 1)) :
    Performs m (more r e v h (frame r a v [] j i blank []))
      (((eval r e v).bind f).feed h) (slots r) := by
  have bounds := feed_bounds r e v h
  dsimp only at bounds
  rw [Tree.feed_bind]
  apply Performs.weaken _ (available r)
  apply Performs.next (ih r e v h (Nat.le_refl _) (by unfold limit; omega)
    (by unfold limit; omega) hh)
  · rw [resume_frame]
    have both := feed_both (e := e) (v := v) hr hh
    apply frame_size <;> simp only [limit, blank, Value.mass, List.length_nil] <;> omega
  · rw [resume_frame, op_frame]
    generalize hz : (eval r e v).feed h = z at bounds ⊢
    obtain ⟨flag,u,w⟩ := z
    cases flag with
    | true => exact good _ _ bounds.1 (Nat.le_trans (bounds.2.1 rfl) hh)
    | false =>
      have eq : u = blank := (bounds.2.2 rfl).2
      subst u
      rw [bad]
      exact (Performs.done _ _).weaken (by omega)

private theorem pair_second {a : Nat} {v u : Value} {w : Word}
    (ih : Ready m r) (hr : r ≤ m) (ha : a ≤ r) (hv : v.mass ≤ r)
    (hu : u.mass ≤ 4*r+2) (hw : w.length ≤ m) :
    Performs m (stage 1 r a v [] 0 blank [] (true,u,w))
      (((eval r a v).convert (.pair u)).feed w) (1 + fee r + 1) := by
  have bounds := feed_bounds r a v w
  dsimp only at bounds
  simp only [stage,if_true,Tree.feed_convert]
  apply Performs.next (ih r a v w (Nat.le_refl _) (by unfold limit; omega)
    (by unfold limit; omega) hw)
  · rw [resume_frame]
    have both := feed_both (e := a) (v := v) hr hw
    apply frame_size <;> simp only [limit, blank, Value.mass, List.length_nil] <;> omega
  · rw [resume_frame, op_frame]
    generalize hz : (eval r a v).feed w = z at bounds ⊢
    obtain ⟨flag,s,t⟩ := z
    cases flag with
    | true => exact Performs.done _ _
    | false =>
      have eq : s = blank := (bounds.2.2 rfl).2
      subst s
      exact Performs.done _ _

/-- Recover the observable action of a Boolean tree from the reply of
the underlying value tree. A successful reply discards the unused suffix. -/
private theorem action_of_feed (t : Tree Value) (h : Word) :
    (t.convert Value.asBit).front h =
      ((t.feed h).1, if (t.feed h).1 then [(t.feed h).2.1.asBit] else (t.feed h).2.2) := by
  induction t generalizing h with
  | ret => rfl
  | ask q k ih =>
    cases h with
    | nil => rfl
    | cons b h => exact ih b h

private theorem handles_replay (m r : Nat) : Handles m r 9 := by
  intro a v h hr ha hv hh ih
  have room := available r
  have words := v.words_le_mass
  have code := (unpair_bounds a).1
  simp only [initial,instr,child]
  by_cases fits : ticks a v.fst.asWord r ≤ r
  · have hp := (ticks_le _ _ _).mp fits
    have eq : ticks a v.fst.asWord r = price a v.fst.asWord := by
      rw [ticks_eq,Nat.min_eq_right (by omega)]
    simp only [if_pos hp, eq, tree,Tree.action,action_of_feed,val_pair,val_bit,val_word]
    have rev : v.snd.asWord.reverse.length ≤ m := by rw [List.length_reverse]; omega
    have cost : price a v.fst.asWord - 1 ≤ r := by omega
    apply Performs.weaken _ (show 1+fee r+1 ≤ slots r by omega)
    apply Performs.next (ih _ (unpair a).1 (.word v.fst.asWord) _ cost
      (by unfold limit; omega) (by simp only [Value.mass,limit]; omega) rev)
    · have both := feed_both (e := (unpair a).1) (v := .word v.fst.asWord)
        (Nat.le_trans cost hr) rev
      rw [resume_frame]
      apply frame_size <;> simp only [limit, blank, Value.mass, List.length_nil] <;> omega
    · exact Performs.done _ _
  · simp only [if_neg fits]
    exact (Performs.done _ _).weaken (by omega)

/-- All instructions taking at most two recursive interpreter calls. -/
theorem handles_basic (m r tag : Nat) (small : tag < 10) (ne : tag ≠ 8) :
    Handles m r tag := by
  have cases : tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 4 ∨
      tag = 5 ∨ tag = 6 ∨ tag = 7 ∨ tag = 9 := by omega
  intro a v h hr ha hv hh ih
  have room := available r
  have hf := Nat.le_trans (unpair_bounds a).1 ha
  have hg := Nat.le_trans (unpair_bounds a).2 ha
  have hc := Nat.le_trans (unpair_bounds (unpair a).2).1 hg
  have hd := Nat.le_trans (unpair_bounds (unpair a).2).2 hg
  have input : v.mass ≤ limit m := by unfold limit; omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Performs.done _ _).weaken (by omega)
  · exact (Performs.done _ _).weaken (by omega)
  · simp only [initial,instr]
    apply binding ih hr hg hf hv hh (by decide) (by decide) _ (fun _ => rfl)
    intro u w hu hw
    exact pair_second ih hr hg hv hu hw
  · simp only [initial,instr]
    apply binding ih hr hf hg hv hh (by decide) (by decide) _ (fun _ => rfl)
    intro u w hu hw
    exact Performs.pass_run (v := u) ih (Nat.le_refl _) (by unfold limit; omega)
      (by unfold limit; omega) hw hr
  · simp only [initial,instr]
    apply binding ih hr hg hf hv hh (by decide) (by decide) _ (fun _ => rfl)
    intro u w _ hw
    cases bit : u.asBit <;> simp [stage,bindNext,bit] <;>
      exact Performs.pass_run ih (Nat.le_refl _) (by unfold limit; omega) input hw hr
  · simp only [initial,instr]
    apply binding ih hr hg hf hv hh (by decide) (by decide) _ (fun _ => rfl)
    intro u w hu hw
    have len := u.word_le_mass
    cases eq : u.asWord with
    | nil =>
      simp [stage,bindNext,eq]
      exact Performs.pass_run ih (Nat.le_refl _) (by unfold limit; omega) input hw hr
    | cons b bs =>
      rw [eq,List.length_cons] at len
      simp [stage,bindNext,eq]
      exact Performs.pass_run ih (Nat.le_refl _) (by unfold limit; omega)
        (by simp only [Value.mass,limit]; omega) hw hr
  · simp only [initial,instr]
    apply binding ih hr hg hf hv hh (by decide) (by decide) _ (fun _ => rfl)
    intro u w _ hw
    cases eq : u.asOpt with
    | none =>
      simp [stage,bindNext,eq]
      exact Performs.pass_run ih (Nat.le_refl _) (by unfold limit; omega) input hw hr
    | some b =>
      simp [stage,bindNext,eq]
      exact Performs.pass_run ih (Nat.le_refl _) (by unfold limit; omega)
        (by simp only [Value.mass,limit]; omega) hw hr
  · cases h <;> exact (Performs.done _ _).weaken (by omega)
  · exact handles_replay m r a v h hr ha hv hh ih

end Robust.Low.Sim
