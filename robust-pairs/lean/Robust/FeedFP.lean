import Robust.DispatchFP
import Robust.SimSpec

/-!
# A polynomial bound for the transcript evaluator

Each instruction uses at most a linear number of calls at allowance r.
The fourth power of the outer allowance covers all these calls and
the intervening transitions, even at the smallest positive allowance.
-/
namespace Robust.Low.Sim
open VM

private theorem fee_mono {m n : Nat} (h : m ≤ n) : fee m ≤ fee n :=
  Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.succ_le_succ h) 4)

private theorem fee_one (n : Nat) : 1 ≤ fee n :=
  Nat.le_trans (show 1 ≤ fee 0 by decide) (fee_mono (Nat.zero_le _))

private theorem slots_bound (r : Nat) : slots r ≤ fee (charge r) := by
  have sq : 4*r+4 ≤ (r+2)^2 := by
    rw [Nat.pow_two, Nat.add_mul, Nat.mul_add]
    omega
  have scale : 2*(2*r+7) ≤ (r+2)^4 := by
    rw [show 4 = 2 + 2 by rfl, Nat.pow_add]
    exact Nat.le_trans (show 2*(2*r+7) ≤ 4*((r+2)^2) by omega)
      (Nat.mul_le_mul_right _ (by omega))
  have base : (r+2)*(r+1) ≤ charge r+1 := by
    simp only [charge,Nat.add_mul,Nat.mul_add,Nat.mul_one]
    omega
  calc
    slots r ≤ (2*r+7)*(2*fee r) :=
      Nat.mul_le_mul_left _ (by have := fee_one r; omega)
    _ = 2*(2*r+7)*fee r := by ac_rfl
    _ ≤ (r+2)^4*fee r := Nat.mul_le_mul_right _ scale
    _ = 16*((r+2)*(r+1))^4 := by rw [fee,Nat.mul_pow]; ac_rfl
    _ ≤ fee (charge r) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left base _)

private theorem start_size {m b e : Nat} {v : Value} {h : Word}
    (hb : b ≤ m) (he : e ≤ limit m) (hv : v.mass ≤ limit m) (hh : h.length ≤ m) :
    size (start b e v h) ≤ cap m := by
  unfold start
  apply frame_size
  · unfold limit; omega
  · exact he
  · exact hv
  · unfold limit; omega
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · change 2 ≤ limit m
    unfold limit; omega
  · exact Nat.zero_le _
  · change 2 ≤ limit m
    unfold limit; omega
  · exact Nat.zero_le _

private theorem evaluation (casesOk : ∀ m r tag, Handles m r tag)
    {m b e : Nat} {v : Value} {h : Word}
    (hb : b ≤ m) (he : e ≤ limit m) (hv : v.mass ≤ limit m) (hh : h.length ≤ m) :
    Work op resume (cap m) (start b e v h) ((eval b e v).feed h) (fee b) := by
  induction b using Nat.strongRecOn generalizing e v h with
  | ind b ih =>
    have fits := start_size hb he hv hh
    rw [eval_eq]
    split
    · rename_i valid
      obtain ⟨pos,code,mass⟩ := valid
      have small := share_lt pos
      have room := Nat.le_trans (Nat.le_of_lt small) hb
      have ready : Ready m (share b) := by
        intro c j x s hc hj hx hs
        exact .weaken (ih c (Nat.lt_of_le_of_lt hc small) (Nat.le_trans hc room) hj hx hs)
          (fee_mono hc)
      have run := casesOk m (share b) (unpair e).1 (unpair e).2 v h room
        (Nat.le_trans (unpair_bounds e).2 code) mass hh ready
      refine run.weaken (Nat.le_trans (slots_bound _) (fee_mono (charge_share pos))) _ fits ?_
      simp only [start, op_frame, stage, if_neg (Nat.ne_of_gt pos), if_pos code, if_pos mass]
    · rename_i invalid
      refine Work.weaken (Work.done fits ?_) (fee_one b)
      change op (start b e v h) = ret blank h
      simp only [start,op_frame,stage]
      repeat' first | split | rfl | exact False.elim (invalid ⟨by omega,by omega,by omega⟩)

private def capPoly : Budget :=
  let p : Budget := .mul (.fixed 100) (.add (.add .arg (.fixed 1)) (.fixed 1))
  .add (.add (.mul (.fixed 1000) (.mul p p)) (.mul (.fixed 1000) p)) (.fixed 1000)

private def feePoly : Budget :=
  .mul (.fixed 16) (.pow (.add (.add .arg (.fixed 1)) (.fixed 1)) 4)

private theorem startFP {D : Lang} :
    FP D (fun p : Nat × Nat × Value × Word => start p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold start frame
  repeat' fp_base

theorem fp_feed_of_handles {D : Lang} (casesOk : ∀ m r tag, Handles m r tag) :
    FP D (fun p : Nat × Nat × Value × Word =>
      (eval p.1 p.2.1 p.2.2.1).feed p.2.2.2) := by
  refine FP.recurse startFP fp_op fp_resume capPoly feePoly ?_
  rintro ⟨b,e,v,h⟩
  let m := size (b,e,v,h) + 1
  have fits : v.mass ≤ 16*v.mass*v.mass := by
    by_cases z : v.mass = 0
    · rw [z]; exact Nat.zero_le _
    · exact Nat.le_mul_of_pos_left _ (by omega)
  have bounds : b ≤ m ∧ e ≤ limit m ∧ v.mass ≤ limit m ∧ h.length ≤ m := by
    simp only [m,limit,size_pair,size_nat,size_word,size_value]
    omega
  obtain ⟨hb,he,hv,hh⟩ := bounds
  exact Work.weaken (evaluation casesOk hb he hv hh) (fee_mono hb)

end Robust.Low.Sim
