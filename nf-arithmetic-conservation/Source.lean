import NFUTerm
import Moving
import Calibration

/-!
# A supply of towers with the source model's arithmetic

For every external natural number n the finite-height construction gives
a tower of height n+1 in a host with all the numbers of M.  The extra coordinate
in the index set supplies motion, independently of the height.
-/

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

open Filter

namespace NFTransfer

variable {V : Type} [Nonempty V] (M : NFUCut.Model V) [Fact M.Infinity]

/-- Use the arithmetic transfer from the same witness that gives the tower.
The unbounded heights here only require the strongly Cantorian standard numerals. -/
private theorem exact_height (n : ℕ) :
    ∃ (H : Host) (T : Host.Tower H) (num : M.Num → H.W),
      H.Arith M.expN num ∧ T.d = num ((n : M.Num) + 1) := by
  have h3 : M.InS (3 : M.Num).1 := by
    rw [show (3 : M.Num) = ((3 : ℕ) : M.Num) from by norm_num]
    exact M.inS_cast 3
  have hc : M.InS (3 * ((n : M.Num) + 1 + 1 + 1) + 1 + 1 : M.Num).1 :=
    M.inS_succ' (M.inS_succ' (M.inS_mul h3
      (M.inS_succ' (M.inS_succ' (M.inS_succ' (M.inS_cast n))))))
  obtain ⟨R, P, th, io, Nt, nle, p, F, d, tp, qo, Nu, Pr, κ, ol, Nm, l, Sg, q1,
    W, q0, Kn, Lam, σ', δ, L⟩ := M.l32x_calm (m := (n : M.Num) + 1 + 1) hc
  obtain ⟨T, hT, -⟩ := M.exists_tower_of L (n : M.Num) rfl
  exact ⟨M.host L, T, M.num L, M.arith L, hT⟩

/-- The external coordinate m is represented by level m+1. Level zero in
the tower is reserved for the underlying pool of atoms. -/
private theorem levels_grow {H : Host} (T : H.Tower) {num : M.Num → H.W}
    (ar : H.Arith M.expN num) {d m n : ℕ}
    (hd : T.d = num ((d : M.Num) + 1)) (hmn : m < n) (hnd : n ≤ d) :
    T.flat.Lt (num ((m : M.Num) + 1)) (num ((n : M.Num) + 1)) := by
  have hpos (i : ℕ) : num ((i : M.Num) + 1) ≠ H.emp := by
    rw [ar.iso.succ]
    exact H.suc_ne_emp _
  refine ⟨T.flat_lv.mpr ⟨?_, hpos n⟩, ar.num_mem.mpr ?_, hpos m⟩
  · rw [hd, H.mem_suc]
    exact ar.num_le.mpr (ar.nf.add_le_add_r (M.cast_le_cast hnd) 1)
  · apply ar.nf.add_le_add_r
    simpa only [Nat.cast_succ] using M.cast_le_cast (Nat.succ_le_of_lt hmn)

/-- Every NFU model with Infinity supplies the calibrated towers and a
choice of moving indices on the same ultrafilter. -/
theorem source_with_height :
    ∃ B : Bundle, Nonempty (Calib M B) ∧ Motion M B.u ∧
      ∃ height : B.J → ℕ, ∀ n, ∀ᶠ j in B.u.toFilter, n < height j := by
  choose H T num spec using exact_height M
  let B : Bundle := {
    J := ℕ × M.Num
    u := cofinal M
    H := fun j => H j.1
    T := fun j => T j.1
    l := fun j m => num j.1 ((m : M.Num) + 1)
    grow := fun _ n hmn => (cofinal_height M n).mono fun j hj =>
      levels_grow M (T j.1) (spec j.1).1 (spec j.1).2 hmn (Nat.le_of_lt hj) }
  exact ⟨B, ⟨⟨fun j => num j.1, fun j => (spec j.1).1⟩⟩, motion M, Prod.fst, cofinal_height M⟩

theorem source : ∃ B : Bundle, Nonempty (Calib M B) ∧ Motion M B.u := by
  obtain ⟨B,C,h,_⟩ := source_with_height M
  exact ⟨B,C,h⟩

end NFTransfer
