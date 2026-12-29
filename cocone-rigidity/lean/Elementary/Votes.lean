module
public import Elementary.Density
public import RequestProject.TT.Prop31

/-! # Removing a random oracle by a fixed-prefix majority vote

A countable family of continuous operators covers the success set. Choose
one with positive measure of success, then one fixed cylinder on which this
operator succeeds with probability greater than a half. The resulting
finite vote is correct at every bit, for every valid use bound.
-/

@[expose] public section

open OAI.TuringRigidity Set Topology Filter MeasureTheory
open scoped ENNReal

namespace Elementary.Coin

variable {r m : ℕ} {p : Fin r → Bool} {A X : Oracle} {Φ : Oracle → Oracle}

private theorem fill_agrees {H : Oracle} (hp : H ∈ sectionAt p) (j : ℕ) (hj : j < m) :
    fill p (fun i : Fin m => H (r+i.val)) j = H j := by
  unfold fill
  by_cases h : j < r
  · rw [dite_eq_left h]
    exact (hp ⟨j,h⟩).symm
  · rw [dite_eq_right h,dite_eq_left (by omega)]
    simp only [Nat.add_sub_of_le (le_of_not_gt h)]

private theorem append_mem {H : Oracle} (hp : H ∈ sectionAt p) :
    H ∈ sectionAt (Fin.append p (fun i : Fin m => H (r+i.val))) := by
  intro i
  induction i using Fin.addCases with
  | left j => rw [Fin.append_left]; exact hp j
  | right j => rw [Fin.append_right]; rfl

private theorem count_mass (p : Fin r → Bool) (s : Finset (Fin m → Bool)) (hs : 2 * s.card ≤ 2^m) :
    2 * fairCoin (⋃ t ∈ s, sectionAt (Fin.append p t)) ≤ fairCoin (sectionAt p) := by
  have hlo := measure_biUnion_finset_le (μ := fairCoin) s (fun t => sectionAt (Fin.append p t))
  refine (mul_le_mul_of_nonneg_left hlo (by simp : 0 ≤ (2:ℝ≥0∞))).trans ?_
  simp only [section_mass, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  have hs' : 2 * (s.card : ℝ≥0∞) ≤ 2^m := by exact_mod_cast hs
  refine (mul_le_mul_of_nonneg_right hs' (by simp : 0 ≤ (ENNReal.ofReal _))).trans ?_
  rw [pow_add, ENNReal.ofReal_mul (by positivity), mul_left_comm]
  have ht : (2:ℝ≥0∞)^m * ENNReal.ofReal ((1/2:ℝ)^m) = 1 := by
    rw [ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/2),← mul_pow]
    have h : (2:ℝ≥0∞) * ENNReal.ofReal (1/2) = 1 := by
      rw [one_div,ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
      exact ENNReal.mul_inv_cancel (a := 2) (by norm_num) (by norm_num)
    rw [h,one_pow]
  rw [ht,mul_one]

private theorem correct_votes
    (hp : fairCoin (sectionAt p) < 2 * fairCoin (sectionAt p ∩ {H | Φ (TT.ojoin X H) = A}))
    (i : ℕ) (hu : ∀ U V : Oracle, (∀ j < m, U j = V j) → Φ U i = Φ V i) :
    2^m < 2 * (Finset.univ.filter (fun t : Fin m → Bool =>
        Φ (TT.ojoin X (fill p t)) i = A i)).card := by
  by_contra! hs
  let s := Finset.univ.filter (fun t : Fin m → Bool => Φ (TT.ojoin X (fill p t)) i = A i)
  have hsub : sectionAt p ∩ {H | Φ (TT.ojoin X H) = A} ⊆ ⋃ t ∈ s, sectionAt (Fin.append p t) := by
    rintro H ⟨hh,h⟩
    let t := fun j : Fin m => H (r+j.val)
    refine mem_iUnion₂.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,append_mem hh⟩
    refine (hu _ (TT.ojoin X H) ?_).trans (congrFun h i)
    intro j hj
    unfold TT.ojoin
    split
    · rfl
    · exact fill_agrees hh _ (by omega)
  exact (not_le.mpr hp) ((mul_le_mul_of_nonneg_left (measure_mono hsub) (by simp)).trans
    (count_mass p s hs))

private theorem majority_spec
    (hp : fairCoin (sectionAt p) < 2 * fairCoin (sectionAt p ∩ {H | Φ (TT.ojoin X H) = A}))
    (i : ℕ) (hu : ∀ U V : Oracle, (∀ j < m, U j = V j) → Φ U i = Φ V i) :
    A i = true ↔ 2 * (Finset.univ.filter (fun t : Fin m → Bool =>
      Φ (TT.ojoin X (fill p t)) i = true)).card > 2^m := by
  have h := correct_votes hp i hu
  cases hx : A i with
  | true => rw [hx] at h; exact iff_of_true rfl h
  | false =>
    rw [hx] at h
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m → Bool))) (fun t => Φ (TT.ojoin X (fill p t)) i = true)
    simp only [Bool.not_eq_true,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_bool] at hsum
    exact iff_of_false (by decide) (by omega)

theorem majority_of_ae {α : Type} [Countable α] (f : α → Oracle → Oracle)
    (hf : ∀ a, Continuous (f a))
    (h : ∀ᵐ H ∂fairCoin, ∃ a, f a (TT.ojoin X H) = A) :
    ∃ a r, ∃ p : Fin r → Bool, ∀ i m,
      (∀ U V : Oracle, (∀ j < m, U j = V j) → f a U i = f a V i) →
      (A i = true ↔ 2 * (Finset.univ.filter (fun t : Fin m → Bool =>
        f a (TT.ojoin X (fill p t)) i = true)).card > 2^m) := by
  let E (a : α) := {H | f a (TT.ojoin X H) = A}
  have hpos : ∃ a, 0 < fairCoin (E a) := by
    by_contra! hn
    have hne : ∀ᵐ H ∂fairCoin, ∀ a, H ∉ E a := by
      refine ae_all_iff.mpr fun a => ae_iff.mpr ?_
      simpa only [not_not, ofPred_mem_eq] using le_antisymm (hn a) bot_le
    obtain ⟨H,⟨a,ha⟩,hh⟩ := (h.and hne).exists
    exact hh a ha
  obtain ⟨a,ha⟩ := hpos
  have hc : IsClosed (E a) := isClosed_eq
    ((hf a).comp (TT.continuous_ojoin.comp (continuous_const.prodMk continuous_id))) continuous_const
  obtain ⟨r,p,hp⟩ := dense_prefix hc ha
  exact ⟨a,r,p,fun i _ hu => majority_spec hp i hu⟩

end Elementary.Coin
