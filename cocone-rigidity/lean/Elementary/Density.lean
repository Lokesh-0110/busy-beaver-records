module
public import Elementary.Fill

/-! # Cylinder density for a closed success set

There is no need for a general density theorem. For each length take the
finite union of all cylinders meeting the success set. These unions
decrease to the set and their measures converge from above.
-/

@[expose] public section

open OAI.TuringRigidity Set Topology Filter MeasureTheory
open scoped ENNReal

namespace Elementary.Coin

def sectionAt {n : ℕ} (p : Fin n → Bool) : Set Oracle :=
  {H | ∀ j : Fin n, H j.val = p j}

theorem mem_section {n : ℕ} (H : Oracle) :
    H ∈ sectionAt (fun j : Fin n => H j.val) := fun _ => rfl

theorem section_measurable {n : ℕ} (p : Fin n → Bool) : MeasurableSet (sectionAt p) := by
  unfold sectionAt
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j =>
    (show Measurable (fun H : Oracle => H j.val) from measurable_pi_apply j.val) (measurableSet_singleton (p j))

theorem section_mass {n : ℕ} (p : Fin n → Bool) :
    fairCoin (sectionAt p) = ENNReal.ofReal ((1/2:ℝ)^n) := by
  simpa only [sectionAt, Fintype.card_fin] using finite_pattern_mass Fin.val Fin.val_injective p

private theorem section_disjoint {n : ℕ} (s : Finset (Fin n → Bool)) :
    PairwiseDisjoint (↑s : Set (Fin n → Bool)) sectionAt := by
  intro p _ q _ h
  exact disjoint_left.mpr fun H hp hq => h (funext fun j => (hp j).symm.trans (hq j))

open scoped Classical in
private noncomputable def live (E : Set Oracle) (n : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun p => (sectionAt p ∩ E).Nonempty)

private def hull (E : Set Oracle) (n : ℕ) : Set Oracle :=
  ⋃ p ∈ live E n, sectionAt p

private theorem mem_live {E : Set Oracle} {n : ℕ} {p : Fin n → Bool} :
    p ∈ live E n ↔ (sectionAt p ∩ E).Nonempty := by
  classical
  simp [live]

private theorem mem_hull {E : Set Oracle} {H : Oracle} {n : ℕ} :
    H ∈ hull E n ↔ ∃ K ∈ E, ∀ j < n, K j = H j := by
  constructor
  · intro h
    obtain ⟨p,hp,hH⟩ := mem_iUnion₂.mp h
    obtain ⟨K,hK,he⟩ := mem_live.mp hp
    exact ⟨K,he,fun j hj => (hK ⟨j,hj⟩).trans (hH ⟨j,hj⟩).symm⟩
  · rintro ⟨K,he,h⟩
    exact mem_iUnion₂.mpr ⟨fun j => H j.val,mem_live.mpr ⟨K,fun j => h _ j.isLt,he⟩,mem_section H⟩

private theorem hull_inter {E : Set Oracle} (hc : IsClosed E) : (⋂ n, hull E n) = E := by
  ext H
  constructor
  · intro h
    by_contra hh
    obtain ⟨n,hn⟩ := TT.exists_cyl_subset hc.isOpen_compl hh
    obtain ⟨K,hk,hk'⟩ := mem_hull.mp (mem_iInter.mp h n)
    exact hn hk' hk
  · exact fun h => mem_iInter.mpr fun _ => mem_hull.mpr ⟨H,h,fun _ _ => rfl⟩

/-- A positive closed set has conditional measure above one half in a cylinder. -/
theorem dense_prefix {E : Set Oracle} (hc : IsClosed E) (hp : 0 < fairCoin E) :
    ∃ n, ∃ p : Fin n → Bool, fairCoin (sectionAt p) < 2 * fairCoin (sectionAt p ∩ E) := by
  classical
  have hm (n) : MeasurableSet (hull E n) := by
    unfold hull
    exact MeasurableSet.biUnion (live E n).countable_toSet (fun p _ => section_measurable p)
  have ha : Antitone (hull E) := by
    intro i j hi H hh
    obtain ⟨K,hK,h⟩ := mem_hull.mp hh
    exact mem_hull.mpr ⟨K,hK,fun n hn => h n (hn.trans_le hi)⟩
  have hlim := tendsto_measure_iInter_atTop (μ := fairCoin) (fun i => (hm i).nullMeasurableSet)
    ha ⟨0,measure_ne_top _ _⟩
  rw [hull_inter hc] at hlim
  have hl : fairCoin E < 2 * fairCoin E := by
    rw [two_mul]
    exact ENNReal.lt_add_right (measure_ne_top _ _) hp.ne'
  obtain ⟨n,hn⟩ := (hlim.eventually (gt_mem_nhds hl)).exists
  by_contra! he
  change fairCoin (hull E n) < 2 * fairCoin E at hn
  have hcover : E ⊆ ⋃ p ∈ live E n, sectionAt p ∩ E := fun H h =>
    mem_iUnion₂.mpr ⟨fun j => H j.val,mem_live.mpr ⟨H,mem_section H,h⟩,mem_section H,h⟩
  apply (not_le.mpr hn)
  calc
    2 * fairCoin E ≤ 2 * ∑ p ∈ live E n, fairCoin (sectionAt p ∩ E) :=
      mul_le_mul_of_nonneg_left ((measure_mono hcover).trans (measure_biUnion_finset_le _ _)) (by simp)
    _ ≤ fairCoin (hull E n) := by
      unfold hull
      rw [measure_biUnion_finset (section_disjoint _) (fun p _ => section_measurable p),
        Finset.mul_sum]
      exact Finset.sum_le_sum fun p _ => he n p

end Elementary.Coin
