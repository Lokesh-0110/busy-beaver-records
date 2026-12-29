module

public import Elementary.Labels
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# A single random labeling works at every cylinder

The only probabilistic input is the finite cylinder law for a fair binary
oracle. For a fixed desired label r ≤ i it suffices to match one pattern of
i+1 bits. A finite count and Bernoulli's inequality give a summable error.
No independence between experiments at different i is needed.
-/

@[expose] public section

open OAI.TuringRigidity Set Topology Filter MeasureTheory
open TT (Ncyl pre)
open scoped ENNReal

namespace Elementary

/-- Store the word as low-order bits followed by a terminal one. -/
def wordCode : List Bool → ℕ
  | [] => 1
  | b :: p => 2 * wordCode p + b.toNat

theorem wordCode_pos (p : List Bool) : 0 < wordCode p := by
  induction p with
  | nil => simp [wordCode]
  | cons b p ih => rw [wordCode]; omega

theorem wordCode_injective : Function.Injective wordCode := by
  intro p q
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => simp
    | cons b q => have := wordCode_pos q; simp only [wordCode]; omega
  | cons b p ih =>
    cases q with
    | nil => have := wordCode_pos p; simp only [wordCode]; omega
    | cons c q =>
      intro h
      rw [wordCode,wordCode] at h
      cases b <;> cases c <;> simp at h ⊢ <;> first | exact ih h | omega

theorem wordCode_lt (p : List Bool) : wordCode p < 2^(p.length+1) := by
  induction p with
  | nil => simp [wordCode]
  | cons b p ih =>
    rw [wordCode,List.length_cons,pow_succ]
    cases b <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega

/-- The binary length of a query is linear in the length of the prefix. -/
def address (p : List Bool) (j : ℕ) := Nat.pair (wordCode p) j

theorem address_lt (p : List Bool) (j : ℕ) (hj : j < p.length) :
    address p j < 2^((p.length+1)*2) := by
  rw [pow_mul]
  apply (Nat.pair_lt_max_add_one_sq _ _).trans_le
  apply Nat.pow_le_pow_left
  have h := Nat.lt_two_pow_self (n := p.length+1)
  exact Nat.succ_le_of_lt (max_lt (wordCode_lt p) (by omega))

theorem address_inj {p q : List Bool} {j k : ℕ}
    (h : address p j = address q k) : p = q ∧ j = k :=
  ⟨wordCode_injective (Nat.pair_eq_pair.mp h).1,(Nat.pair_eq_pair.mp h).2⟩

/-- Count initial ones, stopping at the first zero or at the prefix length. -/
def label (H : Oracle) (p : List Bool) : ℕ :=
  Nat.find (show ∃ k, k = p.length ∨ H (address p k) = false from ⟨p.length, Or.inl rfl⟩)

theorem label_le (H : Oracle) (p : List Bool) : label H p ≤ p.length :=
  Nat.find_le (Or.inl rfl)

def pattern {i : ℕ} (r : Fin (i+1)) (j : Fin (i+1)) : Bool := decide (j < r)

theorem label_eq_of_pattern {i : ℕ} (r : Fin (i+1)) (H : Oracle)
    (p : List Bool) (hp : i < p.length)
    (h : ∀ j : Fin (i+1), H (address p j) = pattern r j) :
    label H p = r.val := by
  apply (Nat.find_eq_iff _).mpr
  refine ⟨Or.inr ?_,?_⟩
  · simpa [pattern] using h r
  · intro n hn
    have h1 := h ⟨n,by omega⟩
    have hlt : (⟨n,by omega⟩ : Fin (i+1)) < r := hn
    simp only [pattern,decide_eq_true hlt] at h1
    rintro (he|he)
    · omega
    · simp [he] at h1


/-- The actual product of uniform distributions on Boolean coordinates. -/
noncomputable def fairCoin : Measure Oracle :=
  Measure.infinitePi (fun _ : ℕ => (PMF.uniformOfFintype Bool).toMeasure)

instance : IsProbabilityMeasure fairCoin := by
  unfold fairCoin
  infer_instance

theorem finite_pattern_mass {α : Type} [Fintype α] (f : α → ℕ)
    (hf : Function.Injective f) (s : α → Bool) :
    fairCoin {H | ∀ a, H (f a) = s a} =
      ENNReal.ofReal ((1/2 : ℝ)^Fintype.card α) := by
  let J := Finset.univ.image f
  let g := Function.extend f s (fun _ => false)
  have hg (a : α) : g (f a) = s a := hf.extend_apply _ _ _
  have he : {H : Oracle | ∀ a, H (f a) = s a} =
      (↑J : Set ℕ).pi (fun j => {g j}) := by
    ext H
    rw [Set.mem_pi]
    constructor
    · intro h j hj
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hj
      exact mem_singleton_iff.mpr ((h a).trans (hg a).symm)
    · intro h a
      rw [← hg a]
      exact mem_singleton_iff.mp (h (f a) (Finset.mem_image_of_mem f (Finset.mem_univ _)))
  rw [he,fairCoin,Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  have hJ : J.card = Fintype.card α :=
    (Finset.card_image_of_injective _ hf).trans Finset.card_univ
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply,Fintype.card_bool,Nat.cast_ofNat,Finset.prod_const,hJ,
    ENNReal.ofReal_pow (by norm_num : 0 ≤ (2:ℝ)⁻¹),one_div,
    ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (2:ℝ)),ENNReal.ofReal_ofNat]

/-- Independent uniform blocks. The event that all n blocks avoid one word
is covered by a disjoint list of assignments indexed by functions into the
remaining alphabet. Only the union bound is needed. -/
theorem avoid_pattern {n k : ℕ} (f : Fin n × Fin k → ℕ)
    (hf : Function.Injective f) (s : Fin k → Bool) :
    fairCoin {H | ∀ u : Fin n, (fun j : Fin k => H (f (u,j))) ≠ s} ≤
      ENNReal.ofReal ((((2:ℝ)^k - 1) / 2^k)^n) := by
  classical
  let A := { t : Fin k → Bool // t ≠ s }
  let T := fun (a : Fin n → A) => {H : Oracle | ∀ z : Fin n × Fin k, H (f z) = (a z.1).val z.2}
  have hsub : {H : Oracle | ∀ u : Fin n, (fun j : Fin k => H (f (u,j))) ≠ s}
      ⊆ ⋃ a, T a := by
    intro H hH
    exact mem_iUnion.mpr ⟨fun u => ⟨_,hH u⟩,fun _ => rfl⟩
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le fairCoin T).trans ?_)
  have hT (a : Fin n → A) : fairCoin (T a) =
      ENNReal.ofReal ((1/2:ℝ)^(n*k)) := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using
      finite_pattern_mass f hf (fun z => (a z.1).val z.2)
  have hA : Fintype.card A = 2^k-1 := by
    change Fintype.card { t : Fin k → Bool // ¬ t = s } = _
    rw [Fintype.card_subtype_compl (fun t => t = s),Fintype.card_subtype_eq,
      Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  simp only [hT,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Fintype.card_fun,Fintype.card_fin,hA]
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [Nat.cast_pow,Nat.cast_sub Nat.one_le_two_pow,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,
    Nat.mul_comm n k,pow_mul,one_div_pow,← mul_pow,← div_eq_mul_one_div]


private theorem coupon_half (n : ℕ) (hn : 0 < n) :
    (((n:ℝ)-1)/n)^n ≤ 1/2 := by
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by positivity
  have hi : 0 < (n:ℝ)⁻¹ := by positivity
  have hpow : 2 ≤ (1+(n:ℝ)⁻¹)^n := by
    have h := one_add_mul_le_pow (a := (n:ℝ)⁻¹) (by linarith) n
    rw [mul_inv_cancel₀ hp.ne'] at h
    linarith
  have hc : 0 ≤ ((n:ℝ)-1)/n := div_nonneg (by linarith) hp.le
  have hr : ((n:ℝ)-1)/n * (1+(n:ℝ)⁻¹) ≤ 1 := by
    field_simp
    nlinarith
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  refine (mul_le_mul_of_nonneg_left hpow (pow_nonneg hc _)).trans ?_
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg hc (by positivity)) hr

/-- A geometric majorant, obtained by grouping the independent trials into
blocks of 2^(i+1) and bounding each block's failure probability by 1/2. -/
private theorem coupon_bound (i : ℕ) :
    ((i:ℝ)+1) * (((2:ℝ)^(i+1) - 1)/2^(i+1))^(2^(2*i+2)) ≤ (1/2)^i := by
  have hhalf : (((2:ℝ)^(i+1)-1)/2^(i+1))^(2^(i+1)) ≤ 1/2 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using
      coupon_half (2^(i+1)) (by positivity)
  have hx : (i:ℝ)+1 ≤ 2^i := by
    exact_mod_cast (Nat.lt_two_pow_self (n := i))
  have hy : 2*i ≤ 2^(i+1) := by
    rw [pow_succ]
    have := Nat.lt_two_pow_self (n := i)
    omega
  have hz : 1 ≤ (2:ℝ)^(i+1) := one_le_pow₀ (by norm_num)
  rw [show 2*i+2 = i+1+(i+1) by omega,pow_add (2:ℕ) (i+1) (i+1),pow_mul]
  calc
    _ ≤ (2:ℝ)^i * (1/2)^(2*i) :=
      mul_le_mul hx ((pow_le_pow_left₀ (pow_nonneg
        (div_nonneg (sub_nonneg.mpr hz) (by positivity)) _) hhalf _).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hy)) (pow_nonneg (pow_nonneg (div_nonneg (sub_nonneg.mpr hz) (by positivity)) _) _) (by positivity)
    _ = _ := by rw [pow_mul,← mul_pow]; norm_num


namespace Probe

variable {I : Oracle → Oracle} {C : Set Oracle} {B : List Bool} {i : ℕ}

/-- A single finite experiment. -/
def sees (P : Probe I C B i) (H : Oracle) : Prop :=
  ∀ r : Fin (i+1), ∃ u, label H (pre (I (P.W u)) P.ℓ) = r.val

theorem failure_mass (P : Probe I C B i) :
    fairCoin {H | ¬ P.sees H} ≤ (2:ℝ≥0∞)⁻¹ ^ i := by
  let f : Fin (2^(2*i+2)) × Fin (i+1) → ℕ :=
    fun z => address (pre (I (P.W z.1)) P.ℓ) z.2
  have hf : Function.Injective f := by
    intro x y h
    have ⟨hp,hj⟩ := address_inj h
    exact Prod.ext (P.distinct hp) (Fin.ext hj)
  let D : Fin (i+1) → Set Oracle := fun r =>
    {H | ∀ u : Fin (2^(2*i+2)), (fun j : Fin (i+1) => H (f (u,j))) ≠ pattern r}
  have hsub : {H | ¬ P.sees H} ⊆ ⋃ r, D r := by
    intro H h
    by_contra habs
    apply h
    intro r
    have : ¬ H ∈ D r := fun hD => habs (mem_iUnion.mpr ⟨r,hD⟩)
    change ¬ ∀ u, (fun j => H (f (u,j))) ≠ pattern r at this
    push Not at this
    obtain ⟨u,hu⟩ := this
    exact ⟨u,label_eq_of_pattern r H _ (by rw [TT.length_pre]; have := P.level; omega)
      (fun j => congrFun hu j)⟩
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le fairCoin D).trans ?_)
  refine (Finset.sum_le_sum (s := Finset.univ) (fun r _ => avoid_pattern f hf (pattern r))).trans ?_
  have hc := ENNReal.ofReal_le_ofReal (coupon_bound i)
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num : 0 ≤ (1/2:ℝ))] at hc
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one,ENNReal.ofReal_add (by positivity : 0 ≤ (i:ℝ)) (by norm_num : (0:ℝ) ≤ 1),
    ENNReal.ofReal_natCast,ENNReal.ofReal_one,one_div,
    ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (2:ℝ)), ENNReal.ofReal_ofNat] using hc

end Probe


/-- A single oracle works eventually in each cylinder. The threshold may
depend on the cylinder. -/
theorem fair_probes {I : Oracle → Oracle} {C : Set Oracle}
    (hC : C ∈ residual Oracle) (hf : ∀ Y, {X | X ∈ C ∧ I X = Y}.Countable) :
    ∀ᵐ H ∂fairCoin, ∀ B : List Bool, ∀ᶠ i in atTop,
      ∃ P : Probe I C B i, P.sees H := by
  refine ae_all_iff.mpr ?_
  intro B
  let P (i : ℕ) := Classical.choice (probe_exists hC hf B i)
  let E (i : ℕ) := {H | ¬ (P i).sees H}
  have hs : ∑' i, fairCoin (E i) ≠ ∞ := by
    have h : ∑' i, fairCoin (E i) ≤ ∑' i : ℕ, (2:ℝ≥0∞)⁻¹ ^ i :=
      ENNReal.tsum_le_tsum (fun i => (P i).failure_mass)
    rw [ENNReal.tsum_geometric_two] at h
    exact ne_top_of_le_ne_top (by norm_num) h
  filter_upwards [ae_eventually_notMem hs] with H h
  filter_upwards [h] with i hi
  exact ⟨P i,by_contra fun hn => hi hn⟩

/-- Membership in a visible open box forces every bit and label needed
at the same level. Each open coordinate meets the domain of continuity. -/
structure VisibleBox (I : Oracle → Oracle) (C : Set Oracle)
    (B : List Bool) (H : Oracle) (i : ℕ) where
  j : ℕ
  ℓ : ℕ
  visible : j < B.length + (2*i+3)
  level : 2*i+2 ≤ ℓ
  D : Set Oracle
  E : Set Oracle
  G : Fin (i+1) → Set Oracle
  left : IsOpen D ∧ (D ∩ C).Nonempty ∧ D ⊆ Ncyl B
  right : IsOpen E ∧ (E ∩ C).Nonempty ∧ E ⊆ Ncyl B
  witnesses : ∀ r, IsOpen (G r) ∧ (G r ∩ C).Nonempty ∧ G r ⊆ Ncyl B
  split : ∀ U ∈ D ∩ C, ∀ V ∈ E ∩ C,
    U j ≠ V j ∧ pre (I U) ℓ = pre (I V) ℓ ∧ I U ℓ ≠ I V ℓ
  colors : ∀ r, ∀ W ∈ G r ∩ C, label H (pre (I W) ℓ) = r.val

/-- Relative continuity upgrades a finite success to an open box. -/
theorem Probe.box {I : Oracle → Oracle} {C : Set Oracle} {B : List Bool} {i : ℕ}
    {H : Oracle} (P : Probe I C B i) (hc : ContinuousOn I C) (h : P.sees H) :
    Nonempty (VisibleBox I C B H i) := by
  obtain ⟨D,hD,hU,hDU⟩ := finite_observation hc P.memU P.j P.ℓ
  obtain ⟨E,hE,hV,hEV⟩ := finite_observation hc P.memV P.j P.ℓ
  choose f hf using h
  choose G hG hW hGW using
    (fun r => finite_observation hc (P.memW (f r)) P.j P.ℓ)
  refine ⟨⟨P.j,P.ℓ,P.visible,P.level,D ∩ Ncyl B,E ∩ Ncyl B,
    fun r => G r ∩ Ncyl B,
    ⟨hD.inter (TT.isOpen_Ncyl _),⟨P.U,⟨hU,P.memU.1⟩,P.memU.2⟩,inter_subset_right⟩,
    ⟨hE.inter (TT.isOpen_Ncyl _),⟨P.V,⟨hV,P.memV.1⟩,P.memV.2⟩,inter_subset_right⟩,
    fun r => ⟨(hG r).inter (TT.isOpen_Ncyl _),
      ⟨P.W (f r),⟨hW r,(P.memW _).1⟩,(P.memW _).2⟩,inter_subset_right⟩,?_,?_⟩⟩
  · rintro U ⟨⟨hu,_⟩,huC⟩ V ⟨⟨hv,_⟩,hvC⟩
    have ⟨_,hu1,hu2,hu3⟩ := hDU U ⟨hu,huC⟩
    have ⟨_,hv1,hv2,hv3⟩ := hEV V ⟨hv,hvC⟩
    rw [hu1,hu2,hu3,hv1,hv2,hv3]
    exact ⟨P.different,P.agree,P.split⟩
  · rintro r W ⟨⟨hw,_⟩,hwC⟩
    rw [(hGW r W ⟨hw,hwC⟩).2.2.1]
    exact hf r

/-- Lemma 4, with the improved bound j < |B| + 2*i + 3. -/
theorem visible_witnesses {I : Oracle → Oracle} {C : Set Oracle}
    (hC : C ∈ residual Oracle) (hc : ContinuousOn I C)
    (hf : ∀ Y, {X | X ∈ C ∧ I X = Y}.Countable) :
    ∀ᵐ H ∂fairCoin, ∀ B : List Bool, ∀ᶠ i in atTop,
      Nonempty (VisibleBox I C B H i) := by
  filter_upwards [fair_probes hC hf] with H h
  intro B
  filter_upwards [h B] with i hi
  obtain ⟨P,hP⟩ := hi
  exact P.box hc hP

end Elementary

