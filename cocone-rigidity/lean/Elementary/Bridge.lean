module

public import Elementary.Interpolation
public import Elementary.Decode

/-!
# From the three source predicates to reliable target tests

The switch displacement in the source is causal even if the first
disagreement might never occur. Apply the interpolation and transport
lemmas, then intersect the three residual sets of auxiliary tuples.
-/

@[expose] public section

open OAI.TuringRigidity Filter Topology
open TT (Ncyl pre)
open Elementary.SwitchPrograms (images InBox)
open Elementary.Interpolation (code interpolate table)

namespace Elementary.Decoder

variable {H X : Oracle} {a : Fin 3} {U V : Quad} {I : Oracle → Oracle}

/-- A witness to passing depends only on the prefixes through the split. -/
theorem pass_stable {l : ℕ} (h : Split id (U 0) (U 1) l)
    (ht : test X a (label H (pre (U 2) l)) (label H (pre (U 3) l)))
    (he : ∀ i n, n ≤ l → U i n = V i n) :
    pass id H X a V := by
  have hp (i) : pre (U i) l = pre (V i) l :=
    TT.pre_eq_iff.mpr fun j hj => he i j hj.le
  refine ⟨l, ?_, ?_⟩
  · refine ⟨(hp 0).symm.trans (h.1.trans (hp 1)), ?_⟩
    exact fun hv => h.2 ((he 0 l le_rfl).trans (hv.trans (he 1 l le_rfl).symm))
  · rw [hp 2, hp 3] at ht
    exact ht

theorem pass_open (H X : Oracle) (a : Fin 3) : IsOpen {U : Quad | pass id H X a U} := by
  rw [isOpen_iff_mem_nhds]
  rintro U ⟨l, h, ht⟩
  let D : Set Quad := ⋂ i, {V | V i ∈ TT.cyl (U i) (l+1)}
  have ho : IsOpen D :=
    isOpen_iInter_of_finite fun i => (TT.isOpen_cyl _ _).preimage (continuous_apply i)
  have hm : U ∈ D := Set.mem_iInter.mpr fun _ => fun _ _ => rfl
  refine mem_of_superset (ho.mem_nhds hm) fun V hv => pass_stable h ht ?_
  intro i n hn
  have hw : V i ∈ TT.cyl (U i) (l+1) := Set.mem_iInter.mp hv i
  exact (hw n (Nat.lt_succ_of_le hn)).symm

theorem pass_measurable (hi : Measurable I) (H X : Oracle) (a : Fin 3) :
    MeasurableSet {U : Quad | pass I H X a U} := by
  have hc : Measurable fun U : Quad => I ∘ U :=
    Measurable.of_eval fun i => hi.comp (measurable_pi_apply i)
  exact hc (pass_open H X a).measurableSet

noncomputable def branch (I : Oracle → Oracle) (H X : Oracle) (a : Fin 3) (U : Quad) : Fin 4 := by
  classical
  exact if pass I H X a U then 1 else 0

theorem branch_measurable (hi : Measurable I) (H X : Oracle) (a : Fin 3) :
    Measurable fun U : Quad => U (branch I H X a U) := by
  classical
  have he : (fun U : Quad => U (branch I H X a U)) =
      fun U => if pass I H X a U then U 1 else U 0 := by
    funext U
    by_cases h : pass I H X a U <;> simp [branch,h]
  rw [he]
  exact Measurable.ite (pass_measurable hi H X a) (measurable_pi_apply 1) (measurable_pi_apply 0)

noncomputable def displacement (H X : Oracle) (a : Fin 3) (U : Quad) : Oracle :=
  ox (U 0) (U (branch id H X a U))

private theorem pass_of_seen {n : ℕ} (he : ∀ i j, j ≤ n → U i j = V i j)
    (hn : U 0 n ≠ U 1 n) (hp : pass id H X a U) : pass id H X a V := by
  obtain ⟨l,h,ht⟩ := hp
  have hl : l ≤ n := le_of_not_gt fun h' => hn (TT.pre_eq_iff.mp h.1 n h')
  exact pass_stable h ht fun i j hj => he i j (hj.trans hl)

theorem displacement_causal (H X : Oracle) (a : Fin 3) :
    Interpolation.Causal (displacement H X a) := by
  intro n U V he
  have h₀ := he 0 n le_rfl
  have h₁ := he 1 n le_rfl
  by_cases hn : U 0 n = U 1 n
  · by_cases h : pass id H X a U <;> by_cases h' : pass id H X a V <;>
      simp [displacement,ox,branch,h,h',← h₀,← h₁,hn]
  · have hv : V 0 n ≠ V 1 n := by rwa [← h₀,← h₁]
    have hp : pass id H X a U ↔ pass id H X a V :=
      ⟨pass_of_seen he hn,pass_of_seen (fun i j hj => (he i j hj).symm) hv⟩
    by_cases h : pass id H X a V <;> simp [displacement,ox,branch,hp,h,h₀,h₁]

noncomputable def arrayMap (H X : Oracle) (a : Fin 3) : Quad → Oracle :=
  interpolate (table (displacement H X a))

def assembled (R : Fin 3 → SwitchPrograms) (F : Oracle → Oracle) (p : Aux) : Gates :=
  fun a U => (R a).run (images F p) U

private theorem freeze (G : Aux → Quad → Oracle) (p : Aux)
    (h : Continuous (fun z : Aux × Quad => G z.1 z.2)) : Continuous (G p) := by
  have hx : Continuous (fun U : Quad => (p, U)) := continuous_const.prodMk continuous_id
  exact h.comp hx

theorem assembled_continuous {R : Fin 3 → SwitchPrograms}
    (hr : ∀ a, (R a).Regular) (F : Oracle → Oracle) (p : Aux) (a : Fin 3) :
    Continuous (assembled R F p a) := by
  unfold assembled
  exact freeze (R a).run (images F p) (hr a).run_continuous

def UnaryBox (R : SwitchPrograms) (F I : Oracle → Oracle) (k : ℕ)
    (B : List Bool) (S T : Set Aux) : Prop :=
  ∀ᶠ z : Oracle × Aux in residual (Oracle × Aux), z.1 ∈ Ncyl B →
    (z.2 ∈ S → R.φ (F z.2.1) (F (ox z.2.1 (I z.1))) = z.1 ∧
               R.ψ (F z.2.1) z.1 = F (ox z.2.1 (I z.1))) ∧
    (z.2 ∈ T → ∀ i, R.γ i (F (z.2.2 i)) z.1 = F (ox (z.2.2 i) (code k (I z.1))))

/-- When the inverse lift has a common k-bit prefix on the relevant
continuity set, the mixed difference gives the required displacement. -/
theorem branch_code {k : ℕ} {B : List Bool} {C : Set Oracle}
    (hc : C ∈ residual Oracle)
    (hpre : ∀ u ∈ Ncyl B ∩ C, ∀ v ∈ Ncyl B ∩ C, pre (I u) k = pre (I v) k)
    (H X : Oracle) (a : Fin 3) :
    ∀ᶠ U in residual Quad, InBox (Ncyl B) U →
      Switch.Small k (SwitchPrograms.displacements I (code k) U) ∧
      Switch.Prefix k (SwitchPrograms.displacements I (code k) U) (arrayMap H X a) ∧
      arrayMap H X a (SwitchPrograms.displacements I (code k) U) =
        ox (I (U 0)) (I (U (branch I H X a U))) := by
  have h4 : ∀ᶠ U in residual Quad, ∀ i, U i ∈ C :=
    eventually_all.mpr fun i =>
      (tendsto_residual_of_isOpenMap (continuous_apply (A := fun _ : Fin 4 => Oracle) i)
        (isOpenMap_eval i)).eventually (show ∀ᶠ X in residual Oracle, X ∈ C from hc)
  filter_upwards [h4] with U hu hb
  exact Interpolation.coded_switch (displacement_causal H X a) k (I ∘ U)
    (branch I H X a U) rfl
    (TT.pre_eq_iff.mp (hpre _ ⟨hb 0, hu 0⟩ _ ⟨hb _, hu _⟩))

/-- Assemble three reliable decoder tests from fixed operators satisfying
the local pair and unary equations. No degree structure or time model
is assumed in the transport step. -/
theorem reliable_of_equations {R : Fin 3 → SwitchPrograms}
    {F : Oracle → Oracle} {k : ℕ} {B : List Bool} {C : Set Oracle} {S T : Set Aux}
    (hs : Switch.Initial k S) (ht : T ⊆ S) (hto : IsOpen T) (hc : C ∈ residual Oracle)
    (hpre : ∀ u ∈ Ncyl B ∩ C, ∀ v ∈ Ncyl B ∩ C, pre (I u) k = pre (I v) k)
    (hf : Measurable F) (hi : Measurable I) (hr : ∀ a, (R a).Regular)
    (hpair : ∀ a, (R a).PairEquations F (arrayMap H X a) S)
    (hunary : ∀ a, UnaryBox (R a) F I k B S T) :
    ∀ᶠ p in residual Aux, p ∈ T → Reliable I H X B (assembled R F p) := by
  have h (a : Fin 3) := SwitchPrograms.run_generic (I := I) (E := code k)
    (M := arrayMap H X a) (j := branch I H X a) hs ht hto (TT.isOpen_Ncyl B)
    (Interpolation.continuous_interpolate _) (Interpolation.four_linear _)
    (hr a) hf (branch_measurable hi H X a) (hpair a) (hunary a) (branch_code hc hpre H X a)
  have h4 : ∀ᶠ p in residual Aux, ∀ a, p ∈ T →
      ∀ᶠ U in residual Quad, InBox (Ncyl B) U → assembled R F p a U = U (branch I H X a U) :=
    eventually_all.mpr h
  filter_upwards [h4] with p hp hT
  intro a
  filter_upwards [hp a hT] with U hu hb
  intro j hj
  rw [hu hb]
  by_cases h : pass I H X a U <;> simp [branch, h, hj]

end Elementary.Decoder
