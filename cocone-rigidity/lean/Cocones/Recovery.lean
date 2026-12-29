/-
This file adapts the four-value bound from OpenAI's DegreeRigidity
(Representation/Assembly.lean, Apache-2.0), in the module port by Bjørn
Kjos-Hanssen's project. See LICENSE and NOTICE.
Modified: all uses of the order isomorphism take place inside the
cocones, and addition is required only on a residual set.
-/
module

public import Cocones.Base
public import Cocones.RecoverGeneric
public import RequestProject.TuringConeRigidity

@[expose] public section

open OAI.TuringRigidity Set Topology
open Filter hiding join

namespace Cocones

namespace Recovery

variable {a b : Deletion}

/-- Two real parameters generically preserve any surviving degree. -/
theorem generic_join {x : Degree} (hx : x ∈ kept a) :
    ∀ᶠ p : ℝ × ℝ in residual (ℝ × ℝ),
      x ⊔ realDegree p.1 ⊔ realDegree p.2 ∈ kept a := by
  obtain ⟨A,rfl⟩ := degree_surjective x
  refine (eventually_countable_ball a.property
    (p := fun p : ℝ × ℝ => fun d _ => ¬ d ≤ degree A ⊔ realDegree p.1 ⊔ realDegree p.2)).mpr ?_
  intro d hd
  obtain ⟨Y,rfl⟩ := degree_surjective d
  exact CategorySearch.category_avoidance A Y (hx _ hd)

private theorem measurable_domain (a : Deletion) :
    MeasurableSet {t : ℝ | realDegree t ∈ kept a} := by
  refine measurable_kept a realDegree ?_
  intro d
  obtain ⟨A,rfl⟩ := degree_surjective d
  have he : {t : ℝ | Reduces A (cut t)} =
      ⋃ c : OracleCode, {t | OracleCode.eval (oracleFunction (cut t)) c = oracleFunction A} := by
    ext t
    simp only [mem_ofPred_eq,mem_iUnion]
    exact OracleCode.turingReducible_iff_exists_code _ _
  have hm : MeasurableSet {t : ℝ | Reduces A (cut t)} := by
    rw [he]
    exact MeasurableSet.iUnion (fun c =>
      OracleCode.success_measurable c cut (fun _ => A) cut_measurable measurable_const)
  exact hm.compl

/-- A lift on the real line, completed by the rational-cut map on the deleted cones.
Each fibre then sits over at most two source degrees. -/
private theorem real_lift (e : kept a ≃o kept b) (h : Lift e) :
    ∃ F : ℝ → Oracle, Measurable F ∧ (∀ B, {t | F t = B}.Countable) ∧
      ∀ t, realDegree t ∈ kept a → degree (F t) = act e (realDegree t) := by
  classical
  obtain ⟨G,hG,hg⟩ := h
  let F : ℝ → Oracle := fun t => if realDegree t ∈ kept a then G (cut t) else cut t
  have hm : Measurable F :=
    Measurable.ite (measurable_domain a) (hG.comp cut_measurable) cut_measurable
  have hf (t : ℝ) (ht : realDegree t ∈ kept a) :
      degree (F t) = act e (realDegree t) := by
    dsimp only [F]
    rw [ite_eq_left ht]
    rw [act_eq e ht]
    exact hg (cut t) ht
  refine ⟨F,hm,?_,hf⟩
  intro B
  apply (((countable_degree_fiber (act e.symm (degree B))).union
    (countable_degree_fiber (degree B))).preimage cut_injective).mono
  intro t ht
  change F t = B at ht
  subst B
  by_cases hta : realDegree t ∈ kept a
  · left
    change realDegree t = act e.symm (degree (F t))
    rw [hf t hta,act_symm e hta]
  · right
    change degree (cut t) = degree (F t)
    simp only [F,ite_eq_right hta]

private theorem add_residual (ha : (⊥ : Degree) ∈ kept a) (e : kept a ≃o kept b)
    (F : ℝ → Oracle) (hF : ∀ t, realDegree t ∈ kept a →
      degree (F t) = act e (realDegree t)) :
    ∀ᶠ p : ℝ × ℝ in residual (ℝ × ℝ),
      Reduces (F (p.1+p.2)) (join (F p.1) (F p.2)) := by
  filter_upwards [generic_join ha] with p hp
  have hxy : realDegree p.1 ⊔ realDegree p.2 ∈ kept a := by
    simpa only [bot_sup_eq] using hp
  have hx := lower hxy le_sup_left
  have hy := lower hxy le_sup_right
  have hz := lower hxy (cut_arithmetic.add _ _)
  change degree (F (p.1+p.2)) ≤ degree (F p.1) ⊔ degree (F p.2)
  rw [hF _ hz,hF _ hx,hF _ hy]
  rw [← act_join e hxy]
  exact (act_le_iff e hz hxy).mpr (cut_arithmetic.add _ _)

/-- One surviving bound suffices for the four oracles in the decoder. -/
private theorem tuple_bound (e : kept a ≃o kept b) (F : ℝ → Oracle)
    (hF : ∀ x, realDegree x ∈ kept a →
      degree (F x) = act e (realDegree x))
    (t u v : ℝ) (δ : ℚ) (h : realDegree t ⊔ realDegree u ⊔ realDegree v ∈ kept a) :
    degree (fourTuple F t u v δ) ≤ act e (realDegree t ⊔ realDegree u ⊔ realDegree v) := by
  let d := realDegree t ⊔ realDegree u ⊔ realDegree v
  have ht : realDegree t ≤ d := le_trans le_sup_left le_sup_left
  have hu : realDegree u ≤ d := le_trans le_sup_right le_sup_left
  have hv : realDegree v ≤ d := le_sup_right
  have huv : realDegree (u-v) ≤ d := (cut_arithmetic.sub u v).trans (sup_le hu hv)
  have hvu : realDegree (v-u) ≤ d := (cut_arithmetic.sub v u).trans (sup_le hv hu)
  have hδt : realDegree ((δ : ℝ)*t) ≤ d := (cut_arithmetic.smul δ t).trans ht
  have ht1 : realDegree (t-1) ≤ realDegree t := by
    simpa [sub_eq_add_neg] using cut_arithmetic.translate t (-1)
  have hδt1 : realDegree ((δ : ℝ)*(t-1)) ≤ d :=
    (cut_arithmetic.smul δ (t-1)).trans (ht1.trans ht)
  have h3 : realDegree (v-u+(δ : ℝ)*t) ≤ d :=
    (cut_arithmetic.add _ _).trans (sup_le hvu hδt)
  have h4 : realDegree (v-u+(δ : ℝ)*(t-1)) ≤ d :=
    (cut_arithmetic.add _ _).trans (sup_le hvu hδt1)
  have hvalue : ∀ x : ℝ, realDegree x ≤ d → degree (F x) ≤ act e d := by
    intro x hx
    rw [hF _ (lower h hx)]
    exact (act_le_iff e (lower h hx) h).mpr hx
  change ((degree (F u) ⊔ degree (F (u-v))) ⊔ degree (F (v-u+(δ : ℝ)*t))) ⊔
    degree (F (v-u+(δ : ℝ)*(t-1))) ≤ act e d
  exact sup_le (sup_le (sup_le (hvalue _ hu) (hvalue _ huv)) (hvalue _ h3)) (hvalue _ h4)

/-- Cancellation first shows the named degree is present on the target
side, which licenses the subsequent application of the inverse. -/
private theorem cancel (e : kept a ≃o kept b) (x : Degree) (hx : x ∈ kept a)
    (h : ∀ᶠ p : ℝ × ℝ in residual (ℝ × ℝ),
      x ≤ act e (x ⊔ realDegree p.1 ⊔ realDegree p.2)) :
    x ≤ act e x := by
  obtain ⟨p,hp,hxy⟩ := (dense_of_mem_residual (inter_mem (generic_join hx) h)).nonempty
  have hxb : x ∈ kept b := lower (act_mem e hp) hxy
  have hl : act e.symm x ≤ x := by
    apply ConeRigidity.le_of_residual_le_join
    filter_upwards [generic_join hx,h] with q hq hle
    have ht := (act_le_iff e.symm hxb (act_mem e hq)).mpr hle
    rw [act_symm e hq] at ht
    exact ht
  apply (act_le_iff e.symm hxb (act_mem e hx)).mp
  rw [act_symm e hx]
  exact hl

end Recovery

open Recovery

/-- A Borel lift in one direction implies that every source degree is
bounded by its own image in the ambient Turing order. -/
theorem image_ge {a b : Deletion} (ha : (⊥ : Degree) ∈ kept a) (_hb : (⊥ : Degree) ∈ kept b)
    (e : kept a ≃o kept b) (h : Lift e) (x : kept a) : x.val ≤ (e x).val := by
  by_cases hx : x.val = ⊥
  · rw [hx]
    exact bot_le
  obtain ⟨t,ht,ht0,ht1,hxt⟩ := irrational_degree_coverage x.val hx
  obtain ⟨F,hm,hfib,hF⟩ := real_lift e h
  have hrec := recover_of_residual_add F hm hfib (add_residual ha e F hF) t ht ht0 ht1
  change x.val ≤ (e ⟨x.val,x.property⟩).val
  rw [← act_eq e x.property]
  apply cancel e _ x.property
  rw [← hxt]
  have hta : realDegree t ∈ kept a := by rw [hxt]; exact x.property
  filter_upwards [generic_join hta,hrec] with p hp hr
  obtain ⟨δ,hδ⟩ := hr
  exact le_trans hδ (tuple_bound e F hF t p.1 p.2 δ hp)

end Cocones
