/-
Adapted from OpenAI's DegreeRigidity development, Apache-2.0, in the
module port by Bjørn Kjos-Hanssen's project. See LICENSE and NOTICE.
Modified: only a residual set of pairs needs to admit the addition
computation. Based on ProgramSelection, LocalPrograms, RecoverySetup
and EffectiveRecovery.
-/
module

public import OAI.Computability.DegreeRigidity.Computability.EffectiveRecovery

@[expose] public section

open OAI.TuringRigidity Set Topology
open Filter hiding join

namespace Cocones

/-- Search the enumerated programs. Where none works, return a default.
The default is discarded before using continuity of the selector. -/
private theorem select_residual_program {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] (R : X → ℕ → Prop)
    (hR : ∀ n, MeasurableSet {p | R p n})
    (hh : ∀ᶠ p in residual X, ∃ n, R p n) :
    ∃ (e : X → ℕ) (E : Set X), E ∈ residual X ∧ ContinuousOn e E ∧
      ∀ p ∈ E, R p (e p) := by
  classical
  let S : Set X := {p | ∃ n, R p n}
  have hS : MeasurableSet S := by
    rw [show S = ⋃ n, {p | R p n} by ext; simp [S]]
    exact MeasurableSet.iUnion hR
  let P := fun p n => R p n ∨ p ∉ S
  have ht : ∀ p, ∃ n, P p n := by
    intro p
    by_cases hp : p ∈ S
    · obtain ⟨n,hn⟩ := hp
      exact ⟨n,Or.inl hn⟩
    · exact ⟨0,Or.inr hp⟩
  have he := leastSuccess_measurable P ht (fun n => (hR n).union hS.compl)
  obtain ⟨D,hD,hc⟩ := measurable_continuousOn_residual _ he
  refine ⟨leastSuccess P ht,D ∩ S,inter_mem hD hh,hc.mono inter_subset_left,?_⟩
  intro p hp
  exact (leastSuccess_spec P ht p).resolve_right (not_not.mpr hp.2)

/-- Four-value recovery under generic addition. The residual set for
program selection includes only pairs at which the selected program works.
The affine homeomorphisms in goodPairs_residual keep all relevant
translates inside that same set. -/
theorem recover_of_residual_add (F : ℝ → Oracle) (hF : Measurable F)
    (hfiber : ∀ B, {x | F x = B}.Countable)
    (hadd : ∀ᶠ p : ℝ × ℝ in residual (ℝ × ℝ),
      Reduces (F (p.1+p.2)) (join (F p.1) (F p.2)))
    (t : ℝ) (ht : Irrational t) (ht0 : 0 < t) (ht1 : t < 1) :
    ∀ᶠ p : ℝ × ℝ in residual (ℝ × ℝ), ∃ δ : ℚ,
      Reduces (cut t) (fourTuple F t p.1 p.2 δ) := by
  let R : (ℝ × ℝ) → ℕ → Prop := fun p n =>
    OracleCode.eval (oracleFunction (join (F p.1) (F p.2))) (codeEnumeration n) =
      oracleFunction (F (p.1+p.2))
  have hR : ∀ n, MeasurableSet {p | R p n} := by
    intro n
    exact OracleCode.success_measurable (codeEnumeration n)
      (fun p : ℝ × ℝ => join (F p.1) (F p.2)) (fun p : ℝ × ℝ => F (p.1+p.2))
      (join_measurable _ _ (hF.comp measurable_fst) (hF.comp measurable_snd))
      (hF.comp ((continuous_fst.add continuous_snd).measurable))
  have hex : ∀ᶠ p in residual (ℝ × ℝ), ∃ n, R p n := by
    filter_upwards [hadd] with p h
    obtain ⟨c,hc⟩ := (OracleCode.turingReducible_iff_exists_code _ _).mp h
    obtain ⟨n,hn⟩ := codeEnumeration_surjective c
    exact ⟨n,by simpa only [R,hn] using hc⟩
  obtain ⟨e,E,hE,he,hspec⟩ := select_residual_program R hR hex
  obtain ⟨D,hD,hFD⟩ := measurable_continuousOn_residual F hF
  filter_upwards [goodPairs_residual t D E hD hE] with p hgood
  rcases p with ⟨u,v⟩
  obtain ⟨ρ,hρ,hρ1,hp,hq⟩ := fixed_local_indices t u v D E e he hgood
  obtain ⟨lo,hi,j,δ,hloρ,hlo,hhi,hhiρ,hδ,hδρ,hgap,hleft,hright⟩ :=
    exists_endpoint_bands F hfiber D hD hFD t u ρ hρ (fun s hs => (hgood s hs).1)
  have hdata : Nonempty (RecoveryData F t u v) := by
    refine ⟨{
      radius := ρ, radius_pos := hρ, radius_lt_one := hρ1,
      lo := lo, hi := hi, lo_gt := hloρ, lo_neg := hlo, hi_pos := hhi, hi_lt := hhiρ,
      delta := δ, delta_pos := hδ, delta_lt := hδρ, delta_gap := hgap,
      bit := j, forward := e (u,v-u), backward := e (v,u-v),
      left := hleft, right := hright, forward_correct := ?_, backward_correct := ?_ }⟩
    · intro s hs a ha hsr har
      have heq := hspec (u+s,v-u+a) ((hgood s hs).2.1 a ha)
      dsimp only [R] at heq
      rw [hp s hs a ha hsr har, show (u+s)+(v-u+a) = v+s+a by ring] at heq
      exact heq
    · intro s hs hsr
      have heq := hspec (v+s,u-v) ((hgood s hs).2.2)
      dsimp only [R] at heq
      rw [hq s hs hsr, show (v+s)+(u-v) = u+s by ring] at heq
      exact heq
  obtain ⟨d⟩ := hdata
  exact ⟨d.delta,d.cut_reduces ht ht0 ht1⟩

end Cocones
