module

public import Elementary.Transport

/-!
# Transporting a four-input switch

The assumptions are local equations between actual functions. They do not
require continuity of the original lift or its inverse. The final operation
is a fixed expression in the five families of target operators and the
images of the five auxiliary oracles. Additional fixed parameters in the
two array operations are understood to have been supplied already.
-/

@[expose] public section

open OAI.TuringRigidity Topology Filter
open Cocones (residual_sections section_residual)

namespace Elementary
open Switch

set_option synthInstance.maxSize 1024

structure SwitchPrograms where
  α : Oracle → Quad → Oracle
  β : Oracle → Quad → Oracle
  φ : Oracle → Oracle → Oracle
  ψ : Oracle → Oracle → Oracle
  γ : Fin 4 → Oracle → Oracle → Oracle

namespace SwitchPrograms

def gates (R : SwitchPrograms) : Gates :=
  ⟨fun y d _ => R.α y d, fun y d _ => R.β y d⟩

/-- The target expression does not call the lift, the inverse lift or
the switch predicate. It only sees the target arguments and auxiliaries. -/
def run (R : SwitchPrograms) (Y : Aux) (U : Quad) : Oracle :=
  R.φ ((R.gates.iter slots).forward Y.1 Y.2 (fun i => R.γ i (Y.2 i) (U i)))
    (R.ψ Y.1 (U 0))

structure Regular (R : SwitchPrograms) : Prop where
  α : Continuous (fun z : Aux => R.α z.1 z.2)
  β : Continuous (fun z : Aux => R.β z.1 z.2)
  φ : Continuous (fun z : Oracle × Oracle => R.φ z.1 z.2)
  ψ : Continuous (fun z : Oracle × Oracle => R.ψ z.1 z.2)
  γ : ∀ i, Continuous (fun z : Oracle × Oracle => R.γ i z.1 z.2)

private theorem regular_iter (R : SwitchPrograms) (hr : R.Regular)
    (l : List (Fin 4)) {T : Type} [TopologicalSpace T]
    {X : T → Oracle} {D E : T → Quad} (hx : Continuous X)
    (hd : Continuous D) (he : Continuous E) :
    (Continuous fun t => (R.gates.iter l).forward (X t) (D t) (E t)) ∧
    (Continuous fun t => (R.gates.iter l).backward (X t) (D t) (E t)) := by
  induction l generalizing X D E with
  | nil => exact ⟨hr.α.comp (hx.prodMk hd), hr.β.comp (hx.prodMk hd)⟩
  | cons i l ih =>
    have h := (ih hx hd he).1
    have h' := (ih h (hd.update i ((continuous_apply i).comp he))
      (he.update i ((continuous_apply i).comp hd))).2
    exact ⟨h', h'⟩

theorem Regular.run_continuous {R : SwitchPrograms} (hr : R.Regular) :
    Continuous fun z : Aux × Quad => R.run z.1 z.2 := by
  have hx : Continuous fun z : Aux × Quad => z.1.1 := continuous_fst.fst
  have hd : Continuous fun z : Aux × Quad => z.1.2 := continuous_fst.snd
  have he : Continuous fun z : Aux × Quad => fun i => R.γ i (z.1.2 i) (z.2 i) :=
    continuous_pi fun i => (hr.γ i).comp (((continuous_apply i).comp hd).prodMk
      ((continuous_apply i).comp continuous_snd))
  exact hr.φ.comp (((regular_iter R hr slots hx hd he).1).prodMk
    (hr.ψ.comp (hx.prodMk ((continuous_apply 0).comp continuous_snd))))

/-- The original pair of equations. -/
def PairEquations (R : SwitchPrograms) (F : Oracle → Oracle)
    (M : Quad → Oracle) (S : Set Aux) : Prop :=
  Valid S fun p =>
    R.α (F p.1) (F ∘ p.2) = F (ox p.1 (M p.2)) ∧
    R.β (F (ox p.1 (M p.2))) (F ∘ p.2) = F p.1

/-- The three unary equations use just one target real at a time.
Only the coordinate shifts require the smaller region T. -/
def UnaryEquations (R : SwitchPrograms) (F I E : Oracle → Oracle)
    (S T : Set Aux) (X : Oracle) : Prop :=
  Valid S (fun p => R.φ (F p.1) (F (ox p.1 (I X))) = X) ∧
  Valid S (fun p => R.ψ (F p.1) X = F (ox p.1 (I X))) ∧
  Valid T (fun p => ∀ i, R.γ i (F (p.2 i)) X = F (ox (p.2 i) (E (I X))))

def images (F : Oracle → Oracle) (p : Aux) : Aux := (F p.1, F ∘ p.2)

def displacements (I E : Oracle → Oracle) (U : Quad) : Quad := E ∘ I ∘ U

variable {R : SwitchPrograms} {F I E : Oracle → Oracle} {k : ℕ}
    {M : Quad → Oracle} {S T : Set Aux}

theorem PairEquations.transports (h : R.PairEquations F M S) (e : Quad) :
    Transports S F M e R.gates := by
  constructor
  · filter_upwards [h] with p hp hs
    exact (hp hs).1
  · filter_upwards [h] with p hp hs
    exact (hp hs).2

/-- Input j is the one to be read out. Setting j to 0 or 1 gives
the two branches of a switch. -/
theorem run_fixed (hs : Initial k S) (ht : T ⊆ S)
    (hc : Continuous M) (hm : FourLinear M)
    (hpair : R.PairEquations F M S)
    (U : Quad) (j : Fin 4) (hu : ∀ i, R.UnaryEquations F I E S T (U i))
    (he : Small k (displacements I E U)) (hp : Prefix k (displacements I E U) M)
    (hw : M (displacements I E U) = ox (I (U 0)) (I (U j))) :
    Valid T (fun p => R.run (images F p) U = U j) := by
  let e := displacements I E U
  have hcube := (hpair.transports e).cube hs he hc hp hm
  have hsmall : Vanishes k (fun _ => M e) := by
    intro D n hn
    have hδ := (hp.mixed_prefix [1,2,3]).delta_vanishes 0
    rw [← hm.cancel e D]
    exact hδ D n hn
  have hφ := (hu j).1.shiftL hs (M := fun _ => M e) continuous_const hsmall
  have hγ : ∀ᶠ p in residual Aux, ∀ i, p ∈ T →
      R.γ i (F (p.2 i)) (U i) = F (ox (p.2 i) (e i)) :=
    eventually_all.mpr fun i => ((hu i).2.2).mono fun _ h hw => h hw i
  filter_upwards [hcube, hφ, (hu 0).2.1, hγ] with p hc' hφ' hψ' hγ' hT
  have hS := ht hT
  have hshift : (fun i => R.γ i (F (p.2 i)) (U i)) = F ∘ addAll p.2 e :=
    funext fun i => hγ' i hT
  have heq : ox (ox p.1 (M e)) (I (U j)) = ox p.1 (I (U 0)) := by
    rw [show M e = _ from hw, ← ox_assoc, ox_cancel]
  change R.φ ((R.gates.iter slots).forward (F p.1) (F ∘ p.2)
    (fun i => R.γ i (F (p.2 i)) (U i))) (R.ψ (F p.1) (U 0)) = _
  rw [hshift, hc' hS, hψ' hS, ← heq]
  exact hφ' hS

def InBox (B : Set Oracle) (U : Quad) : Prop := ∀ i, U i ∈ B

theorem all_unary {B : Set Oracle}
    (h : ∀ᶠ z : Oracle × Aux in residual (Oracle × Aux), z.1 ∈ B →
      (z.2 ∈ S → R.φ (F z.2.1) (F (ox z.2.1 (I z.1))) = z.1 ∧
                 R.ψ (F z.2.1) z.1 = F (ox z.2.1 (I z.1))) ∧
      (z.2 ∈ T → ∀ i, R.γ i (F (z.2.2 i)) z.1 = F (ox (z.2.2 i) (E (I z.1))))) :
    ∀ᶠ U in residual Quad, InBox B U → ∀ i, R.UnaryEquations F I E S T (U i) := by
  have hX : ∀ᶠ X in residual Oracle, X ∈ B → R.UnaryEquations F I E S T X := by
    have hu := section_residual (P := fun (X : Oracle) (p : Aux) => X ∈ B →
      (p ∈ S → R.φ (F p.1) (F (ox p.1 (I X))) = X ∧
               R.ψ (F p.1) X = F (ox p.1 (I X))) ∧
      (p ∈ T → ∀ i, R.γ i (F (p.2 i)) X = F (ox (p.2 i) (E (I X))))) h
    filter_upwards [hu] with X hx hb
    exact ⟨hx.mono fun _ h' hs => ((h' hb).1 hs).1,
      hx.mono fun _ h' hs => ((h' hb).1 hs).2, hx.mono fun _ h' => (h' hb).2⟩
  have h4 : ∀ᶠ U in residual Quad, ∀ i, U i ∈ B → R.UnaryEquations F I E S T (U i) :=
    eventually_all.mpr fun i =>
      (tendsto_residual_of_isOpenMap (continuous_apply (A := fun _ : Fin 4 => Oracle) i) (isOpenMap_eval i)).eventually hX
  exact h4.mono fun _ hu hb i => hu i (hb i)

theorem measurable_images (hf : Measurable F) : Measurable (images F) :=
  (hf.comp measurable_fst).prodMk (Measurable.of_eval fun i =>
    hf.comp ((measurable_pi_apply i).comp measurable_snd))

theorem box_open {B : Set Oracle} (hb : IsOpen B) :
    IsOpen {U : Quad | InBox B U} := by
  unfold InBox
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => hb.preimage (continuous_apply i)

/-- Switch transport, with the auxiliary parameters chosen before the
four test arguments. The final application of the section theorem is
justified by Borel measurability of the output comparison. -/
theorem run_generic {B : Set Oracle} {j : Quad → Fin 4}
    (hs : Initial k S) (ht : T ⊆ S) (hto : IsOpen T) (hbo : IsOpen B)
    (hc : Continuous M) (hm : FourLinear M)
    (hr : R.Regular) (hf : Measurable F) (hj : Measurable (fun U : Quad => U (j U)))
    (hpair : R.PairEquations F M S)
    (hunary : ∀ᶠ z : Oracle × Aux in residual (Oracle × Aux), z.1 ∈ B →
      (z.2 ∈ S → R.φ (F z.2.1) (F (ox z.2.1 (I z.1))) = z.1 ∧
                 R.ψ (F z.2.1) z.1 = F (ox z.2.1 (I z.1))) ∧
      (z.2 ∈ T → ∀ i, R.γ i (F (z.2.2 i)) z.1 = F (ox (z.2.2 i) (E (I z.1)))))
    (hcode : ∀ᶠ U in residual Quad, InBox B U →
      Small k (displacements I E U) ∧ Prefix k (displacements I E U) M ∧
      M (displacements I E U) = ox (I (U 0)) (I (U (j U)))) :
    ∀ᶠ p in residual Aux, p ∈ T →
      ∀ᶠ U in residual Quad, InBox B U → R.run (images F p) U = U (j U) := by
  let P := fun (U : Quad) (p : Aux) =>
    InBox B U → p ∈ T → R.run (images F p) U = U (j U)
  have hrel : ∀ᶠ z : Quad × Aux in residual (Quad × Aux), P z.1 z.2 := by
    refine residual_sections (P := P) ?_ ?_
    · have hi : Measurable (fun z : Quad × Aux => (images F z.2, z.1)) :=
        ((measurable_images hf).comp measurable_snd).prodMk measurable_fst
      have h1 := hr.run_continuous.measurable.comp hi
      have h2 := measurableSet_eq_fun h1 (hj.comp (measurable_fst (β := Aux)))
      unfold P
      simp only [imp_iff_not_or]
      exact ((box_open hbo).preimage continuous_fst).measurableSet.compl.union
        (((hto.preimage continuous_snd).measurableSet.compl).union h2)
    · filter_upwards [all_unary hunary, hcode] with U hu hw
      by_cases hb : InBox B U
      · have h := run_fixed hs ht hc hm hpair U (j U) (hu hb) (hw hb).1
          (hw hb).2.1 (hw hb).2.2
        exact h.mono fun _ hx _ => hx
      · exact Eventually.of_forall fun _ h' => (hb h').elim
  have hrev := (tendsto_residual_of_isOpenMap (Homeomorph.prodComm Aux Quad).continuous
    (Homeomorph.prodComm Aux Quad).isOpenMap).eventually hrel
  filter_upwards [section_residual (P := fun p U => P U p) hrev] with p hw hT
  exact hw.mono fun _ h' hB => h' hB hT

end SwitchPrograms
end Elementary
