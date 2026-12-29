module
public import Elementary.Bridge
public import Elementary.Search

/-! # From local operator equations to a finite search
The effective use bound is kept separate from mere compactness.
-/

@[expose] public section
open OAI.TuringRigidity Set Topology Filter
open TT (Ncyl pre)

namespace Elementary.Decoder

variable {I : Oracle → Oracle} {C : Set Oracle}

/-- Continuous switches have a common finite use on each finite output range.
This argument supplies no running time. -/
theorem exists_use {P : Gates} (h : ∀ a, Continuous (P a)) (B : List Bool) (i : ℕ) :
    ∃ m, Use B i m P := by
  let good : Set (Quad × Quad) :=
    {z | ∀ a, ∀ j : Fin (Bound B i), P a z.1 j = P a z.2 j}
  have ho : IsOpen good := by
    unfold good
    simp only [Set.ofPred_forall]
    apply isOpen_iInter_of_finite
    intro a
    apply isOpen_iInter_of_finite
    intro j
    have hf := (continuous_apply j.val).comp (h a)
    exact (isOpen_discrete {u : Bool × Bool | u.1 = u.2}).preimage
      ((hf.comp continuous_fst).prodMk (hf.comp continuous_snd))
  let V (n : ℕ) : Set (Quad × Quad) := good ∪ {z | ∃ k, z.1 k n ≠ z.2 k n}
  have hv (n) : IsOpen (V n) := by
    apply ho.union
    rw [Set.ofPred_exists]
    apply isOpen_iUnion
    intro k
    have hf : Continuous (fun X : Quad => X k n) :=
      (continuous_apply n).comp (continuous_apply k)
    exact (isOpen_discrete {u : Bool × Bool | u.1 ≠ u.2}).preimage
      ((hf.comp continuous_fst).prodMk (hf.comp continuous_snd))
  have cover : (univ : Set (Quad × Quad)) ⊆ ⋃ n, V n := by
    rintro ⟨U,V'⟩ _
    by_cases he : U = V'
    · subst V'
      exact mem_iUnion.mpr ⟨0,Or.inl (fun _ _ => rfl)⟩
    obtain ⟨k,hk⟩ := Function.ne_iff.mp he
    obtain ⟨n,hn⟩ := Function.ne_iff.mp hk
    exact mem_iUnion.mpr ⟨n,Or.inr ⟨k,hn⟩⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover V hv cover
  refine ⟨max (Bound B i) (s.sup id + 1),le_max_left _ _,?_⟩
  intro a U V' j hj he
  obtain ⟨n,hn,hz⟩ := mem_iUnion₂.mp (hs (mem_univ (U,V')))
  rcases hz with hg|⟨k,hk⟩
  · exact hg a ⟨j,hj⟩
  · have hl : n ≤ s.sup id := Finset.le_sup (f := id) hn
    exact (hk (he k n (lt_of_lt_of_le (Nat.lt_succ_of_le hl) (le_max_right _ _)))).elim

/-- A single fair labeling works in every cylinder for all the local
programs satisfying the stated equations. For each generic auxiliary
tuple the search works for every sufficiently large bit and every
sufficient query range. -/
theorem decode_from_equations
    (hc : C ∈ residual Oracle) (hi : Measurable I) (hcont : ContinuousOn I C)
    (hfib : ∀ Y, {U | U ∈ C ∧ I U = Y}.Countable) :
    ∀ᵐ H ∂fairCoin, ∀ (B : List Bool) (X : Oracle) (F : Oracle → Oracle)
      (k : ℕ) (S T : Set Aux) (R : Fin 3 → SwitchPrograms),
      Switch.Initial k S → T ⊆ S → IsOpen T →
      (∀ u ∈ Ncyl B ∩ C, ∀ v ∈ Ncyl B ∩ C, pre (I u) k = pre (I v) k) →
      Measurable F → (∀ a, (R a).Regular) →
      (∀ a, (R a).PairEquations F (arrayMap H X a) S) →
      (∀ a, UnaryBox (R a) F I k B S T) →
      ∀ᶠ p in residual Aux, p ∈ T →
        ∀ᶠ i in atTop, (∃ m, Use B i m (assembled R F p)) ∧
          ∀ m, Use B i m (assembled R F p) → search (assembled R F p) B i m = X i := by
  filter_upwards [fair_search hc hcont hfib] with H h
  intro B X F k S T R hs ht hto hp hf hr hpair hu
  filter_upwards [reliable_of_equations hs ht hto hc hp hf hi hr hpair hu] with p hrel hT
  filter_upwards [h B] with i hi'
  exact ⟨exists_use (assembled_continuous hr F p) B i,fun m => hi' X _ m (hrel hT)⟩

end Elementary.Decoder
