module
public import Elementary.Main
public import Elementary.Uniform

/-! # A uniform search from countable families of continuous operators -/

@[expose] public section
open OAI.TuringRigidity Set Topology Filter
namespace Elementary.Decoder

/-- The uniformization and the finite decoder together. Only generic
pointwise existence of the local operations is needed. The same two
indices work for all sufficiently large input positions. No bound on
the effective use is inferred from bare continuity. -/
theorem decode_from_countable {I : Oracle → Oracle} {C : Set Oracle}
    (hc : C ∈ residual Oracle) (hi : Measurable I) (hcont : ContinuousOn I C)
    (hfib : ∀ Y, {U | U ∈ C ∧ I U = Y}.Countable) :
    ∀ᵐ H ∂fairCoin, ∀ (X : Oracle) (F : Oracle → Oracle) (R : ℕ → Fin 3 → SwitchPrograms),
      Measurable F → (∀ n a, (R n a).Regular) →
      (∀ᶠ z in residual (Oracle × Aux), ∃ n, BaseAt (R n) F I H X z) →
      (∀ k, ∀ᶠ z in residual (Oracle × Aux), ∃ r, ShiftAt (R r) F I k z) →
      ∃ n r B T, IsOpen T ∧ T.Nonempty ∧ ∀ᶠ p in residual Aux, p ∈ T →
        let P := assembled (combine (R n) (R r)) F p
        ∀ᶠ i in atTop, (∃ m, Use B i m P) ∧ ∀ m, Use B i m P → search P B i m = X i := by
  filter_upwards [fair_search hc hcont hfib] with H h
  intro X F R hf hr hb hshift
  obtain ⟨n,r,B,T,ho,ht,hrel⟩ :=
    reliable_of_countable hf hi hc hcont hr hb hshift
  refine ⟨n,r,B,T,ho,ht,?_⟩
  filter_upwards [hrel] with p hp hin
  dsimp only
  filter_upwards [h B] with i he
  exact ⟨exists_use (assembled_continuous (combine_regular (hr n) (hr r)) F p) B i,
    fun m => he X _ m (hp hin)⟩

end Elementary.Decoder
