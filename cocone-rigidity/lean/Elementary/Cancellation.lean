module

public import Elementary.Votes
public import Elementary.Majority

/-! # Almost-sure cancellation of a fair random auxiliary oracle -/

@[expose] public section

open OAI.TuringRigidity MeasureTheory

namespace Elementary

/-- The program may depend on the random real. Countability, continuity
and a finite elementary majority suffice to remove that dependence. -/
theorem measure_cancel (A X : Oracle) (h : ∀ᵐ H ∂fairCoin, ERed A (TT.ojoin X H)) :
    ERed A X := by
  let f : {φ // EFun φ} → Oracle → Oracle := Subtype.val
  have hc (a : {φ // EFun φ}) : Continuous (f a) := a.property.continuous
  have he : ∀ᵐ H ∂fairCoin, ∃ a, f a (TT.ojoin X H) = A := by
    filter_upwards [h] with H hH
    obtain ⟨φ,hφ,hA⟩ := hH
    exact ⟨⟨φ,hφ⟩,hA⟩
  obtain ⟨a,_,p,hp⟩ := Coin.majority_of_ae f hc he
  exact majority_red a.property p A X hp

end Elementary
