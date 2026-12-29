module
public import Elementary.ConeOps
public import Elementary.ConeLift

/-! # Recovery above the source base

Pulling the decoder bound back across the cone isomorphism adjoins
the source base to the packed oracle. That oracle already computes
the source input. We can therefore remove the generic and random
parameters using the original cancellation lemmas. -/
@[expose] public section
open OAI.TuringRigidity Set Topology Filter
open TT (ojoin)
namespace Elementary.Cone
open Realize

variable {a b : EDegree}

/-- Every isomorphism between the two principal upper cones is
pointwise expansive in the ambient order. -/
theorem image_ge (e : Set.Ici a ≃o Set.Ici b) (d : Set.Ici a) : d.val ≤ (e d).val := by
  obtain ⟨X,hX⟩ := deg_surjective d.val
  have hbase : a ≤ deg X := by rw [hX]; exact d.property
  have hd : up e d.val = (e d).val := up_of_le e d.property
  obtain ⟨A,hA⟩ := deg_surjective (up e.symm (deg X))
  obtain ⟨F,hF,hf⟩ := borel_lift e
  obtain ⟨I,hI,hi,C,hc,hcont,hfib⟩ := regular_lift e.symm
  let _ : Nonempty Op := ⟨⟨_,ef_id⟩⟩
  obtain ⟨σ,hσ⟩ := exists_surjective_nat Program
  rw [← hd,← hX,adjoint e,sup_eq_right.mpr hbase,← hA,deg_le]
  apply measure_cancel
  filter_upwards [Decoder.decode_from_countable hc hI hcont hfib] with H hdecode
  let W := params F X H
  let R := fun n => repertoire W (σ n)
  have hb : ∀ᶠ z in residual (Oracle × Aux), ∃ n, Decoder.BaseAt (R n) F I H X z := by
    apply Eventually.of_forall
    intro z
    obtain ⟨f,hf'⟩ := base_at hf hi X H z
    obtain ⟨n,hn⟩ := hσ f
    exact ⟨n,by unfold R; rw [hn]; exact hf'⟩
  have hs (k : ℕ) : ∀ᶠ z in residual (Oracle × Aux), ∃ n, Decoder.ShiftAt (R n) F I k z := by
    apply Eventually.of_forall
    intro z
    obtain ⟨f,hf'⟩ := shift_at hf hi W k z
    obtain ⟨n,hn⟩ := hσ f
    exact ⟨n,by unfold R; rw [hn]; exact hf'⟩
  obtain ⟨n,m,B,T,ho,hne,hread⟩ := hdecode X F R hF (fun n a => regular W (σ n a)) hb hs
  apply deg_le.mp
  apply aux_cancel A (ojoin X H) ho hne
  filter_upwards [hread] with p hp ht
  have h := search_red (X := X) (B := B) (assembled_uniform W (σ n) (σ m) F p)
    ((hp ht).mono fun _ h => h.2)
  have hx : a ≤ deg (ojoin (ojoin X H) (auxJoin p)) := by
    rw [deg_join,deg_join]
    exact hbase.trans (le_sup_left.trans le_sup_left)
  rw [hA,← sup_eq_right.mpr hx,← adjoint e,← map_aux hf]
  exact deg_le.mpr h

end Elementary.Cone
