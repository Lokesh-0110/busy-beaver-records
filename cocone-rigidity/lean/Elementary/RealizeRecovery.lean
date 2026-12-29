module
public import Elementary.RealizeOps
public import Elementary.Lift

/-! # Recovering a degree and cancelling auxiliary oracles

For each fixed input real, the uniform finite decoder succeeds for almost
every labelling. On a nonempty open set of auxiliary oracles we may use
the same programs for all sufficiently large inputs. Pull the resulting
degree bound back along the given order isomorphism before removing the
generic and then the random parameters. -/
@[expose] public section
open OAI.TuringRigidity Set Topology Filter
open TT (ojoin)
namespace Elementary.Realize

/-- Replace all five auxiliary inputs by finite-support oracles while
retaining a fixed continuous reduction on an open set. -/
theorem aux_cancel (A X : Oracle) {V : Set Aux} (ho : IsOpen V) (hne : V.Nonempty)
    (h : ∀ᶠ p in residual Aux, p ∈ V → deg A ≤ deg (ojoin X (auxJoin p))) :
    deg A ≤ deg X := by
  obtain ⟨f,hc,hl,he⟩ := enum
  have hm : Continuous (fun p => ojoin X (auxJoin p)) :=
    TT.continuous_ojoin.comp (continuous_const.prodMk aux_continuous)
  have hr : ∀ᶠ p in residual Aux, ∀ n, f n (ojoin X (auxJoin p)) = A →
      ∃ W : Set Aux, IsOpen W ∧ p ∈ W ∧ ∀ q ∈ W, f n (ojoin X (auxJoin q)) = A :=
    eventually_countable_forall.mpr fun n => TT.Rigidity.locally_equal
      ((hc n).comp hm) (continuous_const (y := A))
  obtain ⟨p,hp,h₁,h₂⟩ := TT.Rigidity.hit (h.and hr) ho hne
  obtain ⟨n,hn⟩ := he _ _ (h₁ hp)
  obtain ⟨W,hw,hpw,hf⟩ := h₂ n hn
  have hd : Dense {Y : Oracle | deg Y ≤ deg X} := by
    rw [dense_iff_inter_open]
    rintro U hU ⟨Y,hY⟩
    obtain ⟨k,hk⟩ := TT.exists_cyl_subset hU hY
    exact ⟨TT.prep (TT.pre Y k) TT.zzero,hk (TT.mem_Ncyl_pre.mp (TT.prep_mem _ _)),
      deg_prep _ X⟩
  have hd' := dense_pi (s := fun _ : Fin 4 => {Y : Oracle | deg Y ≤ deg X}) univ
    (fun _ _ => hd)
  obtain ⟨q,hq,hL,hD⟩ := (hd.prod hd').inter_open_nonempty W hw ⟨p,hpw⟩
  have hb : deg (ojoin X (auxJoin q)) ≤ deg X := by
    simp only [auxJoin,quadJoin,deg_join,sup_le_iff]
    exact ⟨le_rfl,hL,⟨hD 0 (mem_univ _),hD 1 (mem_univ _)⟩,
      hD 2 (mem_univ _),hD 3 (mem_univ _)⟩
  rw [← hf q hq]
  exact (hl _ _).trans hb


/-- Reduction properties needed only after the algebraic and topological
code has been assembled. The finite search may make an arbitrary finite
number of mistakes before its eventual correctness threshold. -/
structure Reductions : Prop where
  array : ∀ H X a D, ERed (Decoder.arrayMap H X a D) (ojoin (ojoin X H) (quadJoin D))
  code : ∀ k X, ERed (Interpolation.code k X) X
  search : ∀ {X Y : Oracle} {B : List Bool} {P : Decoder.Gates},
    (∀ a, ∃ f, EFun f ∧ ∀ U, P a U = f (ojoin Y (quadJoin U))) →
    (∀ᶠ i in atTop, ∀ m, Decoder.Use B i m P → Decoder.search P B i m = X i) → ERed X Y
  cancel : ∀ A X, (∀ᵐ H ∂fairCoin, ERed A (ojoin X H)) → ERed A X

/-- Computations on the source side give a lower bound for every image.
The order isomorphism transports the input relations without transporting
program indices. -/
theorem Reductions.image_ge (r : Reductions) (e : EDegree ≃o EDegree) (d : EDegree) :
    d ≤ e d := by
  obtain ⟨X,rfl⟩ := deg_surjective d
  obtain ⟨A,hA⟩ := deg_surjective (e.symm (deg X))
  obtain ⟨F,hF,hf⟩ := borel_lift e
  obtain ⟨I,hI,hi,C,hc,hcont,hfib⟩ := regular_lift e.symm
  let _ : Nonempty Op := ⟨⟨_,ef_id⟩⟩
  obtain ⟨σ,hσ⟩ := exists_surjective_nat Program
  rw [← e.symm_apply_le, ← hA, deg_le]
  apply r.cancel
  filter_upwards [Decoder.decode_from_countable hc hI hcont hfib] with H hd
  let W := params F X H
  let R := fun n => repertoire W (σ n)
  have hb : ∀ᶠ z in residual (Oracle × Aux), ∃ n, Decoder.BaseAt (R n) F I H X z := by
    apply Eventually.of_forall
    intro z
    obtain ⟨f,hf'⟩ := base_at hf hi X H z (r.array H X)
    obtain ⟨n,hn⟩ := hσ f
    exact ⟨n,by unfold R; rw [hn]; exact hf'⟩
  have hs (k : ℕ) : ∀ᶠ z in residual (Oracle × Aux), ∃ n, Decoder.ShiftAt (R n) F I k z := by
    apply Eventually.of_forall
    intro z
    obtain ⟨f,hf'⟩ := shift_at hf hi W k z (r.code k)
    obtain ⟨n,hn⟩ := hσ f
    exact ⟨n,by unfold R; rw [hn]; exact hf'⟩
  obtain ⟨n,m,B,T,ho,hne,hread⟩ := hd X F R hF (fun n a => regular W (σ n a)) hb hs
  apply deg_le.mp
  apply aux_cancel A (ojoin X H) ho hne
  filter_upwards [hread] with p hp ht
  have h := r.search (X := X) (B := B) (assembled_uniform W (σ n) (σ m) F p)
    ((hp ht).mono fun _ h => h.2)
  have h' := deg_le.mpr h
  rw [hA,e.symm_apply_le,← map_aux hf]
  exact h'

theorem Reductions.rigidity (r : Reductions) (e : EDegree ≃o EDegree) :
    e = OrderIso.refl _ := by
  apply OrderIso.ext
  funext d
  have h := r.image_ge e.symm (e d)
  rw [e.symm_apply_apply] at h
  exact le_antisymm h (r.image_ge e d)

end Elementary.Realize
