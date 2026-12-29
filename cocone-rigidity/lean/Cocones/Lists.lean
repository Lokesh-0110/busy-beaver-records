/-
Adapted from Bjørn Kjos-Hanssen's RequestProject/TT/GenericList.lean,
Apache-2.0. See LICENSE and NOTICE.
Modified to use ordinary Turing degrees, cone avoidance and generic guesses.
-/
module

public import Cocones.Meet
public import RequestProject.TT.GenericList

/-!
# Guessing a generic list after a cone has been removed

Recover the second entry of each row by a meet, first on the original list
and then on the shifted list. The parameter arrays must themselves be
generic to support both cone avoidance and the countable family of guesses.
-/

@[expose] public section

open Filter Topology OAI.TuringRigidity TT
open TT.Rigidity (Row Rows col pack col_pack col_red col_functional sums seconds
  continuous_sums continuous_seconds shift continuous_shift open_shift)
open scoped TT.Rigidity

namespace Cocones

/-- Every column and every sum can vary freely. -/
def splitRows : Rows ≃ₜ Oracle × Oracle where
  toFun u := (seconds u, sums u)
  invFun p i := (zaddO (col i p.2) (znegO (col i p.1)), col i p.1)
  left_inv u := by
    funext i
    simp only [sums, seconds, col_pack, zaddO_znegO_cancel]
  right_inv p := by
    apply Prod.ext <;> funext n <;>
      simp only [seconds, sums, pack, zaddO_cancel_znegO, col, Nat.pair_unpair]
  continuous_toFun := continuous_seconds.prodMk continuous_sums
  continuous_invFun := by
    refine continuous_pi fun i => ?_
    have h := (col_functional i).continuous
    exact (continuous_zaddO.comp ((h.comp continuous_snd).prodMk
      (continuous_znegO.comp (h.comp continuous_fst)))).prodMk (h.comp continuous_fst)

theorem lists_zero_avoids {a : Deletion} (ha : (⊥ : Degree) ∈ kept a) : degree zzero ∈ kept a :=
  ha

theorem lists_generic_admitted {a : Deletion} (ha : (⊥ : Degree) ∈ kept a) :
    ∀ᶠ Y in residual Oracle, degree Y ∈ kept a := by
  filter_upwards [avoid (lists_zero_avoids ha)] with Y h
  rw [degree_ojoin] at h
  exact lower h le_sup_right

theorem lists_mAdmitted {Ω : Type} [MeasurableSpace Ω] {f : Ω → Oracle}
    (a : Deletion) (hf : Measurable f) : MeasurableSet {ω | degree (f ω) ∈ kept a} := by
  refine measurable_kept a (fun ω => degree (f ω)) ?_
  intro d
  obtain ⟨A, rfl⟩ := degree_surjective d
  exact (mRed (measurable_const (a := A)) hf).compl

/-- For a fixed second array B, a generic new array D creates no new
common lower bound with B above the chosen column. -/
theorem generic_column_meet (B : Oracle) (i : ℕ) :
    ∀ᶠ D in residual Oracle,
      Meet (degree (ojoin (col i B) D)) (degree B) (degree (col i B)) := by
  have hcol : degree (col i B) ≤ degree B :=
    (ttReducible_of_isTTFunctional (col_functional i) _).reduces
  have he : ∀ᶠ D in residual Oracle, ∀ W ∈ {A : Oracle | Reduces A B},
      degree W ≤ degree (ojoin (col i B) D) → degree W ≤ degree (col i B) := by
    refine (eventually_countable_ball (countable_reduces B)).mpr fun W _ => ?_
    by_cases h : degree W ≤ degree (col i B)
    · exact Eventually.of_forall fun _ _ => h
    filter_upwards [avoid_one (a := degree W) (X := col i B) h] with D hd hw
    exact (hd hw).elim
  filter_upwards [he] with D hd
  intro d
  obtain ⟨W, rfl⟩ := degree_surjective d
  constructor
  · intro h
    rw [degree_ojoin]
    exact ⟨le_trans h le_sup_left, le_trans h hcol⟩
  · exact fun h => hd W h.2 h.1

/-- This relation records admission of both premises, as required
when transporting the meet through an isomorphism of cocones. -/
def ColumnStep (a : Deletion) (i : ℕ) (B D : Oracle) : Prop :=
  Meet (degree (ojoin (col i B) D)) (degree B) (degree (col i B)) ∧
  degree (ojoin (col i B) D) ∈ kept a ∧ degree B ∈ kept a

theorem generic_column {a : Deletion} (ha : (⊥ : Degree) ∈ kept a) (i : ℕ) :
    ∀ᶠ p : Oracle × Oracle in residual (Oracle × Oracle), ColumnStep a i p.1 p.2 := by
  apply residual_sections (P := ColumnStep a i)
  · have hcol : Measurable (fun p : Oracle × Oracle => col i p.1) :=
      (col_functional i).continuous.measurable.comp measurable_fst
    have h := mJoin hcol measurable_snd
    exact (mMeet h measurable_fst hcol).inter
      ((lists_mAdmitted a h).inter (lists_mAdmitted a measurable_fst))
  · filter_upwards [lists_generic_admitted ha] with B hB
    have hcol : degree (col i B) ≤ degree B :=
      (ttReducible_of_isTTFunctional (col_functional i) _).reduces
    have h : degree (col i B) ∈ kept a := lower hB hcol
    filter_upwards [generic_column_meet B i, avoid h] with D hm hd
    exact ⟨hm, hd, hB⟩

def Steps (a : Deletion) (u : Rows) : Prop :=
  ∀ i, Meet (degree (ojoin (u i).1 (sums u))) (degree (seconds u)) (degree (u i).2) ∧
    degree (ojoin (u i).1 (sums u)) ∈ kept a ∧ degree (seconds u) ∈ kept a

/-- Given the sum array, knowing either member of a row is equivalent
to knowing the other one. The two 2-adic operations are tt-computable. -/
theorem exchange_row (u : Rows) (i : ℕ) :
    degree (ojoin (u i).1 (sums u)) = degree (ojoin (u i).2 (sums u)) := by
  have hcol : TTReducible (zaddO (u i).1 (u i).2) (sums u) :=
    col_red i (fun k => zaddO (u k).1 (u k).2)
  have hx : TTReducible (u i).1 (ojoin (u i).2 (zaddO (u i).1 (u i).2)) := by
    refine ⟨_, isTTFunctional_odds.sub isTTFunctional_evens, ?_⟩
    simp only [evens_ojoin, odds_ojoin]
    exact add_sub_cancel_right (Z2.of (u i).1) (Z2.of (u i).2)
  apply (degree_eq_iff _ _).mpr
  exact ⟨(ojoin_ttReducible (hx.trans (ojoin_mono (TTReducible.refl _) hcol))
      (ttReducible_ojoin_right _ _)).reduces,
    (ojoin_ttReducible ((red_of_zaddO _ _).trans
      (ojoin_mono (TTReducible.refl _) hcol)) (ttReducible_ojoin_right _ _)).reduces⟩

theorem generic_steps {a : Deletion} (ha : (⊥ : Degree) ∈ kept a) :
    ∀ᶠ u in residual Rows, Steps a u := by
  unfold Steps
  refine eventually_countable_forall.mpr fun i => ?_
  filter_upwards [(tendsto_residual_of_isOpenMap splitRows.continuous
    splitRows.isOpenMap).eventually (generic_column ha i)] with u hu
  change ColumnStep a i (seconds u) (sums u) at hu
  have heq : col i (seconds u) = (u i).2 := col_pack _ _
  unfold ColumnStep at hu
  rw [heq] at hu
  rw [exchange_row]
  exact hu

abbrev PairCode := ℕ × ℕ
abbrev ListCode := ℕ × PairCode × PairCode

/-- Run one join/meet step with guesses for the two parameters. -/
def step (m : Row → Oracle) (g : Family) (e : PairCode) (u : Rows) (X : Oracle) : Oracle :=
  m (ojoin X (g e.1 (sums u)), g e.2 (seconds u))

theorem mStep {m : Row → Oracle} (hm : Measurable m)
    {g : Family} (hg : ∀ e, Measurable (g e)) (e : PairCode)
    {u : Rows → Rows} {X : Rows → Oracle} (hu : Measurable u) (hX : Measurable X) :
    Measurable fun v => step m g e (u v) (X v) :=
  hm.comp ((mJoin hX ((hg e.1).comp (continuous_sums.measurable.comp hu))).prodMk
    ((hg e.2).comp (continuous_seconds.measurable.comp hu)))

variable {a b : Deletion} {π : kept a ≃o kept b}

theorem step_correct {m : Row → Oracle}
    (hs : ∀ A B c, Meet (degree A) (degree B) c → degree (m (A, B)) = c)
    {u : Rows} (hu : Steps a u) {g : Family} {e : PairCode}
    (hd : degree (g e.1 (sums u)) = act π (degree (sums u)))
    (he : degree (g e.2 (seconds u)) = act π (degree (seconds u)))
    (i : ℕ) {X : Oracle} (hx : degree X = act π (degree (u i).1)) :
    degree (step m g e u X) = act π (degree (u i).2) := by
  apply hs
  obtain ⟨hm, hj, hb⟩ := hu i
  have ht := hm.map π hj hb
  rw [degree_ojoin] at hj ht
  rw [act_join π hj] at ht
  rw [degree_ojoin, hx, hd, he]
  exact ht

def firsts (m : Row → Oracle) (g : Family) (e : ListCode) (u : Rows) : ℕ → Oracle
  | 0 => g e.1 (u 0).1
  | i+1 => step m g e.2.2 (shift u) (step m g e.2.1 u (firsts m g e u i))

def candidate (m : Row → Oracle) (g : Family) (e : ListCode) (u : Rows) : Rows :=
  fun i => (firsts m g e u i, step m g e.2.1 u (firsts m g e u i))

theorem measurable_candidate {m : Row → Oracle} (hm : Measurable m)
    {g : Family} (hg : ∀ e, Measurable (g e)) (e : ListCode) :
    Measurable (candidate m g e) := by
  have h : ∀ i, Measurable fun u => firsts m g e u i := by
    intro i
    induction i with
    | zero => exact (hg e.1).comp (continuous_apply 0).fst.measurable
    | succ i ih =>
      exact mStep hm hg e.2.2 continuous_shift.measurable (mStep hm hg e.2.1 measurable_id ih)
  exact Measurable.of_eval fun i => (h i).prodMk (mStep hm hg e.2.1 measurable_id (h i))

def Images (π : kept a ≃o kept b) (r s : Row) : Prop :=
  degree s.1 = act π (degree r.1) ∧ degree s.2 = act π (degree r.2)

/-- Both packed arrays have correct guesses on a residual set. -/
theorem generic_parameters {g : Family} (h : Covers π g) :
    ∀ᶠ u in residual Rows, (∃ d, degree (g d (sums u)) = act π (degree (sums u))) ∧
      (∃ e, degree (g e (seconds u)) = act π (degree (seconds u))) :=
  (tendsto_residual_of_isOpenMap splitRows.continuous splitRows.isOpenMap).eventually
    (((tendsto_residual_of_isOpenMap continuous_snd isOpenMap_snd).eventually h.guess_image).and
      ((tendsto_residual_of_isOpenMap continuous_fst isOpenMap_fst).eventually h.guess_image))

/-- One of countably many Borel maps is correct simultaneously at every
entry of a generic list. No measurability of the correctness set is needed. -/
theorem generic_list {g : Family} (ha : (⊥ : Degree) ∈ kept a) (h : Covers π g) :
    ∃ F : ListCode → Rows → Rows, (∀ e, Measurable (F e)) ∧
      ∀ᶠ u in residual Rows, ∃ e, ∀ i, Images π (u i) (F e u i) := by
  obtain ⟨m, hm, hs⟩ := selector
  refine ⟨candidate m g, measurable_candidate hm h.measurable, ?_⟩
  have full := (generic_steps ha).and (generic_parameters h)
  have init : ∀ᶠ u in residual Rows, ∃ k, degree (g k (u 0).1) = act π (degree (u 0).1) :=
    (tendsto_residual_of_isOpenMap (continuous_apply 0).fst
      (isOpenMap_fst.comp (isOpenMap_eval 0))).eventually h.guess_image
  filter_upwards [full, (tendsto_residual_of_isOpenMap continuous_shift
    open_shift).eventually full, init] with u hu hv hi
  obtain ⟨hu, ⟨d, hd⟩, ⟨e, he⟩⟩ := hu
  obtain ⟨hv, ⟨d', hd'⟩, ⟨e', he'⟩⟩ := hv
  obtain ⟨r, hr⟩ := hi
  let c : ListCode := (r, (d, e), (d', e'))
  have even := step_correct hs hu (g := g) (e := (d, e)) hd he
  have odd := step_correct hs hv (g := g) (e := (d', e')) hd' he'
  have first : ∀ i, degree (firsts m g c u i) = act π (degree (u i).1) := by
    intro i
    induction i with
    | zero => exact hr
    | succ i ih => exact odd i (even i ih)
  exact ⟨c, fun i => ⟨first i, even i (first i)⟩⟩

end Cocones
