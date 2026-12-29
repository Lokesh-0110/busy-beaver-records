/-
Adapted from Bjørn Kjos-Hanssen's RequestProject/TT/TranslatedList.lean,
Apache-2.0. See LICENSE and NOTICE.
Modified to test only the labels admitted in the source cocone.
-/
module

public import Cocones.Lists
public import RequestProject.TT.TranslatedList

/-!
# Comparing lists with labels in a cocone

A label need not be admitted. The meet computation is required only on
admitted labels. The labels have the discrete topology, so an arbitrary
choice of representatives for their images suffices for the Baire argument.
-/

@[expose] public section

open Filter Topology OAI.TuringRigidity TT
open TT.Rigidity (Row Rows Label Labels Space translate cTranslate label continuous_label other
  continuous_other open_other add_zeroO mAll mImp hit localize)
open scoped TT.Rigidity

namespace Cocones

def TestMeet (r s : Row) (d : Degree) : Prop :=
  Meet (degree (ojoin r.1 s.1)) (degree (ojoin r.2 s.2)) d

theorem mTestMeet {Ω : Type} [MeasurableSpace Ω] {a b : Ω → Row} {x : Ω → Oracle}
    (ha : Measurable a) (hb : Measurable b) (hx : Measurable x) :
    MeasurableSet {w | TestMeet (a w) (b w) (degree (x w))} :=
  mMeet (mJoin ha.fst hb.fst) (mJoin ha.snd hb.snd) hx

theorem translated_join_degree (X Y : Oracle) :
    degree (ojoin Y (zaddO Y X)) = degree (ojoin X Y) := by
  apply (degree_eq_iff _ _).mpr
  exact ⟨(ojoin_ttReducible (ttReducible_ojoin_right _ _) (red_zaddO_ojoin _ _)).reduces,
    (ojoin_ttReducible (red_of_zaddO _ _) (ttReducible_ojoin_left _ _)).reduces⟩

/-- The meet can be transported if both joins have survived. -/
def GoodRow (a : Deletion) (X : Oracle) (r : Row) : Prop :=
  degree X ∈ kept a →
    TestMeet r (translate r X) (degree X) ∧
    degree (ojoin r.1 (zaddO r.1 X)) ∈ kept a ∧
    degree (ojoin r.2 (zaddO r.2 X)) ∈ kept a

theorem good_row (a : Deletion) (X : Oracle) :
    ∀ᶠ r in residual Row, GoodRow a X r := by
  by_cases hx : degree X ∈ kept a
  · have h := avoid hx
    filter_upwards [generic_meet X,
      (tendsto_residual_of_isOpenMap continuous_fst isOpenMap_fst).eventually h,
      (tendsto_residual_of_isOpenMap continuous_snd isOpenMap_snd).eventually h]
        with r hm h₁ h₂ _
    simp only [TestMeet, translate, translated_join_degree]
    exact ⟨hm, h₁, h₂⟩
  · exact Eventually.of_forall fun _ h => (hx h).elim

/-- Pass from individually generic rows to the entire product. Labels
form the first factor, so only rows require a countable basis. -/
theorem good_labeled_row (a : Deletion) :
    ∀ᶠ p : Label × Row in residual (Label × Row), GoodRow a p.1.val p.2 := by
  let _ := borel (Label × Row)
  let _ : BorelSpace (Label × Row) := ⟨rfl⟩
  refine residual_sections (P := fun (l : Label) (r : Row) => GoodRow a l.val r) ?_
    (Eventually.of_forall fun l => good_row a l.val)
  have hx : Continuous fun p : Label × Row => p.1.val :=
    (continuous_of_discreteTopology (f := Label.val)).comp continuous_fst
  have hr : Continuous fun p : Label × Row => p.2 := continuous_snd
  have hs := cTranslate hr hx
  exact mImp (lists_mAdmitted a hx.measurable)
    ((mTestMeet hr.measurable hs.measurable hx.measurable).inter
      ((lists_mAdmitted a (mJoin hr.fst.measurable hs.fst.measurable)).inter
        (lists_mAdmitted a (mJoin hr.snd.measurable hs.snd.measurable))))

theorem generic_translate (a : Deletion) (i : ℕ) :
    ∀ᶠ w in residual Space, GoodRow a (label i w) (w.1 i) := by
  have hc : Continuous fun w : Space => (w.2 i, w.1 i) :=
    ((continuous_apply i).comp continuous_snd).prodMk ((continuous_apply i).comp continuous_fst)
  have ho : IsOpenMap fun w : Space => (w.2 i, w.1 i) :=
    ((isOpenMap_eval i).prodMap (isOpenMap_eval i)).comp (Homeomorph.prodComm Rows Labels).isOpenMap
  exact (tendsto_residual_of_isOpenMap hc ho).eventually (good_labeled_row a)

def Same (a b : Row) : Prop := degree a.1 = degree b.1 ∧ degree a.2 = degree b.2

def Tests (a : Deletion) (p : Oracle → Oracle) (F K : Rows → Rows) (w : Space) : Prop :=
  ∀ i, (degree (label i w) ∈ kept a → TestMeet (F w.1 i) (K (other w) i) (degree (p (label i w)))) ∧
    (label i w = zzero → Same (F w.1 i) (K (other w) i))

theorem tests_baire (a : Deletion) (p : Oracle → Oracle) {F K : Rows → Rows} (hf : Measurable F)
    (hk : Measurable K) : BaireMeasurableSet {w | Tests a p F K w} := by
  let _ := borel Space
  let _ : BorelSpace Space := ⟨rfl⟩
  apply MeasurableSet.baireMeasurableSet
  unfold Tests
  apply mAll
  intro i
  have ha := (measurable_pi_apply i).comp (hf.comp (continuous_fst (Y := Labels)).measurable)
  have hb := (measurable_pi_apply i).comp (hk.comp continuous_other.measurable)
  have hp : Continuous fun w => p (label i w) :=
    (continuous_of_discreteTopology (f := fun a : Label => p a.val)).comp
      ((continuous_apply i).comp continuous_snd)
  exact (mImp (lists_mAdmitted a (continuous_label i).measurable)
    (mTestMeet ha hb hp.measurable)).inter
    (mImp (measurableSet_eq_fun (continuous_label i).measurable measurable_const)
      ((mEq ha.fst hb.fst).inter (mEq ha.snd hb.snd)))

variable {a b : Deletion} {π : kept a ≃o kept b}

theorem tests_cover {p : Oracle → Oracle} (hp : ∀ X, degree X ∈ kept a → degree (p X) = act π (degree X))
    {F : ListCode → Rows → Rows}
    (hf : ∀ᶠ u in residual Rows, ∃ e, ∀ i, Images π (u i) (F e u i)) :
    ∀ᶠ w in residual Space, ∃ e : ListCode × ListCode, Tests a p (F e.1) (F e.2) w := by
  have h₁ := (tendsto_residual_of_isOpenMap (continuous_fst (Y := Labels))
    isOpenMap_fst).eventually hf
  have h₂ := (tendsto_residual_of_isOpenMap continuous_other open_other).eventually hf
  filter_upwards [h₁, h₂, eventually_countable_forall.mpr (generic_translate a)] with w hw hv ht
  obtain ⟨e, he⟩ := hw
  obtain ⟨d, hd⟩ := hv
  refine ⟨(e, d), fun i => ?_⟩
  obtain ⟨r, s⟩ := he i
  obtain ⟨c, f⟩ := hd i
  constructor
  · intro hx
    obtain ⟨hm, hj, hk⟩ := ht i hx
    change degree (ojoin (w.1 i).1 (other w i).1) ∈ kept a at hj
    change degree (ojoin (w.1 i).2 (other w i).2) ∈ kept a at hk
    change TestMeet (w.1 i) (other w i) (degree (label i w)) at hm
    have hmap := hm.map π hj hk
    rw [degree_ojoin] at hj hk
    rw [degree_ojoin, degree_ojoin, act_join π hj, act_join π hk] at hmap
    unfold TestMeet
    rw [degree_ojoin, degree_ojoin, r, c, s, f, hp _ hx]
    exact hmap
  · intro hz
    have eq : other w i = w.1 i := by simp only [other, hz, translate, add_zeroO]
    rw [eq] at c f
    exact ⟨r.trans c.symm, s.trans f.symm⟩

/-- Choose one pair of candidates on a nonempty open rectangle. -/
theorem fixed_tests {g : Family} (ha : (⊥ : Degree) ∈ kept a) (h : Covers π g)
    {p : Oracle → Oracle} (hp : ∀ X, degree X ∈ kept a → degree (p X) = act π (degree X)) :
    ∃ F K : Rows → Rows, Measurable F ∧ ∃ O : Set Rows, ∃ P : Set Labels,
      IsOpen O ∧ O.Nonempty ∧ IsOpen P ∧ P.Nonempty ∧
      ∀ᶠ w in residual Space, w ∈ O ×ˢ P → Tests a p F K w := by
  obtain ⟨F, hm, hf⟩ := generic_list ha h
  let S := fun e : ListCode × ListCode => {w | Tests a p (F e.1) (F e.2) w}
  have hn : ∃ e, ¬ ∀ᶠ w in residual Space, w ∈ Set.univ → w ∉ S e := by
    by_contra hn
    have hall := not_exists_not.mp hn
    obtain ⟨w, _, ⟨e, he⟩, ha⟩ := hit ((tests_cover hp hf).and
      (eventually_countable_forall.mpr hall)) isOpen_univ Set.univ_nonempty
    exact ha e (Set.mem_univ _) he
  obtain ⟨e, he⟩ := hn
  obtain ⟨U, ho, ⟨⟨u, s⟩, hus⟩, _, hg⟩ :=
    localize (tests_baire a p (hm e.1) (hm e.2)) isOpen_univ he
  obtain ⟨O, P, hO, hP, hu, hs, sub⟩ := isOpen_prod_iff.mp ho u s hus
  exact ⟨_, _, hm e.1, O, P, hO, ⟨u, hu⟩, hP, ⟨s, hs⟩, hg.mono fun _ hw hmem => hw (sub hmem)⟩

end Cocones
