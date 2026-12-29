/-
Adapted from Bjørn Kjos-Hanssen's tt-auto, RequestProject/TT, files
TranslatedList.lean, CompareRows.lean, and Rigidity.lean. Apache-2.0. See LICENSE and NOTICE.
Modifications for the elementary-time degrees are described below.
-/
module
public import Elementary.LiftLists

/-!
# Borel representatives for elementary-time automorphisms
Compare the list with a coordinatewise XOR translate on one open
rectangle, using all labels with their discrete topology. Switching an
unrestricted row to label zero determines an answer at every oracle.
-/

@[expose] public section

open Filter Topology OAI.TuringRigidity TT
open TT.Rigidity (Row Rows Space Label Labels continuous_label label exchange
  exchange_self changeAt free_region descend mJoin mAll mImp hit localize small measurable_small select)
open scoped TT.Rigidity

namespace Elementary.Lifting

def translate (a : Row) (X : Oracle) : Row := (ox a.1 X, ox a.2 X)

theorem cTranslate {Ω : Type} [TopologicalSpace Ω] {a : Ω → Row} {X : Ω → Oracle}
    (ha : Continuous a) (hx : Continuous X) : Continuous fun w => translate (a w) (X w) := by
  exact (continuous_ox ha.fst hx).prodMk (continuous_ox ha.snd hx)

def other (w : Space) : Rows := fun i => translate (w.1 i) (label i w)

theorem continuous_other : Continuous other :=
  continuous_pi fun i => cTranslate ((continuous_apply i).comp continuous_fst) (continuous_label i)

theorem open_other : IsOpenMap other := by
  apply IsOpenMap.of_sections
  intro w
  refine ⟨fun u => (fun i => translate (u i) (label i w), w.2),
    ((continuous_pi fun i => cTranslate (continuous_apply i) continuous_const).prodMk
      continuous_const).continuousAt, ?_, ?_⟩
  · simp only [other, translate, ox_cancel]
  · intro u
    funext i
    simp only [other, translate, label, ox_cancel]

theorem xor_join (A B : Oracle) : deg B ≤ deg (ojoin A (ox A B)) := by
  rw [deg_join]
  have h := deg_ox A (ox A B)
  rwa [ox_left] at h

theorem add_zeroO (A : Oracle) : ox A zzero = A := by
  funext n
  simp [ox, zzero]

def TestMeet (a b : Row) (d : EDegree) : Prop :=
  Meet (deg (ojoin a.1 b.1)) (deg (ojoin a.2 b.2)) d

/-- Change only the first real of row i. This works simultaneously across
all labels, without taking an uncountable intersection of comeager sets. -/
theorem generic_translate (i : ℕ) :
    ∀ᶠ w in residual Space, TestMeet (w.1 i) (other w i) (deg (label i w)) := by
  have h := (continuous_apply i).comp (continuous_fst (Y := Labels) (X := Rows))
  have k := (continuous_apply i).comp continuous_other
  refine generic_meet (continuous_ojoin.comp (h.fst.prodMk k.fst))
    (continuous_ojoin.comp (h.snd.prodMk k.snd)) (fun w => ⟨xor_join _ _, xor_join _ _⟩) ?_
  intro w U ho hw
  let f := fun X : Oracle => (Function.update w.1 i (X, (w.1 i).2), w.2)
  have hf : Continuous f :=
    (continuous_const.update i (continuous_id.prodMk continuous_const)).prodMk continuous_const
  have he : f (w.1 i).1 = w := by simp [f]
  obtain ⟨X, hx, hc⟩ := perturb hf ho (x := (w.1 i).1) (by rwa [he])
  refine ⟨f X, hx, ?_, ?_⟩
  · simp only [f, Function.update_self, other, translate, label]
  · simp only [f, Function.update_self, other, translate, label]
    apply deg_le.mp
    rw [deg_join]
    exact sup_le (hc _) ((deg_ox _ _).trans (sup_le (hc _) le_rfl))

def Same (a b : Row) : Prop := deg a.1 = deg b.1 ∧ deg a.2 = deg b.2

def Tests (p : Oracle → Oracle) (F K : Rows → Rows) (w : Space) : Prop :=
  ∀ i, TestMeet (F w.1 i) (K (other w) i) (deg (p (label i w))) ∧
    (label i w = zzero → Same (F w.1 i) (K (other w) i))

theorem mTestMeet {Ω : Type} [MeasurableSpace Ω] {a b : Ω → Row} {x : Ω → Oracle}
    (ha : Measurable a) (hb : Measurable b) (hx : Measurable x) :
    MeasurableSet {w | TestMeet (a w) (b w) (deg (x w))} :=
  mMeet (mJoin ha.fst hb.fst) (mJoin ha.snd hb.snd) hx

theorem tests_baire (p : Oracle → Oracle) {F K : Rows → Rows} (hf : Measurable F)
    (hk : Measurable K) : BaireMeasurableSet {w | Tests p F K w} := by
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
  exact (mTestMeet ha hb hp.measurable).inter
    (mImp (measurableSet_eq_fun (continuous_label i).measurable measurable_const)
      ((mEq ha.fst hb.fst).inter (mEq ha.snd hb.snd)))

theorem tests_cover {π : EDegree ≃o EDegree} {p : Oracle → Oracle} (hp : ∀ X, deg (p X) = π (deg X))
    {F : ListCode → Rows → Rows}
    (hf : ∀ᶠ u in residual Rows, ∃ e, ∀ i, Images π (u i) (F e u i)) :
    ∀ᶠ w in residual Space, ∃ e : ListCode × ListCode, Tests p (F e.1) (F e.2) w := by
  have h₁ := (tendsto_residual_of_isOpenMap (continuous_fst (Y := Labels))
    isOpenMap_fst).eventually hf
  have h₂ := (tendsto_residual_of_isOpenMap continuous_other open_other).eventually hf
  filter_upwards [h₁, h₂, eventually_countable_forall.mpr generic_translate] with w hw hv ht
  obtain ⟨e, he⟩ := hw
  obtain ⟨d, hd⟩ := hv
  refine ⟨(e, d), fun i => ?_⟩
  obtain ⟨a, b⟩ := he i
  obtain ⟨c, f⟩ := hd i
  constructor
  · unfold TestMeet
    rw [map_join a c, map_join b f, hp]
    exact (ht i).map π
  · intro hz
    have eq : other w i = w.1 i := by simp only [other, hz, translate, add_zeroO]
    rw [eq] at c f
    exact ⟨a.trans c.symm, b.trans f.symm⟩

/-- Choose one pair of candidates on a nonempty open rectangle. -/
theorem fixed_tests {π : EDegree ≃o EDegree} {g : Family} (h : Covers π g)
    {p : Oracle → Oracle} (hp : ∀ X, deg (p X) = π (deg X)) :
    ∃ F K : Rows → Rows, Measurable F ∧ ∃ O : Set Rows, ∃ P : Set Labels,
      IsOpen O ∧ O.Nonempty ∧ IsOpen P ∧ P.Nonempty ∧
      ∀ᶠ w in residual Space, w ∈ O ×ˢ P → Tests p F K w := by
  obtain ⟨F, hm, hf⟩ := generic_list h
  let S := fun e : ListCode × ListCode => {w | Tests p (F e.1) (F e.2) w}
  have hn : ∃ e, ¬ ∀ᶠ w in residual Space, w ∈ Set.univ → w ∉ S e := by
    by_contra hn
    have hall := not_exists_not.mp hn
    obtain ⟨w, _, ⟨e, he⟩, ha⟩ := hit ((tests_cover hp hf).and
      (eventually_countable_forall.mpr hall)) isOpen_univ Set.univ_nonempty
    exact ha e (Set.mem_univ _) he
  obtain ⟨e, he⟩ := hn
  obtain ⟨U, ho, ⟨⟨u, s⟩, hus⟩, _, hg⟩ :=
    localize (tests_baire p (hm e.1) (hm e.2)) isOpen_univ he
  obtain ⟨O, P, hO, hP, hu, hs, sub⟩ := isOpen_prod_iff.mp ho u s hus
  exact ⟨_, _, hm e.1, O, P, hO, ⟨u, hu⟩, hP, ⟨s, hs⟩, hg.mono fun _ hw hmem => hw (sub hmem)⟩

def xorHomeo (X : Oracle) : Oracle ≃ₜ Oracle where
  toFun Y := ox Y X
  invFun Y := ox Y X
  left_inv Y := ox_cancel Y X
  right_inv Y := ox_cancel Y X
  continuous_toFun := continuous_ox continuous_id continuous_const
  continuous_invFun := continuous_ox continuous_id continuous_const

def move (j : ℕ) (X : Oracle) : Rows ≃ₜ Rows :=
  changeAt j ((xorHomeo X).prodCongr (xorHomeo X))

theorem continuous_move (j : ℕ) : Continuous fun z : Oracle × Rows => move j z.1 z.2 :=
  continuous_snd.update j (cTranslate ((continuous_apply j).comp continuous_snd) continuous_fst)

noncomputable def switchRow (j : ℕ) (X : Oracle) : Space ≃ₜ Space :=
  (move j X).prodCongr (changeAt j (exchange X))

theorem switch_spec {j : ℕ} {X : Oracle} {w : Space} (hx : w.2 j = ⟨X⟩) :
    label j (switchRow j X w) = zzero ∧ other (switchRow j X w) = other w := by
  have hz : label j (switchRow j X w) = zzero := by
    change (Function.update w.2 j (exchange X (w.2 j)) j).val = _
    rw [Function.update_self, hx, exchange_self]
  refine ⟨hz, ?_⟩
  funext i
  by_cases h : i = j
  · subst i
    have hj : (switchRow j X w).1 j = translate (w.1 j) X := Function.update_self _ _ _
    have hl : label j w = X := congrArg Label.val hx
    simp only [other, hz, hj, hl, translate, add_zeroO]
  · have ha : (switchRow j X w).1 i = w.1 i := Function.update_of_ne h _ _
    have hb : (switchRow j X w).2 i = w.2 i := Function.update_of_ne h _ _
    simp only [other, label, ha, hb]

def compares (F : Rows → Rows) (j : ℕ) (X : Oracle) (u : Rows) (Y : Oracle) : Prop :=
  TestMeet (F u j) (F (move j X u) j) (deg Y)

theorem mCompares {Ω : Type} [MeasurableSpace Ω] {F : Rows → Rows} (hf : Measurable F)
    (j : ℕ) {x y : Ω → Oracle} {u : Ω → Rows}
    (hx : Measurable x) (hu : Measurable u) (hy : Measurable y) :
    MeasurableSet {w | compares F j (x w) (u w) (y w)} := by
  have h : Measurable fun w => move j (x w) (u w) := by
    simpa only [Function.comp_def] using (continuous_move j).measurable.comp (hx.prodMk hu)
  exact mTestMeet (a := fun w => F (u w) j) (b := fun w => F (move j (x w) (u w)) j)
    ((measurable_pi_apply j).comp (hf.comp hu))
    ((measurable_pi_apply j).comp (hf.comp h)) hy

theorem compare_at {p : Oracle → Oracle} {F K : Rows → Rows} {w : Space}
    {X : Oracle} {j : ℕ} (hx : w.2 j = ⟨X⟩)
    (h : Tests p F K w) (h' : Tests p F K (switchRow j X w)) :
    compares F j X w.1 (p X) := by
  obtain ⟨hz, he⟩ := switch_spec hx
  have h₁ := (h j).1
  have h₂ := (h' j).2 hz
  rw [he] at h₂
  have hl : label j w = X := congrArg Label.val hx
  rw [hl] at h₁
  unfold compares TestMeet
  have eq : (switchRow j X w).1 = move j X w.1 := rfl
  rw [eq] at h₂
  have j₁ := map_join (π := OrderIso.refl EDegree)
    (A := (F w.1 j).1) (A' := (F w.1 j).1) rfl h₂.1
  have j₂ := map_join (π := OrderIso.refl EDegree)
    (A := (F w.1 j).2) (A' := (F w.1 j).2) rfl h₂.2
  rw [j₁, j₂]
  exact h₁

/-- A fixed Borel map, row and open set work for **every** X. The exceptional
meager set of lists may depend on X. -/
theorem compare_all {π : EDegree ≃o EDegree} {g : Family} (h : Covers π g)
    {p : Oracle → Oracle} (hp : ∀ X, deg (p X) = π (deg X)) :
    ∃ F : Rows → Rows, Measurable F ∧ ∃ j, ∃ V : Set Rows, IsOpen V ∧ V.Nonempty ∧
      ∀ X, ∀ᶠ u in residual Rows, u ∈ V → compares F j X u (p X) := by
  obtain ⟨F, K, hf, O, P, ho, ho', hp₁, hp₂, ht⟩ := fixed_tests h hp
  obtain ⟨V, hv, hv', vo, m, hm⟩ := free_region ho ho'
  obtain ⟨Q, hq, ⟨s, hs⟩, qp, n, hn⟩ := free_region hp₁ hp₂
  let j := max m n
  refine ⟨F, hf, j, V, hv, hv', fun X => ?_⟩
  let R : Set Labels := Q ∩ {t | t j = ⟨X⟩}
  have hr : IsOpen R := hq.inter
    ((isOpen_discrete ({Label.mk X} : Set Label)).preimage (continuous_apply (A := fun _ : ℕ => Label) j))
  have hr' : R.Nonempty := ⟨_, hn j (le_max_right _ _) s hs ⟨X⟩, Function.update_self _ _ _⟩
  refine descend hv hr hr' (s := {u | compares F j X u (p X)})
    (mCompares hf j measurable_const measurable_id measurable_const) ?_
  have hs' := (tendsto_residual_of_isOpenMap (switchRow j X).continuous
    (switchRow j X).isOpenMap).eventually ht
  filter_upwards [ht, hs'] with w hw hw' hmem
  have hvw := hmem.1
  obtain ⟨hqw, hx⟩ := hmem.2
  exact compare_at hx (hw ⟨vo hvw, qp hqw⟩) (hw'
    ⟨vo (hm j (le_max_left _ _) w.1 hvw _), qp (hn j (le_max_right _ _) w.2 hqw _)⟩)

/-- A candidate has the right degree exactly when its comparison test
succeeds on a nonmeager set of lists in V. -/
theorem comparison_iff {F : Rows → Rows} {j : ℕ} {V : Set Rows}
    (ho : IsOpen V) (hne : V.Nonempty) {X Z : Oracle}
    (h : ∀ᶠ u in residual Rows, u ∈ V → compares F j X u Z) (Y : Oracle) :
    deg Y = deg Z ↔ ¬ ∀ᶠ u in residual Rows, u ∈ V → ¬ compares F j X u Y := by
  constructor
  · intro he hn
    obtain ⟨u, hu, h₁, h₂⟩ := hit (h.and hn) ho hne
    apply h₂ hu
    unfold compares
    rw [he]
    exact h₁ hu
  · intro hn
    by_contra he
    apply hn
    filter_upwards [h] with u hu hv hy
    exact he (Meet.unique hy (hu hv))

theorem measurable_correct {π : EDegree ≃o EDegree} {g : Family} (h : Covers π g)
    {f : Oracle → Oracle} (hf : Measurable f) :
    MeasurableSet {X | deg (f X) = π (deg X)} := by
  choose p hp using fun X => deg_surjective (π (deg X))
  obtain ⟨F, hF, j, V, ho, hne, good⟩ := compare_all h (p := p) hp
  let S : Set (Oracle × Rows) := {z | compares F j z.1 z.2 (f z.1)}
  have hs : MeasurableSet S := mCompares hF j measurable_fst measurable_snd
    (hf.comp measurable_fst)
  have eq : {X | deg (f X) = π (deg X)} = (small S V)ᶜ := by
    ext X
    change deg (f X) = π (deg X) ↔ _
    rw [← hp X]
    exact comparison_iff ho hne (good X) (f X)
  rw [eq]
  exact (measurable_small hs V ho).compl

theorem Covers.inducedByBorel {π : EDegree ≃o EDegree} {g : Family}
    (h : Covers π g) : ∃ F : Oracle → Oracle, Measurable F ∧ ∀ X, deg (F X) = π (deg X) := by
  obtain ⟨f, hf, hsel⟩ := select g (fun X Y => deg Y = π (deg X))
    h.measurable (fun e => measurable_correct h (h.measurable e))
  exact ⟨f, hf, fun X => hsel X (h.guess_image X)⟩

end Elementary.Lifting

namespace Elementary

/-- No regularity of the given automorphism is assumed. -/
theorem borel_lift (e : EDegree ≃o EDegree) :
    ∃ F : Oracle → Oracle, Measurable F ∧ ∀ X, deg (F X) = e (deg X) := by
  obtain ⟨_, h⟩ := Lifting.exists_cover e
  exact h.inducedByBorel

/-- An inverse lift can be used in the random labelling theorem. -/
theorem regular_lift (e : EDegree ≃o EDegree) :
    ∃ I : Oracle → Oracle, Measurable I ∧ (∀ X, deg (I X) = e (deg X)) ∧
      ∃ C ∈ residual Oracle, ContinuousOn I C ∧
        ∀ Y, {U | U ∈ C ∧ I U = Y}.Countable := by
  obtain ⟨I,hi,he⟩ := borel_lift e
  obtain ⟨C,hg,hd,hc⟩ := (TT.BaireMeasurableFun.of_measurable hi).exists_continuousOn
  refine ⟨I,hi,he,C,mem_residual.mpr ⟨C,Set.Subset.rfl,hg,hd⟩,hc,?_⟩
  intro Y
  obtain ⟨B,hB⟩ := deg_surjective (e.symm (deg Y))
  obtain ⟨f,_,_,hf⟩ := enum
  apply (Set.countable_range (fun n => f n B)).mono
  rintro U ⟨_,rfl⟩
  exact hf B U (by rw [hB,he,e.symm_apply_apply])

end Elementary
