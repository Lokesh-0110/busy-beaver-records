/-
Adapted from Bjørn Kjos-Hanssen's tt-auto, RequestProject/TT, files
TranslatedList.lean, CompareRows.lean, and Rigidity.lean. Apache-2.0. See LICENSE and NOTICE.
Modifications for the elementary-time degrees are described below.
-/
module
public import Elementary.ConeLists

/-!
# Borel representatives for isomorphisms of cones

We compare the two transported lists using the same ambient meet test as
for the full degrees. The meet is taken after adjoining the cone bases.
Switching a single label to zero then recovers the image of the join
of each input with the base degree.
-/

@[expose] public section

open Filter Topology OAI.TuringRigidity TT
open TT.Rigidity (Row Rows Space Label Labels label free_region descend hit
  localize small measurable_small select)
open scoped TT.Rigidity Elementary.Lifting
open Elementary.Lifting (Meet Family ListCode other translate continuous_other open_other
  perturb xor_join TestMeet Tests tests_baire add_zeroO compares mCompares switchRow
  compare_at comparison_iff)

namespace Elementary.Cone

variable {a b : EDegree}

/-- Change only the first real of row i. This works simultaneously across
all labels, without taking an uncountable intersection of comeager sets. -/
theorem generic_translate (π : Set.Ici a ≃o Set.Ici b) (i : ℕ) :
    ∀ᶠ w in residual Space,
      Meet (up π (deg (ojoin (w.1 i).1 (other w i).1)))
        (up π (deg (ojoin (w.1 i).2 (other w i).2))) (up π (deg (label i w))) := by
  have h := (continuous_apply i).comp (continuous_fst (Y := Labels) (X := Rows))
  have k := (continuous_apply i).comp continuous_other
  refine generic_meet π (continuous_ojoin.comp (h.fst.prodMk k.fst))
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

theorem tests_cover {π : Set.Ici a ≃o Set.Ici b} {p : Oracle → Oracle} (hp : ∀ X, deg (p X) = up π (deg X))
    {F : ListCode → Rows → Rows}
    (hf : ∀ᶠ u in residual Rows, ∃ e, ∀ i, Images π (u i) (F e u i)) :
    ∀ᶠ w in residual Space, ∃ e : ListCode × ListCode, Tests p (F e.1) (F e.2) w := by
  have h₁ := (tendsto_residual_of_isOpenMap (continuous_fst (Y := Labels))
    isOpenMap_fst).eventually hf
  have h₂ := (tendsto_residual_of_isOpenMap continuous_other open_other).eventually hf
  filter_upwards [h₁, h₂, eventually_countable_forall.mpr (generic_translate π)] with w hw hv ht
  obtain ⟨e, he⟩ := hw
  obtain ⟨d, hd⟩ := hv
  refine ⟨(e, d), fun i => ?_⟩
  obtain ⟨a, b⟩ := he i
  obtain ⟨c, f⟩ := hd i
  constructor
  · unfold TestMeet
    rw [map_join a c, map_join b f, hp]
    exact ht i
  · intro hz
    have eq : other w i = w.1 i := by simp only [other, hz, translate, add_zeroO]
    rw [eq] at c f
    exact ⟨a.trans c.symm, b.trans f.symm⟩

/-- Choose one pair of candidates on a nonempty open rectangle. -/
theorem fixed_tests {π : Set.Ici a ≃o Set.Ici b} {g : Family} (h : Covers π g)
    {p : Oracle → Oracle} (hp : ∀ X, deg (p X) = up π (deg X)) :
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

/-- A fixed Borel map, row and open set work for **every** X. The exceptional
meager set of lists may depend on X. -/
theorem compare_all {π : Set.Ici a ≃o Set.Ici b} {g : Family} (h : Covers π g)
    {p : Oracle → Oracle} (hp : ∀ X, deg (p X) = up π (deg X)) :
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

theorem measurable_correct {π : Set.Ici a ≃o Set.Ici b} {g : Family} (h : Covers π g)
    {f : Oracle → Oracle} (hf : Measurable f) :
    MeasurableSet {X | deg (f X) = up π (deg X)} := by
  choose p hp using fun X => deg_surjective (up π (deg X))
  obtain ⟨F, hF, j, V, ho, hne, good⟩ := compare_all h (p := p) hp
  let S : Set (Oracle × Rows) := {z | compares F j z.1 z.2 (f z.1)}
  have hs : MeasurableSet S := mCompares hF j measurable_fst measurable_snd
    (hf.comp measurable_fst)
  have eq : {X | deg (f X) = up π (deg X)} = (small S V)ᶜ := by
    ext X
    change deg (f X) = up π (deg X) ↔ _
    rw [← hp X]
    exact comparison_iff ho hne (good X) (f X)
  rw [eq]
  exact (measurable_small hs V ho).compl

theorem Covers.inducedByBorel {π : Set.Ici a ≃o Set.Ici b} {g : Family}
    (h : Covers π g) : ∃ F : Oracle → Oracle, Measurable F ∧ ∀ X, deg (F X) = up π (deg X) := by
  obtain ⟨f, hf, hsel⟩ := select g (fun X Y => deg Y = up π (deg X))
    h.measurable (fun e => measurable_correct h (h.measurable e))
  exact ⟨f, hf, fun X => hsel X (h.guess_image X)⟩

/-- No regularity of the given isomorphism of cones is assumed. -/
theorem borel_lift (e : Set.Ici a ≃o Set.Ici b) :
    ∃ F : Oracle → Oracle, Measurable F ∧ ∀ X, deg (F X) = up e (deg X) := by
  obtain ⟨_, h⟩ := exists_cover e
  exact h.inducedByBorel

/-- Apply this also to the inverse isomorphism for random labelling. Each fibre
lies below a single degree, the image under the inverse after adjoining the base. -/
theorem regular_lift (e : Set.Ici a ≃o Set.Ici b) :
    ∃ I : Oracle → Oracle, Measurable I ∧ (∀ X, deg (I X) = up e (deg X)) ∧
      ∃ C ∈ residual Oracle, ContinuousOn I C ∧
        ∀ Y, {U | U ∈ C ∧ I U = Y}.Countable := by
  obtain ⟨I,hi,he⟩ := borel_lift e
  obtain ⟨C,hg,hd,hc⟩ := (TT.BaireMeasurableFun.of_measurable hi).exists_continuousOn
  refine ⟨I,hi,he,C,mem_residual.mpr ⟨C,Set.Subset.rfl,hg,hd⟩,hc,?_⟩
  intro Y
  obtain ⟨B,hB⟩ := deg_surjective (up e.symm (deg Y))
  obtain ⟨f,_,_,hf⟩ := enum
  apply (Set.countable_range (fun n => f n B)).mono
  rintro U ⟨_,rfl⟩
  exact hf B U (by rw [hB,he,up_symm]; exact le_sup_right)

end Elementary.Cone
