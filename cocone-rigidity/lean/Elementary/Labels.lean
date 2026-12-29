module

public import RequestProject.TT.Cantor
public import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Visible positions and many label candidates

Given a countable-fibre map on a residual set of oracles, select representatives
in distinct subcylinders and split their images at the last branching level.
The input position inspected lies inside those subcylinders.
There is no upper bound assumption on the splitting level in the image.
-/

@[expose] public section

open OAI.TuringRigidity Set Topology Filter
open TT (Ncyl pre)

namespace Elementary

private theorem countable_meagre {S : Set Oracle} (h : S.Countable) : IsMeagre S := by
  have hpt : ∀ X : Oracle, IsMeagre ({X} : Set Oracle) := by
    intro X
    apply IsNowhereDense.isMeagre
    rw [IsNowhereDense, isClosed_singleton.closure_eq]
    apply eq_empty_iff_forall_notMem.mpr
    intro Y hy
    have e : Y = X := mem_singleton_iff.mp (interior_subset hy)
    subst Y
    obtain ⟨k,hk⟩ := TT.exists_cyl_subset isOpen_interior hy
    let Z := Function.update X k (!(X k))
    have hz : Z ∈ TT.cyl X k := fun n hn => Function.update_of_ne hn.ne _ _
    have he : Z = X := mem_singleton_iff.mp (interior_subset (hk hz))
    have hbad := congrFun he k
    simp [Z] at hbad
  simpa using isMeagre_biUnion h (fun X _ => hpt X)

/-- Simultaneously choose a point of C in each of finitely many cylinders,
with different images. -/
private theorem distinct_samples {α : Type} [Finite α]
    {I : Oracle → Oracle} {C : Set Oracle} (hC : C ∈ residual Oracle)
    (hf : ∀ Y, {X | X ∈ C ∧ I X = Y}.Countable)
    (B : α → List Bool) :
    ∃ U : α → Oracle, (∀ a, U a ∈ Ncyl (B a) ∩ C) ∧ Function.Injective (I ∘ U) := by
  classical
  have part (s : Set α) (hs : s.Finite) :
      ∃ U : α → Oracle, (∀ a ∈ s, U a ∈ Ncyl (B a) ∩ C) ∧ s.InjOn (I ∘ U) := by
    induction s,hs using Set.Finite.induction_on with
    | empty => exact ⟨fun _ _ => false,by simp,by simp⟩
    | @insert a s ha hs ih =>
      obtain ⟨U,hU,hI⟩ := ih
      let D := ⋃ d ∈ s, {X | X ∈ C ∧ I X = I (U d)}
      have hd : D.Countable := hs.countable.biUnion (fun d _ => hf _)
      have hres : C ∩ Dᶜ ∈ residual Oracle := inter_mem hC (countable_meagre hd)
      obtain ⟨X,hX,hXC,hXD⟩ := (dense_of_mem_residual hres).inter_open_nonempty
        (Ncyl (B a)) (TT.isOpen_Ncyl _) ⟨_, TT.prep_mem _ (fun _ => false)⟩
      let V := Function.update U a X
      have hVa : V a = X := Function.update_self _ _ _
      have hVs (d) (hd : d ∈ s) : V d = U d :=
        Function.update_of_ne (by rintro rfl; contradiction) _ _
      refine ⟨V,?_,(Set.injOn_insert ha).mpr ⟨?_,?_⟩⟩
      · intro d hd
        rcases mem_insert_iff.mp hd with rfl|hd
        · rw [hVa]
          exact ⟨hX,hXC⟩
        · rw [hVs d hd]
          exact hU d hd
      · intro d hd e he hi
        apply hI hd he
        simpa only [Function.comp_apply,hVs d hd,hVs e he] using hi
      · rintro ⟨d,hd,he⟩
        apply hXD
        refine mem_iUnion.mpr ⟨d,mem_iUnion.mpr ⟨hd,hXC,?_⟩⟩
        simpa only [Function.comp_apply,hVa,hVs d hd] using he.symm
  obtain ⟨U,hU,hI⟩ := part univ finite_univ
  exact ⟨U,fun a => hU a (mem_univ a),injOn_univ.mp hI⟩

/-- A block of d input bits is exposed after the fixed prefix B. -/
private theorem block {I : Oracle → Oracle} {C : Set Oracle} (hC : C ∈ residual Oracle)
    (hf : ∀ Y, {X | X ∈ C ∧ I X = Y}.Countable) (B : List Bool) (d : ℕ) :
    ∃ U : (Fin d → Bool) → Oracle, (∀ a, U a ∈ Ncyl B ∩ C) ∧
      Function.Injective (I ∘ U) ∧
      ∀ a b, a ≠ b → ∃ j < B.length + d, U a j ≠ U b j := by
  obtain ⟨U,hU,hi⟩ := distinct_samples hC hf (fun a : Fin d → Bool => B ++ List.ofFn a)
  have read (a : Fin d → Bool) (r : Fin d) : U a (B.length + r.val) = a r := by
    have h := TT.mem_Ncyl.mp (hU a).1 (B.length + r.val) (by simp)
    rw [h,List.getElem_append_right (by omega),List.getElem_ofFn]
    congr 1
    ext
    simp
  refine ⟨U,fun a => ⟨TT.Ncyl_antitone (List.prefix_append _ _) (hU a).1, (hU a).2⟩,hi,?_⟩
  intro a b hne
  obtain ⟨r,hr⟩ := Function.ne_iff.mp hne
  exact ⟨B.length + r.val,by omega,by rw [read,read]; exact hr⟩

private def trunc (k : ℕ) (X : Oracle) : Fin k → Bool := fun r => X r

private theorem trunc_eq {k : ℕ} {X Y : Oracle} :
    trunc k X = trunc k Y ↔ pre X k = pre Y k := by
  rw [TT.pre_eq_iff]
  exact ⟨fun h i hi => congrFun h ⟨i,hi⟩,fun h => funext fun r => h _ r.isLt⟩

/-- The first level separating all points of a finite sample. -/
private theorem eventually_separated {α : Type} [Finite α] (V : α → Oracle)
    (hV : Function.Injective V) :
    ∃ k, Function.Injective (fun a => trunc k (V a)) := by
  have h : ∀ᶠ k : ℕ in atTop, ∀ a b, trunc k (V a) = trunc k (V b) → a = b := by
    apply eventually_all.mpr
    intro a
    apply eventually_all.mpr
    intro b
    by_cases hab : a = b
    · exact Eventually.of_forall (fun _ _ => hab)
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (hV.ne hab)
    filter_upwards [eventually_gt_atTop j] with k hk heq
    exact (hj (congrFun heq ⟨j,hk⟩)).elim
  obtain ⟨k,hk⟩ := h.exists
  exact ⟨k,fun {a b} => hk a b⟩

/-- Use the penultimate level of the finite prefix tree. One pair of paths
still agrees there. At most two extensions per node are possible. -/
private theorem last_branch {d : ℕ} (V : (Fin (d+1) → Bool) → Oracle)
    (hV : Function.Injective V) :
    ∃ ℓ ≥ d, (∃ a b, a ≠ b ∧ pre (V a) ℓ = pre (V b) ℓ ∧ V a ℓ ≠ V b ℓ) ∧
      ∃ W : Fin (2^d) → (Fin (d+1) → Bool),
        Function.Injective (fun r => pre (V (W r)) ℓ) := by
  classical
  have hex := eventually_separated V hV
  have hmin := Nat.find_spec hex
  have hsmall : ∀ n, n < Nat.find hex →
      ¬ Function.Injective (fun a => trunc n (V a)) := fun _ h => Nat.find_min hex h
  have hle : d+1 ≤ Nat.find hex := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] using
      Fintype.card_le_of_injective _ hmin
  generalize heq : Nat.find hex = m at hsmall hmin hle
  cases m with
  | zero => omega
  | succ ℓ =>
    refine ⟨ℓ, by omega,?_,?_⟩
    · have hn := hsmall ℓ (by omega)
      unfold Function.Injective at hn
      push Not at hn
      obtain ⟨a,b,he,hne⟩ := hn
      refine ⟨a,b,hne,trunc_eq.mp he,?_⟩
      intro hl
      apply hne
      apply hmin
      funext r
      exact Fin.lastCases hl (fun j => congrFun he j) r
    · let f := fun a => trunc ℓ (V a)
      let R := Set.range f
      let g := fun a => (Set.rangeFactorization f a,V a ℓ)
      have hg : Function.Injective g := by
        intro a b hab
        have h1 : f a = f b := congrArg (fun z => z.1.val) hab
        have h2 : V a ℓ = V b ℓ := congrArg Prod.snd hab
        apply hmin
        funext r
        exact Fin.lastCases h2 (fun j => congrFun h1 j) r
      have hc := Fintype.card_le_of_injective g hg
      rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,
        Fintype.card_bool,pow_succ] at hc
      have hcr : Fintype.card (Fin (2^d)) ≤ Fintype.card R := by
        rw [Fintype.card_fin]
        exact Nat.le_of_mul_le_mul_right hc (by decide)
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcr
      choose W hW using (fun r => (e r).property)
      refine ⟨W,?_⟩
      intro i j hij
      apply e.injective
      apply Subtype.ext
      rw [← hW i,← hW j]
      exact trunc_eq.mpr hij


/-- A probe is fixed before the auxiliary coloring is drawn. The distinguished
inputs give an early disagreement. At their output split the family W provides
many different possible labels. -/
structure Probe (I : Oracle → Oracle) (C : Set Oracle) (B : List Bool) (i : ℕ) where
  U : Oracle
  V : Oracle
  j : ℕ
  ℓ : ℕ
  W : Fin (2^(2*i+2)) → Oracle
  memU : U ∈ Ncyl B ∩ C
  memV : V ∈ Ncyl B ∩ C
  visible : j < B.length + (2*i+3)
  different : U j ≠ V j
  level : 2*i+2 ≤ ℓ
  agree : pre (I U) ℓ = pre (I V) ℓ
  split : I U ℓ ≠ I V ℓ
  memW : ∀ r, W r ∈ Ncyl B ∩ C
  distinct : Function.Injective (fun r => pre (I (W r)) ℓ)

/-- Deterministic part of the visible-witness lemma. This improves the
input-position bound by one bit and also covers the case i = 0. -/
theorem probe_exists {I : Oracle → Oracle} {C : Set Oracle} (hC : C ∈ residual Oracle)
    (hf : ∀ Y, {X | X ∈ C ∧ I X = Y}.Countable) (B : List Bool) (i : ℕ) :
    Nonempty (Probe I C B i) := by
  obtain ⟨U,hU,hI,hvis⟩ := block hC hf B (2*i+3)
  obtain ⟨ℓ,hℓ,⟨a,b,hab,he,hne⟩,W,hW⟩ := last_branch (d := 2*i+2) (I ∘ U) hI
  obtain ⟨j,hj,hdiff⟩ := hvis a b hab
  exact ⟨⟨U a,U b,j,ℓ,U ∘ W,hU a,hU b,hj,hdiff,hℓ,he,hne,fun r => hU _,hW⟩⟩

/-- Each prescribed finite observation persists on an open neighbourhood
relative to C. -/
theorem finite_observation {I : Oracle → Oracle} {C : Set Oracle}
    (hc : ContinuousOn I C) {X : Oracle} {B : List Bool} (hx : X ∈ Ncyl B ∩ C)
    (j ℓ : ℕ) : ∃ D : Set Oracle, IsOpen D ∧ X ∈ D ∧
    ∀ Y ∈ D ∩ C, Y ∈ Ncyl B ∧ Y j = X j ∧ pre (I Y) ℓ = pre (I X) ℓ ∧ I Y ℓ = I X ℓ := by
  have h := hc X hx.2 ((TT.isOpen_cyl (I X) (ℓ+1)).mem_nhds
    (show I X ∈ TT.cyl (I X) (ℓ+1) from fun _ _ => rfl))
  obtain ⟨D,hD,hxo,hsub⟩ := mem_nhdsWithin.mp h
  refine ⟨D ∩ Ncyl B ∩ TT.cyl X (j+1), (hD.inter (TT.isOpen_Ncyl _)).inter
    (TT.isOpen_cyl _ _),⟨⟨hxo,hx.1⟩,fun _ _ => rfl⟩,?_⟩
  rintro Y ⟨⟨⟨hyD,hyB⟩,hyj⟩,hyC⟩
  have hEq : I Y ∈ TT.cyl (I X) (ℓ+1) := hsub ⟨hyD,hyC⟩
  exact ⟨hyB,hyj j (by omega),TT.pre_eq_iff.mpr (fun n hn => hEq n (by omega)),
    hEq ℓ (by omega)⟩

end Elementary

