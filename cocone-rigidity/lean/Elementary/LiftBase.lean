/-
Adapted from Bjørn Kjos-Hanssen's tt-auto, RequestProject/TT, files
GenericMeet.lean and Mask.lean. Apache-2.0. See LICENSE and NOTICE.
Modifications for the elementary-time degrees are described below.
-/
module
public import Elementary.Degrees
public import RequestProject.TT.CompareRows

/-!
# Generic meets, cancellation, and a countable Borel cover

Bounded programs are total on every oracle. This gives continuous operators,
so equality persists locally on a residual set. In the mask argument
diagonalise directly against all reductions from a zero oracle.

-/

@[expose] public section

open Filter Topology OAI.TuringRigidity TT
open TT.Rigidity (mask col continuous_mask col_functional mAll mEx mImp mJoin
  hit locally_equal select)
open scoped TT.Rigidity

namespace Elementary.Lifting

/-- Codes here form a countable set. An effective enumeration is unnecessary. -/
abbrev Code := {Φ : Oracle → Oracle // EFun Φ}

scoped instance : Nonempty Code := ⟨⟨id, ef_id⟩⟩

theorem red_of_fun {Φ : Oracle → Oracle} (h : EFun Φ) (A : Oracle) : ERed (Φ A) A :=
  ⟨_, h, rfl⟩

def Meet (a b c : EDegree) : Prop := ∀ d, d ≤ c ↔ d ≤ a ∧ d ≤ b

theorem Meet.unique {a b c d : EDegree} (h : Meet a b c) (k : Meet a b d) : c = d :=
  le_antisymm ((k _).mpr ((h _).mp le_rfl)) ((h _).mpr ((k _).mp le_rfl))

theorem Meet.map {a b c : EDegree} (h : Meet a b c) (π : EDegree ≃o EDegree) :
    Meet (π a) (π b) (π c) := by
  intro d
  obtain ⟨e, rfl⟩ := π.surjective d
  simp only [π.le_iff_le, h e]

theorem map_join {π : EDegree ≃o EDegree} {A B A' B' : Oracle}
    (h : deg A' = π (deg A)) (k : deg B' = π (deg B)) :
    deg (ojoin A' B') = π (deg (ojoin A B)) := by
  rw [deg_join, deg_join, h, k, π.map_sup]

theorem meet_iff (A B C : Oracle) :
    Meet (deg A) (deg B) (deg C) ↔
      (ERed C A ∧ ERed C B) ∧
      ∀ e : Code, ERed (e.val A) B → ERed (e.val A) C := by
  constructor
  · intro h
    exact ⟨(h _).mp le_rfl, fun e he =>
      (h (deg (e.val A))).mpr ⟨red_of_fun e.property A, he⟩⟩
  · rintro ⟨⟨h, k⟩, hmax⟩ d
    obtain ⟨D, rfl⟩ := deg_surjective d
    simp only [deg_le]
    refine ⟨fun l => ⟨l.trans h, l.trans k⟩, ?_⟩
    rintro ⟨⟨Φ, hΦ, rfl⟩, hB⟩
    exact hmax ⟨Φ, hΦ⟩ hB

section Borel

variable {Ω : Type} [MeasurableSpace Ω]

variable {A B C : Ω → Oracle}

theorem mRed (a : Measurable A) (b : Measurable B) :
    MeasurableSet {x | ERed (A x) (B x)} := by
  have he : ∀ x, ERed (A x) (B x) ↔ ∃ e : Code, e.val (B x) = A x := by
    intro x
    exact ⟨fun ⟨Φ, h, k⟩ => ⟨⟨Φ, h⟩, k⟩, fun ⟨e, h⟩ => ⟨_, e.property, h⟩⟩
  simp only [he]
  exact mEx fun e => measurableSet_eq_fun (e.property.continuous.measurable.comp b) a

theorem mEq (a : Measurable A) (b : Measurable B) :
    MeasurableSet {x | deg (A x) = deg (B x)} := by
  simp only [le_antisymm_iff,deg_le]
  exact (mRed a b).inter (mRed b a)

theorem mMeet (a : Measurable A) (b : Measurable B) (c : Measurable C) :
    MeasurableSet {x | Meet (deg (A x)) (deg (B x)) (deg (C x))} := by
  simp only [meet_iff]
  refine ((mRed c a).inter (mRed c b)).inter (mAll fun e => ?_)
  have f := e.property.continuous.measurable.comp a
  exact mImp (mRed f b) (mRed f c)

end Borel

/-- A single Borel operation represents every existing binary meet. -/
theorem selector :
    ∃ m : Oracle × Oracle → Oracle, Measurable m ∧
      ∀ A B c, Meet (deg A) (deg B) c → deg (m (A, B)) = c := by
  obtain ⟨m, hm, hs⟩ := select (fun (e : Code) (p : Oracle × Oracle) => e.val p.1)
    (fun p C => Meet (deg p.1) (deg p.2) (deg C))
    (fun e => e.property.continuous.measurable.comp measurable_fst)
    (fun e => mMeet measurable_fst measurable_snd
      (e.property.continuous.measurable.comp measurable_fst))
  refine ⟨m, hm, fun A B c h => Meet.unique (hs (A, B) ?_) h⟩
  obtain ⟨C, rfl⟩ := deg_surjective c
  obtain ⟨Φ, hΦ, rfl⟩ := deg_le.mp ((h _).mp le_rfl).1
  exact ⟨⟨Φ, hΦ⟩, h⟩

section Category

variable {Ω : Type} [TopologicalSpace Ω]

/-- In every neighbourhood one can replace a free real by a computable real. -/
theorem perturb {f : Oracle → Ω} (hf : Continuous f) {x : Oracle}
    {U : Set Ω} (ho : IsOpen U) (hx : f x ∈ U) :
    ∃ y, f y ∈ U ∧ ∀ X, deg y ≤ deg X := by
  obtain ⟨k, hk⟩ := exists_cyl_subset (ho.preimage hf) (X := x) hx
  exact ⟨prep (pre x k) zzero, hk (mem_Ncyl_pre.mp (prep_mem _ _)), deg_prep _⟩

/-- A common output of two reductions is generically below C if we can perturb
the first input down to C while keeping the second input unchanged. -/
theorem generic_meet {A B C : Ω → Oracle} (ha : Continuous A) (hb : Continuous B)
    (low : ∀ x, ERed (C x) (A x) ∧ ERed (C x) (B x))
    (vary : ∀ x, ∀ U : Set Ω, IsOpen U → x ∈ U →
      ∃ y ∈ U, B y = B x ∧ ERed (A y) (C x)) :
    ∀ᶠ x in residual Ω, Meet (deg (A x)) (deg (B x)) (deg (C x)) := by
  have h : ∀ᶠ x in residual Ω, ∀ e d : Code, e.val (A x) = d.val (B x) →
      ERed (e.val (A x)) (C x) := by
    refine eventually_countable_forall.mpr fun e => eventually_countable_forall.mpr fun d => ?_
    filter_upwards [locally_equal (e.property.continuous.comp ha)
      (d.property.continuous.comp hb)] with x hx he
    obtain ⟨U, ho, hu, hall⟩ := hx he
    obtain ⟨y, hy, hB, hA⟩ := vary x U ho hu
    have hey : e.val (A y) = d.val (B y) := hall y hy
    rw [he, ← hB, ← hey]
    exact (red_of_fun e.property _).trans hA
  filter_upwards [h] with x hx
  refine (meet_iff _ _ _).mpr ⟨low x, ?_⟩
  rintro e ⟨Ψ, hΨ, he⟩
  exact hx e ⟨Ψ, hΨ⟩ he.symm

end Category


theorem generic_cancel (A B : Oracle) :
    ∀ᶠ X in residual Oracle, deg B ≤ deg A ⊔ deg X → deg B ≤ deg A := by
  have h : ∀ᶠ X in residual Oracle, ∀ e : Code, e.val (ojoin A X) = B → deg B ≤ deg A := by
    refine eventually_countable_forall.mpr fun e => ?_
    have hc : Continuous fun X => e.val (ojoin A X) :=
      e.property.continuous.comp (continuous_ojoin.comp (continuous_const.prodMk continuous_id))
    filter_upwards [locally_equal hc (continuous_const (y := B))] with X hX he
    obtain ⟨U, ho, hx, hu⟩ := hX he
    obtain ⟨Y, hy, hY⟩ := perturb continuous_id ho hx
    have he' : e.val (ojoin A Y) = B := hu Y hy
    rw [← he']
    exact (show deg (e.val (ojoin A Y)) ≤ deg (ojoin A Y) from
      red_of_fun e.property _).trans ((join_le _ _ _).mpr ⟨le_rfl, hY A⟩)
  filter_upwards [h] with X hx hle
  rw [← deg_join] at hle
  obtain ⟨f, hf, he⟩ := deg_le.mp hle
  exact hx ⟨f,hf⟩ he

end Elementary.Lifting

namespace Elementary

theorem category_cancel (A X : Oracle) (h : ∃ V : Set Oracle, IsOpen V ∧ V.Nonempty ∧
    ∀ᶠ Y in residual Oracle, Y ∈ V → deg A ≤ deg (TT.ojoin X Y)) : deg A ≤ deg X := by
  obtain ⟨V,ho,hv,hg⟩ := h
  obtain ⟨Y,hy,ha,hc⟩ := hit (hg.and (Lifting.generic_cancel X A)) ho hv
  exact hc (by rw [← deg_join]; exact ha hy)

end Elementary

namespace Elementary.Lifting

def bad (i : ℕ) (e : Code) : Set Oracle :=
  {G | ∃ Y, Y i = false ∧ e.val (mask G Y) = col i G}

/-- The selector ranges over a compact space. Thus even the existential
failure of a single requirement is closed. -/
theorem closed_bad (i : ℕ) (e : Code) : IsClosed (bad i e) := by
  let S := {p : Oracle × Oracle | p.2 i = false ∧ e.val (mask p.1 p.2) = col i p.1}
  have hs : IsClosed S :=
    (isClosed_eq ((continuous_apply i).comp continuous_snd) continuous_const).inter
      (isClosed_eq (e.property.continuous.comp continuous_mask)
        ((col_functional i).continuous.comp continuous_fst))
  have eq : bad i e = Prod.fst '' S := by
    ext G
    exact ⟨fun ⟨Y, h⟩ => ⟨(G, Y), h, rfl⟩, fun ⟨⟨_, Y⟩, h, rfl⟩ => ⟨Y, h⟩⟩
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ hs

theorem finite_le {X : Oracle} (k : ℕ) (h : ∀ n ≥ k, X n = false) (A : Oracle) :
    deg X ≤ deg A := by
  have he : dropF (pre X k).length X = zzero := by
    funext n
    simp only [dropF, length_pre]
    exact h _ (Nat.le_add_left _ _)
  have hp := eq_prep_of_mem (X := X) (τ := pre X k) (mem_Ncyl_pre.mpr (mem_cyl _ _))
  rw [he] at hp
  exact hp.symm ▸ deg_prep _ A

/-- In a prescribed cylinder, column i escapes every reduction from zero.
Masks omitting it have finite support. -/
theorem dense_good (i : ℕ) (e : Code) : Dense (bad i e)ᶜ := by
  rw [dense_iff_inter_open]
  rintro U ho ⟨A, ha⟩
  obtain ⟨k, hk⟩ := exists_cyl_subset ho ha
  obtain ⟨f,_,_,hf⟩ := enum
  let G : Oracle := fun n => if n < k then A n else
    if n.unpair.1 = i then !(f (n.unpair.2 - k) zzero n.unpair.2) else false
  refine ⟨G, hk (fun n hn => ite_eq_left hn), ?_⟩
  rintro ⟨Y, hy, he⟩
  have hc : deg (mask G Y) ≤ deg zzero := by
    apply finite_le k
    intro n hn
    by_cases ht : n.unpair.1 = i <;> simp [mask, G, Nat.not_lt.mpr hn, ht, hy]
  have hr : deg (col i G) ≤ deg zzero := by
    rw [← he]
    exact (show deg (e.val (mask G Y)) ≤ deg (mask G Y) from red_of_fun e.property _).trans hc
  obtain ⟨n,hn⟩ := hf _ _ hr
  have hle : k ≤ Nat.pair i (n+k) := (Nat.le_add_left _ _).trans (Nat.right_le_pair _ _)
  have h := congrFun hn (n+k)
  simp [col, G, Nat.not_lt.mpr hle] at h

/-- Uniform in the selector, including selectors chosen after seeing G. -/
theorem independent_columns :
    ∃ G : Oracle, ∀ Y i, ERed (col i G) (mask G Y) ↔ Y i = true := by
  have hg : ∀ᶠ G in residual Oracle, ∀ i e, G ∉ bad i e :=
    eventually_countable_forall.mpr fun i => eventually_countable_forall.mpr fun e =>
      residual_of_dense_open (closed_bad i e).isOpen_compl (dense_good i e)
  obtain ⟨G, _, hG⟩ := hit hg isOpen_univ Set.univ_nonempty
  refine ⟨G, fun Y i => ⟨?_, ?_⟩⟩
  · rintro ⟨Φ, hΦ, he⟩
    cases hy : Y i with
    | false => exact (hG i ⟨Φ, hΦ⟩ ⟨Y, hy, he⟩).elim
    | true => rfl
  · intro hy
    have h : col i (mask G Y) = col i G := by
      funext n
      simp [col, mask, hy]
    exact h ▸ deg_col i (mask G Y)

/-- Read the set of degrees on a fixed list which lie below W. -/
noncomputable def readBelow (A : ℕ → Oracle) (W : Oracle) : Oracle := by
  classical
  exact fun i => decide (ERed (A i) W)

theorem readBelow_iff (A : ℕ → Oracle) (W : Oracle) (i : ℕ) :
    readBelow A W i = true ↔ deg (A i) ≤ deg W := by
  classical
  simp [readBelow, deg_le]

theorem measurable_readBelow (A : ℕ → Oracle) : Measurable (readBelow A) := by
  refine Measurable.of_eval fun i => measurable_to_bool ?_
  have hs : MeasurableSet {W | ERed (A i) W} := mRed measurable_const measurable_id
  convert hs using 1
  ext W
  exact readBelow_iff A W i

abbrev Family := Code → Oracle → Oracle

/-- For each input at least one Borel candidate gives the correct degree.
No assertion is made here about the complexity of choosing that candidate. -/
structure Covers (π : EDegree ≃o EDegree) (g : Family) : Prop where
  measurable : ∀ e, Measurable (g e)
  guess_image : ∀ X, ∃ e, deg (g e X) = π (deg X)

/-- Pull back the array and the individual column degrees. For every Y of
degree π[X], the pullback of the masked array has a representative W below
B ⊕ X. Reading the pulled-back columns below W recovers Y bit for bit. -/
theorem exists_cover (π : EDegree ≃o EDegree) : ∃ g, Covers π g := by
  obtain ⟨G, hG⟩ := independent_columns
  obtain ⟨B, hB⟩ := deg_surjective (π.symm (deg G))
  choose A hA using fun i => deg_surjective (π.symm (deg (col i G)))
  refine ⟨fun e X => readBelow A (e.val (ojoin B X)), ?_, ?_⟩
  · intro e
    exact (measurable_readBelow A).comp (e.property.continuous.measurable.comp
      (mJoin measurable_const measurable_id))
  · intro X
    obtain ⟨Y, hY⟩ := deg_surjective (π (deg X))
    obtain ⟨W, hW⟩ := deg_surjective (π.symm (deg (mask G Y)))
    have hx : deg X = π.symm (deg Y) := by rw [hY, OrderIso.symm_apply_apply]
    have hw : deg W ≤ deg (ojoin B X) := by
      rw [hW, map_join hB hx, π.symm.le_iff_le]
      rw [deg_join]
      exact deg_mask G Y
    have eq : readBelow A W = Y := by
      funext i
      rw [Bool.eq_iff_iff, readBelow_iff, hA, hW, π.symm.le_iff_le, deg_le, hG]
    obtain ⟨Φ, hΦ, he⟩ := deg_le.mp hw
    refine ⟨⟨Φ, hΦ⟩, ?_⟩
    change deg (readBelow A (Φ (ojoin B X))) = _
    rw [he, eq, hY]

end Elementary.Lifting
