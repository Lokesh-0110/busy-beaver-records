/-
Adapted from Bjørn Kjos-Hanssen's tt-auto, RequestProject/TT,
Mask.lean. Apache-2.0. See LICENSE and NOTICE.
The omitted-column argument here is relative to an arbitrary cone base.
-/
module
public import Elementary.ConeBase

/-!
# A Borel candidate cover for an isomorphism of upper cones

Build a single array whose columns are independent over the target base.
After pulling back the array, the order test for a column recovers a bit
of the target real, even though the isomorphism sees only joins with the base.
-/
@[expose] public section
open Filter Topology OAI.TuringRigidity TT
open TT.Rigidity (mask col continuous_mask col_functional mJoin hit)
open scoped TT.Rigidity

namespace Elementary.Cone
open Lifting (Code red_of_fun finite_le readBelow measurable_readBelow readBelow_iff)

def bad (D : Oracle) (i : ℕ) (e : Code) : Set Oracle :=
  {G | ∃ Y, Y i = false ∧ e.val (ojoin D (mask G Y)) = col i G}

/-- The selectors range over a compact space. -/
theorem closed_bad (D : Oracle) (i : ℕ) (e : Code) : IsClosed (bad D i e) := by
  let S := {p : Oracle × Oracle |
    p.2 i = false ∧ e.val (ojoin D (mask p.1 p.2)) = col i p.1}
  have hs : IsClosed S :=
    (isClosed_eq ((continuous_apply i).comp continuous_snd) continuous_const).inter
      (isClosed_eq (e.property.continuous.comp
        (continuous_ojoin.comp (continuous_const.prodMk continuous_mask)))
        ((col_functional i).continuous.comp continuous_fst))
  have eq : bad D i e = Prod.fst '' S := by
    ext G
    exact ⟨fun ⟨Y, h⟩ => ⟨(G, Y), h, rfl⟩, fun ⟨⟨_, Y⟩, h, rfl⟩ => ⟨Y, h⟩⟩
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ hs

/-- Extend any finite prefix by putting a diagonal against all reductions
from D into column i. Every mask omitting i then has finite support. -/
theorem dense_good (D : Oracle) (i : ℕ) (e : Code) : Dense (bad D i e)ᶜ := by
  rw [dense_iff_inter_open]
  rintro U ho ⟨A, ha⟩
  obtain ⟨k, hk⟩ := exists_cyl_subset ho ha
  obtain ⟨f,_,_,hf⟩ := enum
  let G : Oracle := fun n => if n < k then A n else
    if n.unpair.1 = i then !(f (n.unpair.2 - k) D n.unpair.2) else false
  refine ⟨G, hk (fun n hn => ite_eq_left hn), ?_⟩
  rintro ⟨Y, hy, he⟩
  have hc : deg (mask G Y) ≤ deg D := by
    apply finite_le k
    intro n hn
    by_cases ht : n.unpair.1 = i <;> simp [mask, G, Nat.not_lt.mpr hn, ht, hy]
  have hr : deg (col i G) ≤ deg D := by
    rw [← he]
    exact (show deg (e.val (ojoin D (mask G Y))) ≤ deg (ojoin D (mask G Y))
      from red_of_fun e.property _).trans ((join_le _ _ _).mpr ⟨le_rfl, hc⟩)
  obtain ⟨n,hn⟩ := hf _ _ hr
  have hle : k ≤ Nat.pair i (n+k) := (Nat.le_add_left _ _).trans (Nat.right_le_pair _ _)
  have h := congrFun hn (n+k)
  simp [col, G, Nat.not_lt.mpr hle] at h

/-- The same array works for every mask, even one chosen using the array. -/
theorem independent_columns (D : Oracle) :
    ∃ G : Oracle, ∀ Y i, ERed (col i G) (ojoin D (mask G Y)) ↔ Y i = true := by
  have hg : ∀ᶠ G in residual Oracle, ∀ i e, G ∉ bad D i e :=
    eventually_countable_forall.mpr fun i => eventually_countable_forall.mpr fun e =>
      residual_of_dense_open (closed_bad D i e).isOpen_compl (dense_good D i e)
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
    rw [← deg_le, deg_join, ← h]
    exact (deg_col i (mask G Y)).trans le_sup_right

variable {a b : EDegree}

structure Covers (π : Set.Ici a ≃o Set.Ici b) (g : Lifting.Family) : Prop where
  measurable : ∀ e, Measurable (g e)
  guess_image : ∀ X, ∃ e, deg (g e X) = up π (deg X)

/-- The pullback of a masked array lies below the join of the input with
the pullback of the full array. Reading the columns below it recovers Y. -/
theorem exists_cover (π : Set.Ici a ≃o Set.Ici b) : ∃ g, Covers π g := by
  obtain ⟨D, hD⟩ := deg_surjective b
  obtain ⟨G, hG⟩ := independent_columns D
  obtain ⟨B, hB⟩ := deg_surjective (up π.symm (deg G))
  choose A hA using fun i => deg_surjective (up π.symm (deg (col i G)))
  refine ⟨fun e X => readBelow A (e.val (ojoin B X)), ?_, ?_⟩
  · intro e
    exact (measurable_readBelow A).comp (e.property.continuous.measurable.comp
      (mJoin measurable_const measurable_id))
  · intro X
    obtain ⟨Y, hY⟩ := deg_surjective (up π (deg X))
    obtain ⟨W, hW⟩ := deg_surjective (up π.symm (deg (mask G Y)))
    have hw : deg W ≤ deg (ojoin B X) := by
      rw [hW, deg_join, hB]
      apply (up_mono π.symm (deg_mask G Y)).trans
      rw [up_sup, hY, up_symm, ← sup_assoc, sup_eq_left.mpr (base_le π.symm (deg G))]
    have eq : readBelow A W = Y := by
      funext i
      rw [Bool.eq_iff_iff, readBelow_iff, hA, hW, up_le_iff, ← hD, ← deg_join, deg_le, hG]
    obtain ⟨Φ, hΦ, he⟩ := deg_le.mp hw
    refine ⟨⟨Φ, hΦ⟩, ?_⟩
    change deg (readBelow A (Φ (ojoin B X))) = _
    rw [he, eq, hY]

end Elementary.Cone
