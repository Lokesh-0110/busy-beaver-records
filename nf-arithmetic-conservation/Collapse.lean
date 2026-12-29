import Calibration
import Bridge

/-!
Collapse the finite towers without a saturation assumption. All the witnesses
below are chosen as functions of the displayed parameters and levels. Thus
every choice has finite coordinate dependence, as required by Sections.
-/
open Filter ConNF.NF
noncomputable section
namespace NFTransfer
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedSectionVars false

theorem ev_iff {J : Type} {u : Ultrafilter J} {p q : J → Prop} :
    (∀ᶠ z in u, p z ↔ q z) ↔ ((∀ᶠ z in u, p z) ↔ ∀ᶠ z in u, q z) := by
  simp only [iff_iff_implies_and_implies, eventually_and, Ultrafilter.eventually_imp]

namespace Bundle
variable (B : Bundle)
abbrev D : System where
  J := B.J
  u := B.u
  W := fun j => (B.H j).W
  default := fun j => (B.H j).emp
  O := fun j i x => (B.T j).flat.Ob x (B.l j i)
  R := fun j i k z x => (B.T j).flat.El z x ((B.H j).op (B.l j k) (B.l j i))
abbrev F (z : B.D.Z) := (B.T z.2).flat
abbrev L (z : B.D.Z) (i : ℤ) := B.l z.2 (z.1 i)
abbrev V := B.D.Obj
abbrev v (z : B.D.Z) (i : ℤ) (x : B.V) := B.D.val x i z

theorem lt (i : ℤ) : ∀ᶠ z in B.D.U, (B.F z).Lt (B.L z i) (B.L z (i+1)) := by
  change ∀ᶠ s : Seq in shifts, ∀ᶠ j : B.J in B.u,
    (B.T j).flat.Lt (B.l j (s i)) (B.l j (s (i+1)))
  exact ((Classical.choose_spec exists_shift_ultrafilter).1 i (i+1) (by omega)).mono
    fun _ h => B.grow _ _ h

theorem obj_ne : Nonempty B.V := by
  obtain ⟨x,_⟩ := B.D.witness 0 (fun _ _ => True)
    (Eventually.of_forall fun _ _ => rfl) ((B.lt 0).mono fun z h => by
      obtain ⟨x,hx⟩ := (B.T z.2).flat_ax.ne _ h.lv
      exact ⟨x,hx,trivial⟩)
  exact ⟨x⟩

theorem ext (x y : B.V) (h : ∀ t, B.D.mem t x ↔ B.D.mem t y) : x = y := by
  have H : ∀ᶠ z in B.D.U, ∀ t, B.D.ob 0 z t →
      (B.D.rel 0 z t (B.v z 1 x) ↔ B.D.rel 0 z t (B.v z 1 y)) := by
    apply (B.D.testing 0 _ ?_).mpr
    · intro t
      have hxy := ((B.D.mem_iff t x 0).trans (h t)).trans (B.D.mem_iff t y 0).symm
      exact ev_iff.mpr hxy
    · unfold Local
      filter_upwards [atCoord 0,atCoord 1,B.D.loc x 1,B.D.loc y 1] with p a b c d j
      simp only [System.rel,v,Int.reduceAdd,a,b,c j,d j]
  apply (B.D.eq x y 1).mp
  filter_upwards [H,B.lt 0,B.D.ok x 1,B.D.ok y 1] with z he hl hx hy
  exact (B.T z.2).flat_ax.ext _ _ _ _ hl hx hy he

theorem up_ex (x y : B.V) :
    ∃ p, ∀ t, B.D.mem t p ↔ t = x ∨ t = y := by
  obtain ⟨p,hp⟩ := B.D.witness 1
    (fun z p => ∀ t, B.D.ob 0 z t → (B.D.rel 0 z t p ↔ t = B.v z 0 x ∨ t = B.v z 0 y))
    (by
      unfold Local
      filter_upwards [atCoord 0,atCoord 1,B.D.loc x 0,B.D.loc y 0] with q a b c d j
      simp only [System.ob,System.rel,v,Int.reduceAdd,a,b,c j,d j])
    (by
      filter_upwards [B.lt 0,B.D.ok x 0,B.D.ok y 0] with z h hx hy
      exact (B.T z.2).flat_ax.up _ _ _ _ h hx hy)
  refine ⟨p,fun t => ?_⟩
  rw [← B.D.mem_iff t p 0,← B.D.eq t x 0,← B.D.eq t y 0,← Ultrafilter.eventually_or]
  exact eventually_congr ((hp.and (B.D.ok t 0)).mono fun _ h => h.1 _ h.2)

def data : NFData B.V where
  mem := B.D.mem
  sing := fun x => (B.up_ex x x).choose
  up := fun x y => (B.up_ex x y).choose

theorem up (x y t : B.V) : B.D.mem t (B.data.up x y) ↔ t = x ∨ t = y :=
  (B.up_ex x y).choose_spec t
theorem sing (x t : B.V) : B.D.mem t (B.data.sing x) ↔ t = x :=
  (B.up x x t).trans (by simp)

theorem up_at (i : ℤ) (x y : B.V) : ∀ᶠ z in B.D.U,
    (B.F z).IsUp (B.L z (i+1)) (B.L z i) (B.v z i x) (B.v z i y) (B.v z (i+1) (B.data.up x y)) := by
  refine (B.D.ok (B.data.up x y) (i+1)).and ?_
  refine (B.D.testing i (fun z t => B.D.rel i z t (B.v z (i+1) (B.data.up x y)) ↔
    t = B.v z i x ∨ t = B.v z i y) ?_).mpr ?_
  · unfold Local
    filter_upwards [atCoord i, atCoord (i+1),B.D.loc x i,B.D.loc y i,
      B.D.loc (B.data.up x y) (i+1)] with p a b c d e j
    simp only [System.rel,v,a,b,c j,d j,e j]
  intro t
  apply ev_iff.mpr
  rw [Ultrafilter.eventually_or]
  exact (B.D.mem_iff t _ i).trans ((B.up x y t).trans
    (or_congr (B.D.eq t x i).symm (B.D.eq t y i).symm))

theorem sg_at (i : ℤ) (x : B.V) : ∀ᶠ z in B.D.U,
    (B.F z).IsSg (B.L z (i+1)) (B.L z i) (B.v z i x) (B.v z (i+1) (B.data.sing x)) :=
  (B.up_at i x x).mono fun _ h => ⟨h.1,fun t ht => (h.2 t ht).trans (by simp)⟩

theorem op_at (i : ℤ) (x y : B.V) : ∀ᶠ z in B.D.U,
    (B.F z).IsOp (B.L z (i+1+1)) (B.L z (i+1)) (B.L z i) (B.v z i x) (B.v z i y)
      (B.v z (i+1+1) (B.data.op x y)) := by
  filter_upwards [B.sg_at i x,B.up_at i x y,B.up_at (i+1) (B.data.sing x) (B.data.up x y)]
    with z hs hu ho
  exact ⟨_,_,hs,hu,ho⟩


theorem inter_w (x y : B.V) :
    ∃ w : B.V, ∀ᶠ z in B.D.U, ∀ wz, (B.F z).Ob wz (B.L z 0) →
        ((B.F z).El wz (B.v z 1 w) ((B.H z.2).op (B.L z 1) (B.L z 0)) ↔
        (B.F z).El wz (B.v z 1 x) ((B.H z.2).op (B.L z 1) (B.L z 0)) ∧
        (B.F z).El wz (B.v z 1 y) ((B.H z.2).op (B.L z 1) (B.L z 0))) := by
  apply B.D.witness 1 (fun z w => ∀ wz, (B.F z).Ob wz (B.L z 0) →
        ((B.F z).El wz w ((B.H z.2).op (B.L z 1) (B.L z 0)) ↔
        (B.F z).El wz (B.v z 1 x) ((B.H z.2).op (B.L z 1) (B.L z 0)) ∧
        (B.F z).El wz (B.v z 1 y) ((B.H z.2).op (B.L z 1) (B.L z 0))))
  · unfold Local
    filter_upwards [atCoord 0, atCoord 1, B.D.loc x 1, B.D.loc y 1] with p e0 e1 e2 e3 j
    simp only [L, F, v, e0, e1, e2 j, e3 j]
  filter_upwards [B.lt 0, B.D.ok x 1, B.D.ok y 1] with z h0 h1 h2
  exact (B.T z.2).flat_ax.inter _ _ _ _ h0 h1 h2

theorem compl_w (x : B.V) :
    ∃ w : B.V, ∀ᶠ z in B.D.U, ∀ wz, (B.F z).Ob wz (B.L z 0) →
        ((B.F z).El wz (B.v z 1 w) ((B.H z.2).op (B.L z 1) (B.L z 0)) ↔
        ¬ (B.F z).El wz (B.v z 1 x) ((B.H z.2).op (B.L z 1) (B.L z 0))) := by
  apply B.D.witness 1 (fun z w => ∀ wz, (B.F z).Ob wz (B.L z 0) →
        ((B.F z).El wz w ((B.H z.2).op (B.L z 1) (B.L z 0)) ↔
        ¬ (B.F z).El wz (B.v z 1 x) ((B.H z.2).op (B.L z 1) (B.L z 0))))
  · unfold Local
    filter_upwards [atCoord 0, atCoord 1, B.D.loc x 1] with p e0 e1 e2 j
    simp only [L, F, v, e0, e1, e2 j]
  filter_upwards [B.lt 0, B.D.ok x 1] with z h0 h1
  exact (B.T z.2).flat_ax.compl _ _ _ h0 h1

theorem cardinalOne_w  :
    ∃ y : B.V, ∀ᶠ z in B.D.U, ∀ p, (B.F z).Ob p (B.L z 1) →
        ((B.F z).El p (B.v z 2 y) ((B.H z.2).op (B.L z 2) (B.L z 1)) ↔ ∃ q,
        (B.F z).Ob q (B.L z 0) ∧ (B.F z).IsSg (B.L z 1) (B.L z 0) q p) := by
  apply B.D.witness 2 (fun z y => ∀ p, (B.F z).Ob p (B.L z 1) →
        ((B.F z).El p y ((B.H z.2).op (B.L z 2) (B.L z 1)) ↔ ∃ q, (B.F z).Ob q (B.L z 0) ∧
        (B.F z).IsSg (B.L z 1) (B.L z 0) q p))
  · unfold Local
    filter_upwards [atCoord 0, atCoord 1, atCoord 2] with p e0 e1 e2 j
    simp only [L, F, v, e0, e1, e2]
  filter_upwards [B.lt 1, B.lt 0] with z h0 h1
  exact (B.T z.2).flat_ax.cardinalOne _ _ _ h0 h1

theorem vCross_w (x : B.V) :
    ∃ y : B.V, ∀ᶠ z in B.D.U, ∀ p, (B.F z).Ob p (B.L z 2) →
        ((B.F z).El p (B.v z 3 y) ((B.H z.2).op (B.L z 3) (B.L z 2)) ↔ ∃ q r,
        (B.F z).Ob q (B.L z 0) ∧ (B.F z).Ob r (B.L z 0) ∧
        (B.F z).IsOp (B.L z 2) (B.L z 1) (B.L z 0) q r p ∧
        (B.F z).El r (B.v z 1 x) ((B.H z.2).op (B.L z 1) (B.L z 0))) := by
  apply B.D.witness 3 (fun z y => ∀ p, (B.F z).Ob p (B.L z 2) →
        ((B.F z).El p y ((B.H z.2).op (B.L z 3) (B.L z 2)) ↔ ∃ q r, (B.F z).Ob q (B.L z 0) ∧
        (B.F z).Ob r (B.L z 0) ∧ (B.F z).IsOp (B.L z 2) (B.L z 1) (B.L z 0) q r p ∧
        (B.F z).El r (B.v z 1 x) ((B.H z.2).op (B.L z 1) (B.L z 0))))
  · unfold Local
    filter_upwards [atCoord 0, atCoord 1, atCoord 2, atCoord 3, B.D.loc x 1] with p e0 e1 e2 e3 e4 j
    simp only [L, F, v, e0, e1, e2, e3, e4 j]
  filter_upwards [B.lt 2, B.lt 1, B.lt 0, B.D.ok x 1] with z h0 h1 h2 h3
  exact (B.T z.2).flat_ax.vCross _ _ _ _ _ h0 h1 h2 h3

theorem converse_w (x : B.V) :
    ∃ y : B.V, ∀ᶠ z in B.D.U, ∀ p q r r', (B.F z).Ob p (B.L z 0) → (B.F z).Ob q (B.L z 0) →
        (B.F z).IsOp (B.L z 2) (B.L z 1) (B.L z 0) p q r →
        (B.F z).IsOp (B.L z 2) (B.L z 1) (B.L z 0) q p r' →
        ((B.F z).El r (B.v z 3 y) ((B.H z.2).op (B.L z 3) (B.L z 2)) ↔
        (B.F z).El r' (B.v z 3 x) ((B.H z.2).op (B.L z 3) (B.L z 2))) := by
  apply B.D.witness 3 (fun z y => ∀ p q r r', (B.F z).Ob p (B.L z 0) → (B.F z).Ob q (B.L z 0) →
        (B.F z).IsOp (B.L z 2) (B.L z 1) (B.L z 0) p q r →
        (B.F z).IsOp (B.L z 2) (B.L z 1) (B.L z 0) q p r' →
        ((B.F z).El r y ((B.H z.2).op (B.L z 3) (B.L z 2)) ↔
        (B.F z).El r' (B.v z 3 x) ((B.H z.2).op (B.L z 3) (B.L z 2))))
  · unfold Local
    filter_upwards [atCoord 0, atCoord 1, atCoord 2, atCoord 3, B.D.loc x 3] with p e0 e1 e2 e3 e4 j
    simp only [L, F, v, e0, e1, e2, e3, e4 j]
  filter_upwards [B.lt 2, B.lt 1, B.lt 0, B.D.ok x 3] with z h0 h1 h2 h3
  exact (B.T z.2).flat_ax.converse _ _ _ _ _ h0 h1 h2 h3

theorem subset_w  :
    ∃ y : B.V, ∀ᶠ z in B.D.U, ∀ p q o, (B.F z).Ob p (B.L z 1) → (B.F z).Ob q (B.L z 1) →
        (B.F z).IsOp (B.L z 3) (B.L z 2) (B.L z 1) p q o →
        ((B.F z).El o (B.v z 4 y) ((B.H z.2).op (B.L z 4) (B.L z 3)) ↔ ∀ r,
        (B.F z).Ob r (B.L z 0) → (B.F z).El r p ((B.H z.2).op (B.L z 1) (B.L z 0)) →
        (B.F z).El r q ((B.H z.2).op (B.L z 1) (B.L z 0))) := by
  apply B.D.witness 4 (fun z y => ∀ p q o, (B.F z).Ob p (B.L z 1) → (B.F z).Ob q (B.L z 1) →
        (B.F z).IsOp (B.L z 3) (B.L z 2) (B.L z 1) p q o →
        ((B.F z).El o y ((B.H z.2).op (B.L z 4) (B.L z 3)) ↔ ∀ r, (B.F z).Ob r (B.L z 0) →
        (B.F z).El r p ((B.H z.2).op (B.L z 1) (B.L z 0)) →
        (B.F z).El r q ((B.H z.2).op (B.L z 1) (B.L z 0))))
  · unfold Local
    filter_upwards [atCoord 0, atCoord 1, atCoord 2, atCoord 3, atCoord 4] with p e0 e1 e2 e3 e4 j
    simp only [L, F, v, e0, e1, e2, e3, e4]
  filter_upwards [B.lt 3, B.lt 2, B.lt 1, B.lt 0] with z h0 h1 h2 h3
  exact (B.T z.2).flat_ax.subset _ _ _ _ _ h0 h1 h2 h3

theorem singletonImage_w (x : B.V) :
    ∃ y : B.V, ∀ᶠ z in B.D.U, ∀ wz w sz sw P Q, (B.F z).Ob wz (B.L z 0) → (B.F z).Ob w (B.L z 0) →
        (B.F z).IsSg (B.L z 1) (B.L z 0) wz sz → (B.F z).IsSg (B.L z 1) (B.L z 0) w sw →
        (B.F z).IsOp (B.L z 3) (B.L z 2) (B.L z 1) sz sw P →
        (B.F z).IsOp (B.L z 2) (B.L z 1) (B.L z 0) wz w Q →
        ((B.F z).El P (B.v z 4 y) ((B.H z.2).op (B.L z 4) (B.L z 3)) ↔
        (B.F z).El Q (B.v z 3 x) ((B.H z.2).op (B.L z 3) (B.L z 2))) := by
  apply B.D.witness 4 (fun z y => ∀ wz w sz sw P Q, (B.F z).Ob wz (B.L z 0) →
        (B.F z).Ob w (B.L z 0) → (B.F z).IsSg (B.L z 1) (B.L z 0) wz sz →
        (B.F z).IsSg (B.L z 1) (B.L z 0) w sw →
        (B.F z).IsOp (B.L z 3) (B.L z 2) (B.L z 1) sz sw P →
        (B.F z).IsOp (B.L z 2) (B.L z 1) (B.L z 0) wz w Q →
        ((B.F z).El P y ((B.H z.2).op (B.L z 4) (B.L z 3)) ↔
        (B.F z).El Q (B.v z 3 x) ((B.H z.2).op (B.L z 3) (B.L z 2))))
  · unfold Local
    filter_upwards [atCoord 0, atCoord 1, atCoord 2, atCoord 3, atCoord 4, B.D.loc x 3] with p e0 e1 e2 e3 e4 e5 j
    simp only [L, F, v, e0, e1, e2, e3, e4, e5 j]
  filter_upwards [B.lt 3, B.lt 2, B.lt 1, B.lt 0, B.D.ok x 3] with z h0 h1 h2 h3 h4
  exact (B.T z.2).flat_ax.singletonImage _ _ _ _ _ _ h0 h1 h2 h3 h4

theorem insertion2_w (x : B.V) :
    ∃ y : B.V, ∀ᶠ z in B.D.U, ∀ p q r sp ssp oqr P opr, (B.F z).Ob p (B.L z 0) →
        (B.F z).Ob q (B.L z 0) → (B.F z).Ob r (B.L z 0) → (B.F z).IsSg (B.L z 1) (B.L z 0) p sp →
        (B.F z).IsSg (B.L z 2) (B.L z 1) sp ssp →
        (B.F z).IsOp (B.L z 2) (B.L z 1) (B.L z 0) q r oqr →
        (B.F z).IsOp (B.L z 4) (B.L z 3) (B.L z 2) ssp oqr P →
        (B.F z).IsOp (B.L z 2) (B.L z 1) (B.L z 0) p r opr →
        ((B.F z).El P (B.v z 5 y) ((B.H z.2).op (B.L z 5) (B.L z 4)) ↔
        (B.F z).El opr (B.v z 3 x) ((B.H z.2).op (B.L z 3) (B.L z 2))) := by
  apply B.D.witness 5 (fun z y => ∀ p q r sp ssp oqr P opr, (B.F z).Ob p (B.L z 0) →
        (B.F z).Ob q (B.L z 0) → (B.F z).Ob r (B.L z 0) → (B.F z).IsSg (B.L z 1) (B.L z 0) p sp →
        (B.F z).IsSg (B.L z 2) (B.L z 1) sp ssp →
        (B.F z).IsOp (B.L z 2) (B.L z 1) (B.L z 0) q r oqr →
        (B.F z).IsOp (B.L z 4) (B.L z 3) (B.L z 2) ssp oqr P →
        (B.F z).IsOp (B.L z 2) (B.L z 1) (B.L z 0) p r opr →
        ((B.F z).El P y ((B.H z.2).op (B.L z 5) (B.L z 4)) ↔
        (B.F z).El opr (B.v z 3 x) ((B.H z.2).op (B.L z 3) (B.L z 2))))
  · unfold Local
    filter_upwards [atCoord 0, atCoord 1, atCoord 2, atCoord 3, atCoord 4, atCoord 5, B.D.loc x 3]
      with p e0 e1 e2 e3 e4 e5 e6 j
    simp only [L, F, v, e0, e1, e2, e3, e4, e5, e6 j]
  filter_upwards [B.lt 4, B.lt 3, B.lt 2, B.lt 1, B.lt 0, B.D.ok x 3] with z h0 h1 h2 h3 h4 h5
  exact (B.T z.2).flat_ax.insertion2 _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5

theorem insertion3_w (x : B.V) :
    ∃ y : B.V, ∀ᶠ z in B.D.U, ∀ p q r sp ssp oqr P opq, (B.F z).Ob p (B.L z 0) →
        (B.F z).Ob q (B.L z 0) → (B.F z).Ob r (B.L z 0) → (B.F z).IsSg (B.L z 1) (B.L z 0) p sp →
        (B.F z).IsSg (B.L z 2) (B.L z 1) sp ssp →
        (B.F z).IsOp (B.L z 2) (B.L z 1) (B.L z 0) q r oqr →
        (B.F z).IsOp (B.L z 4) (B.L z 3) (B.L z 2) ssp oqr P →
        (B.F z).IsOp (B.L z 2) (B.L z 1) (B.L z 0) p q opq →
        ((B.F z).El P (B.v z 5 y) ((B.H z.2).op (B.L z 5) (B.L z 4)) ↔
        (B.F z).El opq (B.v z 3 x) ((B.H z.2).op (B.L z 3) (B.L z 2))) := by
  apply B.D.witness 5 (fun z y => ∀ p q r sp ssp oqr P opq, (B.F z).Ob p (B.L z 0) →
        (B.F z).Ob q (B.L z 0) → (B.F z).Ob r (B.L z 0) → (B.F z).IsSg (B.L z 1) (B.L z 0) p sp →
        (B.F z).IsSg (B.L z 2) (B.L z 1) sp ssp →
        (B.F z).IsOp (B.L z 2) (B.L z 1) (B.L z 0) q r oqr →
        (B.F z).IsOp (B.L z 4) (B.L z 3) (B.L z 2) ssp oqr P →
        (B.F z).IsOp (B.L z 2) (B.L z 1) (B.L z 0) p q opq →
        ((B.F z).El P y ((B.H z.2).op (B.L z 5) (B.L z 4)) ↔
        (B.F z).El opq (B.v z 3 x) ((B.H z.2).op (B.L z 3) (B.L z 2))))
  · unfold Local
    filter_upwards [atCoord 0, atCoord 1, atCoord 2, atCoord 3, atCoord 4, atCoord 5, B.D.loc x 3]
      with p e0 e1 e2 e3 e4 e5 e6 j
    simp only [L, F, v, e0, e1, e2, e3, e4, e5, e6 j]
  filter_upwards [B.lt 4, B.lt 3, B.lt 2, B.lt 1, B.lt 0, B.D.ok x 3] with z h0 h1 h2 h3 h4 h5
  exact (B.T z.2).flat_ax.insertion3 _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5

theorem typeLower_w (x : B.V) :
    ∃ y : B.V, ∀ᶠ z in B.D.U, ∀ p, (B.F z).Ob p (B.L z 0) →
        ((B.F z).El p (B.v z 1 y) ((B.H z.2).op (B.L z 1) (B.L z 0)) ↔ ∀ q sp P,
        (B.F z).Ob q (B.L z 1) → (B.F z).IsSg (B.L z 1) (B.L z 0) p sp →
        (B.F z).IsOp (B.L z 3) (B.L z 2) (B.L z 1) q sp P →
        (B.F z).El P (B.v z 4 x) ((B.H z.2).op (B.L z 4) (B.L z 3))) := by
  apply B.D.witness 1 (fun z y => ∀ p, (B.F z).Ob p (B.L z 0) →
        ((B.F z).El p y ((B.H z.2).op (B.L z 1) (B.L z 0)) ↔ ∀ q sp P, (B.F z).Ob q (B.L z 1) →
        (B.F z).IsSg (B.L z 1) (B.L z 0) p sp → (B.F z).IsOp (B.L z 3) (B.L z 2) (B.L z 1) q sp P →
        (B.F z).El P (B.v z 4 x) ((B.H z.2).op (B.L z 4) (B.L z 3))))
  · unfold Local
    filter_upwards [atCoord 0, atCoord 1, atCoord 2, atCoord 3, atCoord 4, B.D.loc x 4] with p e0 e1 e2 e3 e4 e5 j
    simp only [L, F, v, e0, e1, e2, e3, e4, e5 j]
  filter_upwards [B.lt 3, B.lt 2, B.lt 1, B.lt 0, B.D.ok x 4] with z h0 h1 h2 h3 h4
  exact (B.T z.2).flat_ax.typeLower _ _ _ _ _ _ h0 h1 h2 h3 h4

theorem cardinalOne : ∃ y, ∀ p, B.D.mem p y ↔ ∃ q, p = B.data.sing q := by
  obtain ⟨y,hy⟩ := B.cardinalOne_w
  refine ⟨y,fun p => ?_⟩
  rw [← B.D.mem_iff p y 1]
  constructor
  · intro hp
    obtain ⟨q,hq⟩ := B.D.witness 0
      (fun z q => (B.F z).IsSg (B.L z 1) (B.L z 0) q (B.v z 1 p)) (by
        unfold Local
        filter_upwards [atCoord 0,atCoord 1,B.D.loc p 1] with t a b c j
        simp only [F,L,v,a,b,c j]) (by
          filter_upwards [hp,hy,B.D.ok p 1] with z h f o
          exact (f _ o).mp h)
    refine ⟨q,(B.D.eq _ _ 1).mp ?_⟩
    filter_upwards [hq,B.sg_at 0 q,B.lt 0] with z u v h
    exact FlatM.sg_unique (B.T z.2).flat_ax h u v
  · rintro ⟨q,rfl⟩
    filter_upwards [hy,B.D.ok q 0,B.sg_at 0 q] with z h o s
    exact (h _ s.1).mpr ⟨_,o,s⟩

theorem vCross (x : B.V) : ∃ y, ∀ p, B.D.mem p y ↔
    ∃ q r, p = B.data.op q r ∧ B.D.mem r x := by
  obtain ⟨y,hy⟩ := B.vCross_w x
  refine ⟨y,fun p => ?_⟩
  rw [← B.D.mem_iff p y 2]
  constructor
  · intro hp
    obtain ⟨q,hq⟩ := B.D.witness 0 (fun z q => ∃ r, B.D.ob 0 z r ∧
      (B.F z).IsOp (B.L z 2) (B.L z 1) (B.L z 0) q r (B.v z 2 p) ∧ B.D.rel 0 z r (B.v z 1 x)) (by
        unfold Local
        filter_upwards [atCoord 0,atCoord 1,atCoord 2,B.D.loc p 2,B.D.loc x 1] with t a b c d e j
        simp only [F,L,v,System.rel,System.ob,Int.reduceAdd,a,b,c,d j,e j]) (by
          filter_upwards [hp,hy,B.D.ok p 2] with z h f o
          obtain ⟨q,r,hq,hr,h1,h2⟩ := (f _ o).mp h
          exact ⟨q,hq,r,hr,h1,h2⟩)
    obtain ⟨r,hr⟩ := B.D.witness 0 (fun z r =>
      (B.F z).IsOp (B.L z 2) (B.L z 1) (B.L z 0) (B.v z 0 q) r (B.v z 2 p) ∧
      B.D.rel 0 z r (B.v z 1 x)) (by
        unfold Local
        filter_upwards [atCoord 0,atCoord 1,atCoord 2,B.D.loc p 2,B.D.loc x 1,
          B.D.loc q 0] with t a b c d e f j
        simp only [F,L,v,System.rel,Int.reduceAdd,a,b,c,d j,e j,f j]) hq
    refine ⟨q,r,(B.D.eq _ _ 2).mp ?_, (B.D.mem_iff _ _ 0).mp (hr.mono fun _ h => h.2)⟩
    filter_upwards [hr,B.op_at 0 q r,B.lt 0,B.lt 1] with z u v h g
    exact FlatM.op_unique (B.T z.2).flat_ax g h u.1 v
  · rintro ⟨q,r,rfl,hr⟩
    filter_upwards [hy,B.D.ok q 0,B.D.ok r 0,B.op_at 0 q r,(B.D.mem_iff _ _ 0).mpr hr,
      B.D.ok (B.data.op q r) 2] with z h u v o a g
    exact (h _ g).mpr ⟨_,_,u,v,o,a⟩

theorem subset : ∃ y, ∀ p q, B.D.mem (B.data.op p q) y ↔
    ∀ r, B.D.mem r p → B.D.mem r q := by
  obtain ⟨y,hy⟩ := B.subset_w
  refine ⟨y,fun p q => ?_⟩
  have h : (∀ᶠ z in B.D.U, B.D.rel 3 z (B.v z 3 (B.data.op p q)) (B.v z 4 y)) ↔
      ∀ᶠ z in B.D.U, ∀ r, B.D.ob 0 z r → B.D.rel 0 z r (B.v z 1 p) → B.D.rel 0 z r (B.v z 1 q) := by
    apply eventually_congr
    filter_upwards [hy,B.D.ok p 1,B.D.ok q 1,B.op_at 1 p q] with z f a b o
    exact f _ _ _ a b o
  refine (B.D.mem_iff _ _ 3).symm.trans (h.trans ?_)
  refine (B.D.testing 0 (fun z r => B.D.rel 0 z r (B.v z 1 p) → B.D.rel 0 z r (B.v z 1 q)) ?_).trans ?_
  · unfold Local
    filter_upwards [atCoord 0,atCoord 1,B.D.loc p 1,B.D.loc q 1] with t a b c d j
    simp only [System.rel,v,Int.reduceAdd,a,b,c j,d j]
  exact forall_congr' fun r => Ultrafilter.eventually_imp.trans
    (imp_congr (B.D.mem_iff r p 0) (B.D.mem_iff r q 0))

theorem lower (x : B.V) : ∃ y, ∀ p, B.D.mem p y ↔
    ∀ q, B.D.mem (B.data.op q (B.data.sing p)) x := by
  obtain ⟨y,hy⟩ := B.typeLower_w x
  refine ⟨y,fun p => ?_⟩
  constructor
  · intro hp q
    apply (B.D.mem_iff _ _ 3).mp
    filter_upwards [hy,B.D.ok p 0,B.D.ok q 1,B.sg_at 0 p,B.op_at 1 q (B.data.sing p),
      (B.D.mem_iff _ _ 0).mpr hp] with z f a b s o u
    exact (f _ a).mp u _ _ _ b s o
  intro hp
  have allq : ∀ᶠ z in B.D.U, ∀ q, B.D.ob 1 z q → ∀ P,
      (B.F z).IsOp (B.L z 3) (B.L z 2) (B.L z 1) q (B.v z 1 (B.data.sing p)) P →
      B.D.rel 3 z P (B.v z 4 x) := by
    apply (B.D.testing 1 _ ?_).mpr
    · intro q
      filter_upwards [(B.D.mem_iff _ _ 3).mpr (hp q), B.op_at 1 q (B.data.sing p), B.lt 1,
        B.lt 2] with z h o a b Q hQ
      rw [FlatM.op_unique (B.T z.2).flat_ax b a hQ o]
      exact h
    · unfold Local
      filter_upwards [atCoord 1,atCoord 2,atCoord 3,atCoord 4,B.D.loc (B.data.sing p) 1,
        B.D.loc x 4] with t a b c d e f j
      simp only [F,L,v,System.rel,Int.reduceAdd,a,b,c,d,e j,f j]
  apply (B.D.mem_iff _ _ 0).mp
  filter_upwards [hy,allq,B.D.ok p 0,B.sg_at 0 p,B.lt 0] with z f g a s l
  apply (f _ a).mpr
  intro q sp P hq hsp hop
  rw [FlatM.sg_unique (B.T z.2).flat_ax l hsp s] at hop
  exact g _ hq _ hop


def nf : NFModel B.V where
  toNFData := B.data
  ext := B.ext
  mem_sing := B.sing
  mem_up := B.up
  inter := by
    intro x y
    obtain ⟨w,hw⟩ := B.inter_w x y
    refine ⟨w, fun p => ?_⟩
    change B.D.mem p w ↔ B.D.mem p x ∧ B.D.mem p y
    rw [← B.D.mem_iff p w 0, ← B.D.mem_iff p x 0, ← B.D.mem_iff p y 0, ← eventually_and]
    exact eventually_congr ((hw.and (B.D.ok p 0)).mono fun _ h => h.1 _ h.2)
  compl := by
    intro x
    obtain ⟨w,hw⟩ := B.compl_w x
    refine ⟨w, fun p => ?_⟩
    change B.D.mem p w ↔ ¬ B.D.mem p x
    rw [← B.D.mem_iff p w 0, ← B.D.mem_iff p x 0, ← Ultrafilter.eventually_not]
    exact eventually_congr ((hw.and (B.D.ok p 0)).mono fun _ h => h.1 _ h.2)
  singletonImage := by
    intro x
    obtain ⟨y,hy⟩ := B.singletonImage_w x
    refine ⟨y, fun p q => ?_⟩
    refine (B.D.mem_iff _ _ 3).symm.trans (Iff.trans ?_ (B.D.mem_iff _ _ 2))
    apply eventually_congr
    filter_upwards [hy,B.D.ok p 0,B.D.ok q 0,B.sg_at 0 p,B.sg_at 0 q,
      B.op_at 1 (B.data.sing p) (B.data.sing q), B.op_at 0 p q] with z f a b c d e g
    exact f _ _ _ _ _ _ a b c d e g
  insertion2 := by
    intro x
    obtain ⟨y,hy⟩ := B.insertion2_w x
    refine ⟨y, fun p q r => ?_⟩
    refine (B.D.mem_iff _ _ 4).symm.trans (Iff.trans ?_ (B.D.mem_iff _ _ 2))
    apply eventually_congr
    filter_upwards [hy,B.D.ok p 0,B.D.ok q 0,B.D.ok r 0,B.sg_at 0 p,B.sg_at 1 (B.data.sing p),
      B.op_at 0 q r,B.op_at 2 (B.data.sing (B.data.sing p)) (B.data.op q r), B.op_at 0 p r]
      with z f a b c d e g h j
    exact f _ _ _ _ _ _ _ _ a b c d e g h j
  insertion3 := by
    intro x
    obtain ⟨y,hy⟩ := B.insertion3_w x
    refine ⟨y, fun p q r => ?_⟩
    refine (B.D.mem_iff _ _ 4).symm.trans (Iff.trans ?_ (B.D.mem_iff _ _ 2))
    apply eventually_congr
    filter_upwards [hy,B.D.ok p 0,B.D.ok q 0,B.D.ok r 0,B.sg_at 0 p,B.sg_at 1 (B.data.sing p),
      B.op_at 0 q r,B.op_at 2 (B.data.sing (B.data.sing p)) (B.data.op q r), B.op_at 0 p q]
      with z f a b c d e g h j
    exact f _ _ _ _ _ _ _ _ a b c d e g h j
  vCross := B.vCross
  typeLower := B.lower
  converse := by
    intro x
    obtain ⟨y,hy⟩ := B.converse_w x
    refine ⟨y, fun p q => ?_⟩
    refine (B.D.mem_iff _ _ 2).symm.trans (Iff.trans ?_ (B.D.mem_iff _ _ 2))
    apply eventually_congr
    filter_upwards [hy,B.D.ok p 0,B.D.ok q 0,B.op_at 0 p q,B.op_at 0 q p] with z f a b c d
    exact f _ _ _ _ a b c d
  cardinalOne := B.cardinalOne
  subset := B.subset

abbrev N := B.nf.asU

end Bundle
end NFTransfer

namespace NFTransfer.Bundle
variable (B : Bundle)
instance : Nonempty B.V := B.obj_ne

theorem up_eq (x y : B.V) : B.N.up x y = B.data.up x y :=
  (B.N.eq_up_iff.mp (B.up x y)).symm

theorem sing_eq (x : B.V) : B.N.sing x = B.data.sing x :=
  B.ext _ _ fun t => B.N.mem_sing.trans (B.sing x t).symm

theorem op_eq (x y : B.V) : B.N.op x y = B.data.op x y := by
  unfold NFUCut.Model.op
  rw [B.up_eq, B.sing_eq, B.up_eq]
  rfl
end NFTransfer.Bundle
