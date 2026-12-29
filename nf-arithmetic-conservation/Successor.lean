import Codes

/-!
# Preservation of the Frege successor

A member of a successor class is obtained by adjoining one fresh element.
First descend the defining universal property of adjunction, then the two
existential witnesses, to the quotient of local sections.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
open Filter

noncomputable section
namespace NFTransfer
namespace Bundle

variable (B : Bundle)

/-- At a site, y is the adjunction of the point u to w. -/
private def AdjAt (z : B.D.Z) (y w u : B.D.X z) : Prop :=
  ∀ r, B.O 0 z r → (B.R 0 z r y ↔ B.R 0 z r w ∨ r = u)

private theorem adj_at_iff (y w u : B.V) :
    (∀ᶠ z in B.D.U, B.AdjAt z (B.v z 1 y) (B.v z 1 w) (B.v z 0 u)) ↔
      y = B.N.adj w u := by
  refine (B.all 0 (fun z r => B.R 0 z r (B.v z 1 y) ↔
    B.R 0 z r (B.v z 1 w) ∨ r = B.v z 0 u) ?_).trans (Iff.trans ?_ B.N.eq_adj_iff)
  · unfold Local
    filter_upwards [atCoord 0, atCoord 1, B.D.loc y 1, B.D.loc w 1, B.D.loc u 0]
      with p a b c d e j
    simp only [R, L, v, Int.reduceAdd, a, b, c j, d j, e j]
  · apply forall_congr'
    intro r
    exact ev_iff.trans (iff_congr (B.mem 0 r y) (Ultrafilter.eventually_or.trans
      (or_congr (B.mem 0 r w) (B.D.eq r u 0))))

/-- Transfer the two witnesses for being in a successor. -/
private theorem succ_at_iff (y x : B.V) :
    (∀ᶠ z in B.D.U, ∃ w u, B.O 1 z w ∧ B.O 0 z u ∧
      B.R 1 z w (B.v z 2 x) ∧ ¬ B.R 0 z u w ∧ B.AdjAt z (B.v z 1 y) w u) ↔
    ∃ w u, B.N.mem w x ∧ ¬ B.N.mem u w ∧ y = B.N.adj w u := by
  let P : (z : B.D.Z) → B.D.X z → B.D.X z → Prop := fun z w u =>
    B.R 1 z w (B.v z 2 x) ∧ ¬ B.R 0 z u w ∧ B.AdjAt z (B.v z 1 y) w u
  have he : (∀ᶠ z in B.D.U, ∃ w u, B.O 1 z w ∧ B.O 0 z u ∧ P z w u) ↔
      (∀ᶠ z in B.D.U, ∃ w, B.O 1 z w ∧ ∃ u, B.O 0 z u ∧ P z w u) :=
    eventually_congr (Eventually.of_forall fun _ =>
      ⟨fun ⟨w, u, hw, hu, h⟩ => ⟨w, hw, u, hu, h⟩,
       fun ⟨w, hw, u, hu, h⟩ => ⟨w, u, hw, hu, h⟩⟩)
  refine he.trans ((B.ex 1 (fun z w => ∃ u, B.O 0 z u ∧ P z w u) ?_).trans ?_)
  · unfold Local
    filter_upwards [atCoord 0, atCoord 1, atCoord 2, B.D.loc x 2, B.D.loc y 1]
      with p a b c d e j
    simp only [P, AdjAt, O, R, L, v, Int.reduceAdd, a, b, c, d j, e j]
  · apply exists_congr
    intro w
    refine (B.ex 0 (fun z => P z (B.v z 1 w)) ?_).trans ?_
    · unfold Local
      filter_upwards [atCoord 0, atCoord 1, atCoord 2, B.D.loc x 2, B.D.loc y 1, B.D.loc w 1]
        with p a b c d e f j
      simp only [P, AdjAt, O, R, L, v, Int.reduceAdd, a, b, c, d j, e j, f j]
    · apply exists_congr
      intro u
      exact eventually_and.trans (and_congr (B.mem 1 w x)
        (eventually_and.trans (and_congr (Ultrafilter.eventually_not.trans
          (not_congr (B.mem 0 u w))) (B.adj_at_iff y w u))))

end Bundle

namespace Calib

variable {V : Type} [Nonempty V] {M : NFUCut.Model V} [Fact M.Infinity]
  {B : Bundle} (C : Calib M B)

/-- The code for the pointwise arithmetic successor is the Frege successor. -/
theorem code_succ (a : LS B.J M.Num) :
    C.code (LS.map M.nsucc a) = B.N.succ (C.code a) := by
  refine B.N.eq_succ_iff.mp ⟨trivial, fun y => ?_⟩
  refine (B.mem 1 y _).symm.trans (Iff.trans ?_ (B.succ_at_iff y (C.code a)))
  apply eventually_congr
  filter_upwards [B.lt 0, B.lt 1, C.code_at a, C.code_at (LS.map M.nsucc a), B.ok 1 y]
    with z h0 h1 hx hx' hy
  have e : C.num z.2 ((LS.map M.nsucc a).val z) =
      (B.H z.2).suc (C.num z.2 (a.val z)) := by
    change C.num z.2 (M.nsucc (a.val z)) = _
    rw [M.nsucc_eq_add_one, (C.ar z.2).iso.succ]
  rw [Fg, e] at hx'
  exact (B.T z.2).frege_succ h1.1 h1.2.1 h1.2.2 h0.2.1 h0.2.2
    (C.num_mem z.2 _) hx hx' hy

end Calib
end NFTransfer
