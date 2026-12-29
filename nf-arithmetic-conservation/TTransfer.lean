import Numerals
import Moving
import Typed
import Frege

/-!
# Singleton image acts by shifting a local section

A representative of a numeral at level 2 determines a representative of
its singleton image at level 3. At an individual site the two extensions
have equal host size. Reading the second numeral back at level 2 therefore
requires the inverse shift of the original section.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000

open Filter
noncomputable section
namespace NFTransfer

namespace Bundle

variable (B : Bundle)

/-- The collapsed singleton agrees with the singleton at levels 0 and 1. -/
private theorem T_sing (x s : B.V) :
    (∀ᶠ z in B.D.U, (B.T z.2).IsSing (B.L z 1) (B.L z 0)
      (B.v z 0 x) (B.v z 1 s)) ↔ s = B.N.sing x := by
  rw [B.sing_eq]
  have hs : ∀ᶠ z in B.D.U, (B.T z.2).IsSing (B.L z 1) (B.L z 0)
      (B.v z 0 x) (B.v z 1 (B.data.sing x)) := by
    filter_upwards [B.lt 0, B.sg_at 0 x] with z hl h
    exact ((B.T z.2).flat_sg hl.1 hl.2.1 hl.2.2).mp h
  constructor
  · intro h
    apply (B.D.eq _ _ 1).mp
    filter_upwards [B.lt 0, h, hs] with z hl h₁ h₂
    exact (B.T z.2).sing_unique hl.1 hl.2.1 hl.2.2 h₁ h₂
  · rintro rfl
    exact hs

/-- A single eventual assertion holding for all potential members of the
singleton image. The inner existential is transferred at level 0. -/
private theorem T_simg (y : B.V) :
    ∀ᶠ z in B.D.U, ∀ s, B.O 1 z s →
      (B.R 1 z s (B.v z 2 (B.N.simg y)) ↔
        ∃ x, B.O 0 z x ∧ B.R 0 z x (B.v z 1 y) ∧
          (B.T z.2).IsSing (B.L z 1) (B.L z 0) x s) := by
  refine (B.all 1 (fun z s => B.R 1 z s (B.v z 2 (B.N.simg y)) ↔
      ∃ x, B.O 0 z x ∧ B.R 0 z x (B.v z 1 y) ∧
        (B.T z.2).IsSing (B.L z 1) (B.L z 0) x s) ?_).mpr ?_
  · unfold Local
    filter_upwards [atCoord 0, atCoord 1, atCoord 2, B.D.loc y 1, B.D.loc (B.N.simg y) 2]
      with p e₀ e₁ e₂ ey ei j
    simp only [O, R, L, v, Int.reduceAdd, e₀, e₁, e₂, ey j, ei j]
  intro s
  apply ev_iff.mpr
  refine (B.mem 1 s (B.N.simg y)).trans (B.N.mem_simg.trans ?_)
  refine Iff.trans ?_ (B.ex 0 (fun z x => B.R 0 z x (B.v z 1 y) ∧
    (B.T z.2).IsSing (B.L z 1) (B.L z 0) x (B.v z 1 s)) ?_).symm
  · apply exists_congr
    intro x
    rw [eventually_and]
    exact and_congr (B.mem 0 x y).symm (B.T_sing x s).symm
  · unfold Local
    filter_upwards [atCoord 0, atCoord 1, B.D.loc y 1, B.D.loc s 1] with p e₀ e₁ ey es j
    simp only [R, L, v, Int.reduceAdd, e₀, e₁, ey j, es j]

end Bundle

namespace Calib

variable {V : Type} [Nonempty V] {M : NFUCut.Model V} [Fact M.Infinity]
    {B : Bundle} (C : Calib M B)

/-- The inverse shift on the number section cancels the forward shift on
the site. Hence the same host number appears one level higher. -/
private theorem shift_code (a : LS B.J M.Num) (x : B.V)
    (hx : ∀ᶠ z in B.D.U, (B.T z.2).IsFrege (B.L z 2) (B.L z 1) (B.L z 0)
      (C.num z.2 ((LS.back a).val z)) (B.v z 2 x)) :
    ∀ᶠ z in B.D.U, (B.T z.2).IsFrege (B.L z 3) (B.L z 2) (B.L z 1)
      (C.num z.2 (a.val z)) (B.v z 3 x) := by
  have h : Test (fun z : Site B.J =>
      (B.T z.2).IsFrege (B.L z 2) (B.L z 1) (B.L z 0)
        (C.num z.2 ((LS.back a).val z)) (B.v z 2 x)) := by
    unfold Test
    filter_upwards [atCoord 0, atCoord 1, atCoord 2, (LS.back a).property, B.D.loc x 2]
      with p e₀ e₁ e₂ ea ex j
    simp only [Bundle.L, Bundle.v, e₀, e₁, e₂, ea j, ex j]
  apply ((transport B.u h 1).mp hx).mono
  intro z hz
  have hback : (LS.back a).val (rot 1 z) = a.val z := by
    change a.val (rot (-1) (rot 1 z)) = a.val z
    rw [rot_rot, neg_add_cancel, rot_zero]
  have hval : B.v (rot 1 z) 2 x = B.v z 3 x := by
    let f : Seq → (B.H z.2).W := fun s => (Quotient.out (s := B.D.same) x).f (s,z.2)
    exact congrArg f (congrArg Prod.fst (rot_rot 2 1 z))
  rw [hback, hval] at hz
  exact hz

/-- Singleton images of representatives suffice to identify the target
numeral. We use extensionality at the middle level to identify the
singleton image constructed by the tower with the collapsed one. -/
private theorem T_of_codes [Fact B.N.Infinity] (a : LS B.J M.Num) (m n : B.N.Num)
    (hm : ∀ᶠ z in B.D.U, (B.T z.2).IsFrege (B.L z 2) (B.L z 1) (B.L z 0)
      (C.num z.2 (a.val z)) (B.v z 2 m.val))
    (hn : ∀ᶠ z in B.D.U, (B.T z.2).IsFrege (B.L z 2) (B.L z 1) (B.L z 0)
      (C.num z.2 ((LS.back a).val z)) (B.v z 2 n.val)) :
    B.N.T m = n := by
  obtain ⟨y, hy⟩ := B.N.nat_nonempty m.property
  refine B.N.T_eq_of_mem hy ((B.mem 2 (B.N.simg y) n.val).mp ?_)
  filter_upwards [B.lt 0, B.lt 1, B.lt 2, hm, C.shift_code a n.val hn,
    B.ok 1 y, (B.mem 1 y m.val).mpr hy, B.ok 2 (B.N.simg y), B.T_simg y]
    with z h₀ h₁ h₂ hlow hhigh hyt hym hist his
  obtain ⟨Y, hY, hYm, he⟩ := (B.T z.2).frege_singletons
    h₂.1 h₂.2.1 h₂.2.2 h₁.2.1 h₁.2.2 h₀.2.1 h₀.2.2 hlow hhigh hyt hym
  have e : Y = B.v z 2 (B.N.simg y) :=
    (B.T z.2).ext_full h₁.1 hY hist h₁.2.1 h₁.2.2
      fun s hs => (he s hs).trans (his s hs).symm
  rw [e] at hYm
  exact hYm

/-- On arithmetic represented by local sections, T is the backward shift. -/
theorem T_L [Fact B.N.Infinity] (a : LS B.J M.Num) :
    B.N.T (C.L a) = C.L (LS.back a) :=
  C.T_of_codes a (C.L a) (C.L (LS.back a)) (C.code_at a) (C.code_at (LS.back a))

end Calib
end NFTransfer
