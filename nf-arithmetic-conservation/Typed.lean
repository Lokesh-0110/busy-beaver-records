import Collapse
import ArithLos

/-! The typed membership relation at a site and its transfer rules. -/
open Filter
noncomputable section
namespace NFTransfer
namespace Bundle
variable (B : Bundle)
abbrev O (i : ℤ) (z : B.D.Z) (x : B.D.X z) :=
  x ∈ (B.T z.2).Tp (B.L z i)
abbrev R (i : ℤ) (z : B.D.Z) (x y : B.D.X z) :=
  (B.H z.2).Mem (B.T z.2).M (B.T z.2).d (B.T z.2).F (B.L z (i+1)) (B.L z i) x y

theorem ok (i : ℤ) (x : B.V) : ∀ᶠ z in B.D.U, B.O i z (B.v z i x) :=
  (B.D.ok x i).mono fun z h => ((B.T z.2).flat_ob.mp h).2

theorem mem (i : ℤ) (x y : B.V) :
    (∀ᶠ z in B.D.U, B.R i z (B.v z i x) (B.v z (i+1) y)) ↔ B.N.mem x y :=
  Iff.trans (eventually_congr (Eventually.of_forall fun z => (B.T z.2).flat_el.symm))
    (B.D.mem_iff x y i)

theorem all (i : ℤ) (P : (z : B.D.Z) → B.D.X z → Prop)
    (hP : Local (B:=fun j => (B.H j).W → Prop) P) :
    (∀ᶠ z in B.D.U, ∀ x, B.O i z x → P z x) ↔
      ∀ x : B.V, ∀ᶠ z in B.D.U, P z (B.v z i x) := by
  refine Iff.trans ?_ (B.D.testing i P hP)
  apply eventually_congr
  filter_upwards [B.lt i] with z h
  exact forall_congr' fun x => imp_congr ((B.T z.2).flat_ob'
    ((B.T z.2).lower_proper h.1 h.2.1 h.2.2)).symm Iff.rfl

theorem ex (i : ℤ) (P : (z : B.D.Z) → B.D.X z → Prop)
    (hP : Local (B:=fun j => (B.H j).W → Prop) P) :
    (∀ᶠ z in B.D.U, ∃ x, B.O i z x ∧ P z x) ↔
      ∃ x : B.V, ∀ᶠ z in B.D.U, P z (B.v z i x) := by
  constructor
  · intro h
    apply B.D.witness i P hP
    filter_upwards [B.lt i,h] with z hl hx
    obtain ⟨x,hx,hp⟩ := hx
    exact ⟨x,(B.T z.2).flat_ob.mpr ⟨(B.T z.2).lower_proper hl.1 hl.2.1 hl.2.2,hx⟩,hp⟩
  rintro ⟨x,hx⟩
  exact ((B.ok i x).and hx).mono fun _ h => ⟨_,h⟩
end Bundle

theorem LS.ex {J A : Type} [Nonempty A] (u : Ultrafilter J) (P : Site J → A → Prop)
    (hP : Local (B:=fun _ : J => A → Prop) P) :
    (∀ᶠ z in plane u, ∃ k, P z k) ↔ ∃ a : LS J A, ∀ᶠ z in plane u, P z (a.val z) := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have he := (LS.testing u (fun z k => ¬ P z k) (by
      unfold Local
      filter_upwards [hP] with p e j
      simp only [e j])).mp hn
    obtain ⟨_,⟨k,hk⟩,hno⟩ := (h.and he).exists
    exact hno k hk
  rintro ⟨a,h⟩
  exact h.mono fun _ hp => ⟨_,hp⟩
end NFTransfer
