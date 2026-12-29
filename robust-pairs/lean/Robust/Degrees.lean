import Robust.Formula

/-!
# Passing from languages to degrees

The input relation `r` is a preorder. A formal degree is its quotient by
mutual reducibility. The formula `parameterFree` is evaluated in the order
of the quotient. The independent join operation on representatives is
used in its correctness proof.
-/

namespace Robust

variable {α : Type}

/-- On representatives, replace equality of the joins in `Spec` by mutual
reducibility. All quantifiers here still range over representatives. -/
def RepSpec (r : α → α → Prop) (join : α → α → α) (x d : α) : Prop :=
  r x d ∨ ∃ a b c e, (r d a ∧ ¬ r a d) ∧ (r d b ∧ ¬ r b d) ∧
    (r d c ∧ ¬ r c d) ∧ (r d e ∧ ¬ r e d) ∧
    (r (join x d) (join (join a b) (join c e)) ∧
     r (join (join a b) (join c e)) (join x d)) ∧
    K r join d a c ∧ K r join d b e

/-- The required laws before quotienting. -/
structure DegreeOrder (r : α → α → Prop) (join : α → α → α) : Prop where
  refl : ∀ a, r a a
  trans : ∀ {a b c}, r a b → r b c → r a c
  lub : ∀ a b z, r (join a b) z ↔ r a z ∧ r b z

namespace DegreeOrder

variable {r t : α → α → Prop} {join : α → α → α} (h : DegreeOrder r join)

/-- Mutual reducibility is the equivalence relation for the quotient. -/
def same : Setoid α where
  r a b := r a b ∧ r b a
  iseqv := {
    refl := fun a => ⟨h.refl a, h.refl a⟩
    symm := fun hab => hab.symm
    trans := fun hab hbc => ⟨h.trans hab.1 hbc.1, h.trans hbc.2 hab.2⟩
  }

/-- Degrees of arbitrary representatives. -/
abbrev Degree := Quotient h.same

def deg (x : α) : h.Degree := Quotient.mk h.same x

theorem exists_deg (x : h.Degree) : ∃ a, h.deg a = x := Quotient.exists_rep x

theorem deg_eq (x y : α) : h.deg x = h.deg y ↔ r x y ∧ r y x :=
  ⟨fun e => Quotient.exact e, fun e => Quotient.sound e⟩

/-- The induced order. -/
def le : h.Degree → h.Degree → Prop :=
  Quotient.lift₂ r (by
    intro x y x' y' hx hy
    exact propext ⟨fun hxy => h.trans hx.2 (h.trans hxy hy.1),
      fun hxy => h.trans hx.1 (h.trans hxy hy.2)⟩)

@[simp] theorem le_deg (x y : α) : h.le (h.deg x) (h.deg y) ↔ r x y := Iff.rfl

theorem le_refl (x : h.Degree) : h.le x x := by
  obtain ⟨a, rfl⟩ := h.exists_deg x
  exact h.refl a

theorem le_antisymm {x y : h.Degree} (f : h.le x y) (g : h.le y x) : x = y := by
  obtain ⟨a, rfl⟩ := h.exists_deg x
  obtain ⟨b, rfl⟩ := h.exists_deg y
  exact (h.deg_eq a b).mpr ⟨f, g⟩

theorem le_trans {x y z : h.Degree} (f : h.le x y) (g : h.le y z) : h.le x z := by
  obtain ⟨a, rfl⟩ := h.exists_deg x
  obtain ⟨b, rfl⟩ := h.exists_deg y
  obtain ⟨c, rfl⟩ := h.exists_deg z
  exact h.trans (a := a) (b := b) (c := c) f g

include h in
private theorem join_mono {a b c e : α} (u : r a c) (v : r b e) :
    r (join a b) (join c e) := by
  have w := (h.lub c e _).mp (h.refl _)
  exact (h.lub _ _ _).mpr ⟨h.trans u w.1, h.trans v w.2⟩

/-- The induced join respects both inputs. -/
def sup : h.Degree → h.Degree → h.Degree :=
  Quotient.lift₂ (fun a b => h.deg (join a b)) (by
    intro a b c e ha hb
    exact (h.deg_eq _ _).mpr ⟨h.join_mono ha.1 hb.1, h.join_mono ha.2 hb.2⟩)

@[simp] theorem sup_deg (x y : α) : h.sup (h.deg x) (h.deg y) = h.deg (join x y) := rfl

theorem sup_le (x y z : h.Degree) : h.le (h.sup x y) z ↔ h.le x z ∧ h.le y z := by
  obtain ⟨a, rfl⟩ := h.exists_deg x
  obtain ⟨b, rfl⟩ := h.exists_deg y
  obtain ⟨c, rfl⟩ := h.exists_deg z
  exact h.lub a b c

/-- Surjectivity of the quotient map transfers the universal quantifiers. -/
theorem k_deg (d a b : α) :
    K h.le h.sup (h.deg d) (h.deg a) (h.deg b) ↔ K r join d a b := by
  constructor
  · exact fun f z w => f (h.deg z) (h.deg w)
  · intro f z w
    obtain ⟨Z, rfl⟩ := h.exists_deg z
    obtain ⟨W, rfl⟩ := h.exists_deg w
    exact f Z W

/-- Transfer the existential witnesses and the join equality. -/
theorem spec_deg (x d : α) :
    Spec h.le h.sup (h.deg x) (h.deg d) ↔ RepSpec r join x d := by
  unfold Spec RepSpec
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨a,b,c,e,ha,hb,hc,he,eq,h₀,h₁⟩
    obtain ⟨A, rfl⟩ := h.exists_deg a
    obtain ⟨B, rfl⟩ := h.exists_deg b
    obtain ⟨C, rfl⟩ := h.exists_deg c
    obtain ⟨E, rfl⟩ := h.exists_deg e
    exact ⟨A,B,C,E,ha,hb,hc,he,(h.deg_eq _ _).mp eq,
      (h.k_deg d A C).mp h₀, (h.k_deg d B E).mp h₁⟩
  · rintro ⟨a,b,c,e,ha,hb,hc,he,eq,h₀,h₁⟩
    exact ⟨h.deg a,h.deg b,h.deg c,h.deg e,ha,hb,hc,he,(h.deg_eq _ _).mpr eq,
      (h.k_deg d a c).mpr h₀, (h.k_deg d b e).mpr h₁⟩

theorem rep (x d : α) :
    parameterFree.Holds h.le (bindTwo (h.deg x) (h.deg d)) ↔ RepSpec r join x d :=
  (formula_spec h.le h.sup h.le_refl h.le_antisymm h.le_trans h.sup_le _ _).trans
    (h.spec_deg x d)

theorem rep_join (x d : α) :
    joinFormula.EA h.le h.sup (h.deg x) (h.deg d) ↔ RepSpec r join x d :=
  (join_formula_spec h.le h.sup _ _).trans (h.spec_deg x d)

/-- The image of a relation on representatives. The theorem `descend_deg`
proves that the choice of representatives makes no difference for a
relation satisfying the criterion. -/
def descend (s : α → α → Prop) (x d : h.Degree) : Prop :=
  ∃ X D, h.deg X = x ∧ h.deg D = d ∧ s X D

variable (ht : ∀ x d, t x d ↔ RepSpec r join x d)
include ht

theorem definable (x d : h.Degree) :
    parameterFree.Holds h.le (bindTwo x d) ↔ h.descend t x d := by
  constructor
  · obtain ⟨X, rfl⟩ := h.exists_deg x
    obtain ⟨D, rfl⟩ := h.exists_deg d
    exact fun hp => ⟨X,D,rfl,rfl,(ht X D).mpr ((h.rep X D).mp hp)⟩
  · rintro ⟨X,D,rfl,rfl,hs⟩
    exact (h.rep X D).mpr ((ht X D).mp hs)

theorem descend_deg (x d : α) : h.descend t (h.deg x) (h.deg d) ↔ t x d :=
  (h.definable ht _ _).symm.trans ((h.rep x d).trans (ht x d).symm)

theorem definable_join (x d : h.Degree) :
    joinFormula.EA h.le h.sup x d ↔ h.descend t x d := by
  obtain ⟨X, rfl⟩ := h.exists_deg x
  obtain ⟨D, rfl⟩ := h.exists_deg d
  exact (h.rep_join X D).trans ((ht X D).symm.trans (h.descend_deg ht _ _).symm)

/-- Any least degree can be recognised by its order property. At that
degree, the binary criterion yields a unary parameter-free formula. -/
theorem definable_recursive (x d : h.Degree) (least : ∀ a, h.le d a) :
    recursiveFormula.Holds h.le (fun _ => x) ↔ h.descend t x d := by
  rw [recursive_formula_spec h.le h.sup h.le_refl h.le_antisymm h.le_trans
    h.sup_le x d least, ← formula_spec h.le h.sup h.le_refl h.le_antisymm
      h.le_trans h.sup_le x d]
  exact h.definable ht _ _

theorem recursive_rep (x d : α) (least : ∀ a, r d a) :
    recursiveFormula.Holds h.le (fun _ => h.deg x) ↔ t x d := by
  have hz : ∀ a, h.le (h.deg d) a := by
    intro a
    obtain ⟨A,rfl⟩ := h.exists_deg a
    exact least A
  exact (h.definable_recursive ht _ _ hz).trans (h.descend_deg ht _ _)

end DegreeOrder
end Robust
