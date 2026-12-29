import Sections
import ConNF.NF.NFUArith

/-!
# Arithmetic transfer on local sections

An arithmetic assignment gives one local section per variable. Different
variables may use different windows. A term or formula mentions only finitely
many variables, so its evaluation still depends on just one finite window.
This also applies to the whole predicate on possible witnesses at a quantifier.
Consequently a choice of a counterexample can be made as a local section.

The hypotheses on the arithmetic of the target are exactly the quotient
laws, surjectivity and preservation of the arithmetic operations. No
assumption about lifting an arbitrary section of the full ultrapower is used.
-/
set_option autoImplicit false

open Filter
noncomputable section
namespace NFTransfer

/-- Local sections with a constant fibre. -/
abbrev LS (J A : Type) :=
  {f : Site J → A // Local (B := fun _ : J => A) f}

namespace LS

variable {J A B C : Type}

def const (a : A) : LS J A :=
  ⟨fun _ => a, Eventually.of_forall fun _ _ => rfl⟩

def map (f : A → B) (x : LS J A) : LS J B :=
  ⟨fun z => f (x.val z), x.property.mono fun _ e j => congrArg f (e j)⟩

def map₂ (f : A → B → C) (x : LS J A) (y : LS J B) : LS J C :=
  ⟨fun z => f (x.val z) (y.val z),
    (x.property.and y.property).mono fun _ e j => congrArg₂ f (e.1 j) (e.2 j)⟩

/-- Evaluate an assignment at a single site. -/
def atSite (ρ : ℕ → LS J A) (z : Site J) : ℕ → A := fun i => (ρ i).val z

theorem atSite_update (ρ : ℕ → LS J A) (i : ℕ) (a : LS J A) (z : Site J) :
    atSite (Function.update ρ i a) z = Function.update (atSite ρ z) i (a.val z) := by
  funext k
  by_cases h : k = i <;> simp [atSite, h]

/-- Classical choice is applied to the predicate on witnesses. Equal predicates
then give equal choices throughout the finite window. -/
theorem testing [Nonempty A] (u : Ultrafilter J) (P : Site J → A → Prop)
    (hP : Local (B := fun _ : J => A → Prop) P) :
    (∀ x : LS J A, ∀ᶠ z in (plane u).toFilter, P z (x.val z)) ↔
      ∀ᶠ z in (plane u).toFilter, ∀ a, P z a := by
  classical
  constructor
  · intro h
    let pick (Q : A → Prop) := Classical.epsilon fun a => ¬Q a
    let x : LS J A := ⟨fun z => pick (P z), hP.mono fun _ e j => congrArg pick (e j)⟩
    apply (h x).mono
    intro z hz a
    by_contra ha
    exact (Classical.epsilon_spec (p := fun b => ¬P z b) ⟨a, ha⟩) hz
  · intro h x
    exact h.mono fun z hz => hz (x.val z)

end LS

/-- Terms of first-order arithmetic, with variable names in ℕ. -/
inductive ATerm where
  | var (i : ℕ)
  | zero
  | succ (t : ATerm)
  | add (s t : ATerm)
  | mul (s t : ATerm)

/-- Formulas of first-order arithmetic with equality. -/
inductive AForm where
  | eq (s t : ATerm)
  | neg (φ : AForm)
  | and (φ ψ : AForm)
  | all (i : ℕ) (φ : AForm)

variable {V W J : Type} [Nonempty V] [Nonempty W]

namespace ATerm
variable (M : NFUCut.Model V) [Fact M.Infinity]

def eval : ATerm → (ℕ → M.Num) → M.Num
  | .var i, ρ => ρ i
  | .zero, _ => 0
  | .succ t, ρ => M.nsucc (eval t ρ)
  | .add s t, ρ => eval s ρ + eval t ρ
  | .mul s t, ρ => eval s ρ * eval t ρ

def vars : ATerm → Finset ℕ
  | .var i => {i}
  | .zero => ∅
  | .succ t => t.vars
  | .add s t | .mul s t => s.vars ∪ t.vars

theorem eval_congr (t : ATerm) {ρ τ : ℕ → M.Num}
    (h : ∀ i ∈ t.vars, ρ i = τ i) : t.eval M ρ = t.eval M τ := by
  induction t with
  | var i => exact h i (Finset.mem_singleton_self i)
  | zero => rfl
  | succ _ ih => exact congrArg M.nsucc (ih h)
  | add _ _ hs ht =>
    exact congrArg₂ (· + ·) (hs fun i hi => h i (Finset.mem_union_left _ hi))
      (ht fun i hi => h i (Finset.mem_union_right _ hi))
  | mul _ _ hs ht =>
    exact congrArg₂ (· * ·) (hs fun i hi => h i (Finset.mem_union_left _ hi))
      (ht fun i hi => h i (Finset.mem_union_right _ hi))

/-- Evaluate a term on local sections before taking the quotient. -/
def lift : ATerm → (ℕ → LS J M.Num) → LS J M.Num
  | .var i, ρ => ρ i
  | .zero, _ => LS.const 0
  | .succ t, ρ => LS.map M.nsucc (lift t ρ)
  | .add s t, ρ => LS.map₂ (· + ·) (lift s ρ) (lift t ρ)
  | .mul s t, ρ => LS.map₂ (· * ·) (lift s ρ) (lift t ρ)

theorem lift_val (t : ATerm) (ρ : ℕ → LS J M.Num) (z : Site J) :
    (t.lift M ρ).val z = t.eval M (LS.atSite ρ z) := by
  induction t with
  | var | zero => rfl
  | succ _ ih => exact congrArg M.nsucc ih
  | add _ _ hs ht => exact congrArg₂ (· + ·) hs ht
  | mul _ _ hs ht => exact congrArg₂ (· * ·) hs ht

end ATerm

namespace AForm
variable (M : NFUCut.Model V) [Fact M.Infinity]

def Sat : AForm → (ℕ → M.Num) → Prop
  | .eq s t, ρ => s.eval M ρ = t.eval M ρ
  | .neg φ, ρ => ¬ Sat φ ρ
  | .and φ ψ, ρ => Sat φ ρ ∧ Sat ψ ρ
  | .all i φ, ρ => ∀ a : M.Num, Sat φ (Function.update ρ i a)

def vars : AForm → Finset ℕ
  | .eq s t => s.vars ∪ t.vars
  | .neg φ => φ.vars
  | .and φ ψ => φ.vars ∪ ψ.vars
  | .all i φ => φ.vars.erase i

theorem sat_congr (φ : AForm) {ρ τ : ℕ → M.Num}
    (h : ∀ i ∈ φ.vars, ρ i = τ i) : φ.Sat M ρ ↔ φ.Sat M τ := by
  induction φ generalizing ρ τ with
  | eq s t =>
    simp only [Sat]
    rw [s.eval_congr M (ρ := ρ) (τ := τ) (fun i hi => h i (Finset.mem_union_left _ hi)),
      t.eval_congr M (ρ := ρ) (τ := τ) (fun i hi => h i (Finset.mem_union_right _ hi))]
  | neg _ ih => exact not_congr (ih h)
  | and _ _ hs ht =>
    exact and_congr (hs fun i hi => h i (Finset.mem_union_left _ hi))
      (ht fun i hi => h i (Finset.mem_union_right _ hi))
  | all i φ ih =>
    apply forall_congr'
    intro a
    apply ih
    intro k hk
    by_cases he : k = i
    · subst k
      simp
    · simp [he, h k (Finset.mem_erase.mpr ⟨he, hk⟩)]

theorem predicate_local (φ : AForm) (ρ : ℕ → LS J M.Num) (i : ℕ) :
    Local (B := fun _ : J => M.Num → Prop)
      (fun z a => φ.Sat M (Function.update (LS.atSite ρ z) i a)) := by
  have h : ∀ᶠ p in near, ∀ k ∈ φ.vars, ∀ j, (ρ k).val (p.1,j) = (ρ k).val (p.2,j) :=
    (eventually_all_finset φ.vars).mpr fun k _ => (ρ k).property
  apply h.mono
  intro p hp j
  funext a
  apply propext
  apply φ.sat_congr M
  intro k hk
  by_cases he : k = i
  · subst k
    simp
  · simp [he, LS.atSite, hp k hk j]

end AForm

/-- An onto presentation of a model's arithmetic by local sections.
Equality in the target is exactly eventual equality of representatives. -/
structure ArithLos (M : NFUCut.Model V) (N : NFUCut.Model W)
    [Fact M.Infinity] [Fact N.Infinity] (u : Ultrafilter J) where
  L : LS J M.Num → N.Num
  surj : Function.Surjective L
  eq_iff : ∀ x y, L x = L y ↔ ∀ᶠ z in (plane u).toFilter, x.val z = y.val z
  zero : L (LS.const 0) = 0
  succ : ∀ x, L (LS.map M.nsucc x) = N.nsucc (L x)
  add : ∀ x y, L (LS.map₂ (· + ·) x y) = L x + L y
  mul : ∀ x y, L (LS.map₂ (· * ·) x y) = L x * L y

namespace ArithLos

variable {M : NFUCut.Model V} {N : NFUCut.Model W} [Fact M.Infinity] [Fact N.Infinity]
    {u : Ultrafilter J} (D : ArithLos M N u)

/-- Constant sections give the diagonal map. -/
def embed (x : M.Num) : N.Num := D.L (LS.const x)

theorem injective : Function.Injective D.embed := by
  intro x y he
  obtain ⟨_, h⟩ := ((D.eq_iff (LS.const x) (LS.const y)).mp he).exists
  exact h

theorem los_term (t : ATerm) (ρ : ℕ → LS J M.Num) :
    t.eval N (fun i => D.L (ρ i)) = D.L (t.lift M ρ) := by
  induction t with
  | var => rfl
  | zero => exact D.zero.symm
  | succ _ ih => exact (congrArg N.nsucc ih).trans (D.succ _).symm
  | add _ _ hs ht => exact (congrArg₂ (· + ·) hs ht).trans (D.add _ _).symm
  | mul _ _ hs ht => exact (congrArg₂ (· * ·) hs ht).trans (D.mul _ _).symm

private theorem mapped_update (ρ : ℕ → LS J M.Num) (i : ℕ) (x : LS J M.Num) :
    (fun k => D.L (Function.update ρ i x k)) =
    Function.update (fun k => D.L (ρ k)) i (D.L x) := by
  funext k
  by_cases h : k = i <;> simp [h]

/-- Łoś's theorem for arithmetic with parameters from arbitrary local sections. -/
theorem los (φ : AForm) (ρ : ℕ → LS J M.Num) :
    φ.Sat N (fun i => D.L (ρ i)) ↔
    ∀ᶠ z in (plane u).toFilter, φ.Sat M (LS.atSite ρ z) := by
  induction φ generalizing ρ with
  | eq s t =>
    simp only [AForm.Sat, D.los_term, D.eq_iff, ATerm.lift_val]
  | neg _ ih =>
    simp only [AForm.Sat, Ultrafilter.eventually_not, ih]
  | and _ _ hs ht =>
    simp only [AForm.Sat, eventually_and, hs, ht]
  | all i φ ih =>
    simp only [AForm.Sat]
    rw [← LS.testing u (fun z a => φ.Sat M (Function.update (LS.atSite ρ z) i a))
      (φ.predicate_local M ρ i)]
    have h (x : LS J M.Num) := ih (Function.update ρ i x)
    simp only [D.mapped_update, LS.atSite_update] at h
    constructor
    · intro ha x
      exact (h x).mp (ha (D.L x))
    · intro ha a
      obtain ⟨x, rfl⟩ := D.surj a
      exact (h x).mpr (ha x)

theorem elementary_term (t : ATerm) (ρ : ℕ → M.Num) :
    t.eval N (fun i => D.embed (ρ i)) = D.embed (t.eval M ρ) := by
  refine (D.los_term t (fun i => LS.const (ρ i))).trans (congrArg D.L ?_)
  apply Subtype.ext
  funext z
  exact t.lift_val M (fun i => LS.const (ρ i)) z

/-- The constant-section embedding preserves and reflects every arithmetic
formula, with arbitrary parameters from the source. -/
theorem elementary (φ : AForm) (ρ : ℕ → M.Num) :
    φ.Sat M ρ ↔ φ.Sat N (fun i => D.embed (ρ i)) := by
  exact (eventually_const (f := (plane u).toFilter)).symm.trans
    (D.los φ (fun i => LS.const (ρ i))).symm

end ArithLos

end NFTransfer
