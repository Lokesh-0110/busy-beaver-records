import Robust.Coding.Coupled
import Robust.Coding.Enumeration
import Robust.Coding.Markers

/-!
# From Turing degrees to names

The coding proof uses ordinary Turing degrees. A formula in the pure
order has the same meaning on a surjective system of names, interpreted
by the induced preorder. This also handles repeated names in a tuple.
-/

namespace Robust.Coding

theorem classic (X Y : Lang) : le (deg X) (deg Y) ↔ Classic.Turing X Y :=
  (Classic.turing_iff_vm X Y |>.trans VM.turing_iff).symm

theorem countable_ternary (P : D → D → D → Prop) :
    CountableRelation P ↔
    ∃ p, ∀ x y z, ternaryFormula.Holds le (RelationFormula.bind p x y z) ↔ P x y z :=
  countable_iff_coded (antichains bounds) markers P

theorem subset_codes (P : D → Prop) {a : D} (bound : ∀ x, P x → le x a) :
    ∃ p, ∀ x, ternaryFormula.Holds le (RelationFormula.bind p x x x) ↔ P x :=
  bounded_unary (antichains bounds) markers P bound

theorem graph_codes (P : D → Prop) {a : D} (bound : ∀ x, P x → le x a) (f : D → D) :
    ∃ p, ∀ x y, ternaryFormula.Holds le (RelationFormula.bind p x y y) ↔ P x ∧ f x = y :=
  bounded_graph (antichains bounds) markers P bound f

variable {α ι : Type}

/-- Truth can be checked on representatives, including for quantifiers. -/
theorem on_names {r : α → α → Prop} (q : α → D)
    (onto : ∀ d, ∃ x, q x = d) (compares : ∀ x y, le (q x) (q y) ↔ r x y)
    (φ : Formula ι) (v : ι → α) (u : ι → D) (h : ∀ i, q (v i) = u i) :
    φ.Holds r v ↔ φ.Holds le u := by
  induction φ with
  | le i j => rw [Formula.Holds, Formula.Holds, ← h, ← h, compares]
  | neg _ ih => exact not_congr (ih v u h)
  | conj _ _ ih jh => exact and_congr (ih v u h) (jh v u h)
  | disj _ _ ih jh => exact or_congr (ih v u h) (jh v u h)
  | imp _ _ ih jh => exact imp_congr (ih v u h) (jh v u h)
  | iff _ _ ih jh => exact iff_congr (ih v u h) (jh v u h)
  | all _ ih =>
    rw [Formula.Holds,Formula.Holds]
    constructor
    · intro all d
      obtain ⟨a,rfl⟩ := onto d
      exact (ih _ _ (by rintro (_|i); exact rfl; exact h i)).mp (all a)
    · intro all a
      exact (ih _ _ (by rintro (_|i); exact rfl; exact h i)).mpr (all (q a))
  | ex _ ih =>
    rw [Formula.Holds,Formula.Holds]
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨q a,(ih _ _ (by rintro (_|i); exact rfl; exact h i)).mp ha⟩
    · rintro ⟨d,hd⟩
      obtain ⟨a,rfl⟩ := onto d
      exact ⟨a,(ih _ _ (by rintro (_|i); exact rfl; exact h i)).mpr hd⟩

/-- Move a list decoder through an arbitrary surjective presentation
of binary languages. A tuple is matched simultaneously at one index. -/
theorem pullback_list {k m : Nat} (φ : Formula (Fin m ⊕ Fin k))
    (codes : ∀ a : Nat → Fin k → D, ∃ p, ∀ x : Fin k → D,
      φ.Holds le (Sum.elim p x) ↔ ∃ i, ∀ j, x j = a i j)
    (L : α → Lang) (onto : ∀ B, ∃ x, L x = B)
    (v : Nat → Fin k → α) :
    ∃ p, ∀ x : Fin k → α,
      φ.Holds (fun X Y => Classic.Turing (L X) (L Y)) (Sum.elim p x) ↔
        ∃ i, ∀ j, Classic.Turing (L (x j)) (L (v i j)) ∧ Classic.Turing (L (v i j)) (L (x j)) := by
  let q := fun x => deg (L x)
  have surj (d : D) : ∃ x, q x = d := by
    obtain ⟨B,rfl⟩ := ord.exists_deg d
    obtain ⟨x,rfl⟩ := onto B
    exact ⟨x,rfl⟩
  have eq (x y : α) :
      q x = q y ↔ Classic.Turing (L x) (L y) ∧ Classic.Turing (L y) (L x) :=
    (ord.deg_eq _ _).trans (and_congr (classic _ _) (classic _ _))
  obtain ⟨p,hp⟩ := codes (fun i => q ∘ v i)
  let names := fun i => (surj (p i)).choose
  refine ⟨names, fun x => ?_⟩
  have ev : ∀ i, q (Sum.elim names x i) = Sum.elim p (q ∘ x) i := by
    rintro (i|j)
    · exact (surj (p i)).choose_spec
    · rfl
  refine (on_names q surj (fun a b => classic (L a) (L b)) φ _ _ ev).trans
    ((hp _).trans ?_)
  exact exists_congr fun i => forall_congr' fun j => eq (x j) (v i j)

end Robust.Coding
