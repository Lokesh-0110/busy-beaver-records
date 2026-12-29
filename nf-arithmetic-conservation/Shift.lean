import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.Basic

/-!
# An increasing sequence of indiscernibles for finite-coordinate predicates

Sample a finite window in order with iterated copies of one free ultrafilter.
Deleting either endpoint leaves the same distribution on the remaining window.
A further free ultrafilter over window radii therefore makes shifting invisible
to any predicate on finitely many coordinates.
-/

set_option autoImplicit false

open Filter

namespace ShiftWindow

private def prepend (x : ℕ) (s : ℕ → ℕ) : ℕ → ℕ
  | 0 => x
  | k + 1 => s k

/-- The first n positions have the iterated ultrafilter distribution.
The unused tail is filled with zeros. -/
private noncomputable def sample : ℕ → Ultrafilter (ℕ → ℕ)
  | 0 => pure (fun _ => 0)
  | n + 1 => (hyperfilter ℕ).bind fun x => (sample n).map (prepend x)

private theorem sample_succ (n : ℕ) (P : (ℕ → ℕ) → Prop) :
    (∀ᶠ (s : ℕ → ℕ) in sample (n + 1), P s) ↔
    ∀ᶠ x in hyperfilter ℕ, ∀ᶠ (s : ℕ → ℕ) in sample n, P (prepend x s) :=
  Iff.rfl

private theorem large (a : ℕ) : ∀ᶠ x in hyperfilter ℕ, a < x :=
  (eventually_gt_atTop a).filter_mono Nat.hyperfilter_le_atTop

private theorem large_coord (n i a : ℕ) (hi : i < n) :
    ∀ᶠ (s : ℕ → ℕ) in sample n, a < s i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [sample_succ]
    cases i with
    | zero => exact (large a).mono fun _ hx => Eventually.of_forall fun _ => hx
    | succ i => exact Eventually.of_forall fun _ => ih i (by omega)

private theorem increasing (n i j : ℕ) (hij : i < j) (hj : j < n) :
    ∀ᶠ (s : ℕ → ℕ) in sample n, s i < s j := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    rw [sample_succ]
    apply Eventually.of_forall
    intro x
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero => exact large_coord n j x (by omega)
      | succ i => exact ih i j (by omega) (by omega)

/-- Adding an unused last coordinate leaves all previous coordinates unchanged
in distribution. -/
private theorem extend (n : ℕ) (P : (ℕ → ℕ) → Prop)
    (hP : ∀ s t : ℕ → ℕ, (∀ i < n, s i = t i) → (P s ↔ P t)) :
    (∀ᶠ (s : ℕ → ℕ) in sample (n + 1), P s) ↔ ∀ᶠ (s : ℕ → ℕ) in sample n, P s := by
  induction n generalizing P with
  | zero =>
    have h (s : ℕ → ℕ) : P s ↔ P (fun _ => 0) := hP _ _ fun _ hi => by omega
    exact (eventually_congr (Eventually.of_forall h)).trans eventually_const
  | succ n ih =>
    rw [sample_succ (n + 1), sample_succ n]
    apply eventually_congr
    apply Eventually.of_forall
    intro x
    apply ih (fun s => P (prepend x s))
    intro s t hst
    apply hP
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact hst i (by omega)

/-- Translate the central interval of integer coordinates into an initial
segment of the natural numbers. Only coordinates inside the interval matter. -/
private def center (n : ℕ) (s : ℕ → ℕ) (i : ℤ) : ℕ :=
  s (i + (n : ℤ)).toNat

private theorem shift (n : ℕ) (P : (ℤ → ℕ) → Prop)
    (hP : ∀ s t : ℤ → ℕ, (∀ i : ℤ, i.natAbs < n → s i = t i) → (P s ↔ P t)) :
    (∀ᶠ (s : ℕ → ℕ) in sample (2 * n + 1), P (center n s)) ↔
    ∀ᶠ (s : ℕ → ℕ) in sample (2 * n + 1), P (fun i => center n s (i + 1)) := by
  have he : (∀ᶠ (s : ℕ → ℕ) in sample (2 * n + 1), P (center n s)) ↔
      ∀ᶠ (s : ℕ → ℕ) in sample (2 * n), P (center n s) := by
    apply extend
    intro s t hst
    exact hP _ _ fun i hi => hst _ (by omega)
  refine he.trans ?_
  rw [sample_succ]
  refine (eventually_const (f := (hyperfilter ℕ).toFilter)).symm.trans ?_
  apply eventually_congr
  apply Eventually.of_forall
  intro x
  apply eventually_congr
  apply Eventually.of_forall
  intro s
  apply hP
  intro i hi
  unfold center
  rw [show (i + 1 + (n : ℤ)).toNat = (i + (n : ℤ)).toNat + 1 by omega]
  rfl

end ShiftWindow

open ShiftWindow in
/-- One ultrafilter simultaneously makes integer-indexed samples increasing
on each pair and preserves every finite-coordinate test under translation.
The assertions about individual pairs are separate eventual statements. -/
theorem exists_shift_ultrafilter :
    ∃ U : Ultrafilter (ℤ → ℕ),
      (∀ i j : ℤ, i < j → ∀ᶠ (s : ℤ → ℕ) in U, s i < s j) ∧
      ∀ P : (ℤ → ℕ) → Prop,
        (∃ t : Finset ℤ, ∀ s s' : ℤ → ℕ, (∀ i ∈ t, s i = s' i) → (P s ↔ P s')) →
        ((∀ᶠ (s : ℤ → ℕ) in U, P s) ↔ ∀ᶠ (s : ℤ → ℕ) in U, P (fun i => s (i + 1))) := by
  refine ⟨(hyperfilter ℕ).bind (fun n => (sample (2 * n + 1)).map (center n)), ?_, ?_⟩
  · intro i j hij
    change ∀ᶠ n in hyperfilter ℕ, ∀ᶠ (s : ℕ → ℕ) in sample (2 * n + 1), center n s i < center n s j
    apply ((large i.natAbs).and (large j.natAbs)).mono
    rintro n ⟨hi, hj⟩
    unfold center
    exact increasing _ _ _ (by omega) (by omega)
  · rintro P ⟨t, ht⟩
    change (∀ᶠ n in hyperfilter ℕ, ∀ᶠ (s : ℕ → ℕ) in sample (2 * n + 1), P (center n s)) ↔
      ∀ᶠ n in hyperfilter ℕ, ∀ᶠ (s : ℕ → ℕ) in sample (2 * n + 1), P (fun i => center n s (i + 1))
    have h : ∀ᶠ n in hyperfilter ℕ, ∀ i ∈ t, Int.natAbs i < n :=
      (eventually_all_finset t).mpr fun i _ => large i.natAbs
    apply eventually_congr
    exact h.mono fun n hn => shift n P fun s s' hs => ht s s' fun i hi => hs i (hn i hi)
