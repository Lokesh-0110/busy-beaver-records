import Std

/-!
# Countable choices and coding

The Borel constructions use a first successful index with default zero.
The cylinder arguments use bounds on finite families of indices.
A codec assigns each pair (column, bit) a unique address, and requires
the address to be at least the bit number. This lets the diagonal
argument write to a fresh bit beyond a specified prefix.
-/

namespace Sep

/-- A first successful index, if one exists. -/
def First (p : Nat → Prop) (i : Nat) := p i ∧ ∀ j, j < i → ¬ p j

theorem First.unique {p : Nat → Prop} {i j : Nat} (hi : First p i) (hj : First p j) :
    i = j := by
  have h : ¬ j < i := fun e => hi.2 j e hj.1
  have k : ¬ i < j := fun e => hj.2 i e hi.1
  omega

theorem First.exists {p : Nat → Prop} (h : ∃ i, p i) : ∃ i, First p i := by
  obtain ⟨i, hi⟩ := h
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases e : ∃ j, j < i ∧ p j
    · obtain ⟨j, hj, h⟩ := e
      exact ih j hj h
    · exact ⟨i, hi, fun j hj h => e ⟨j, hj, h⟩⟩

noncomputable def pick (p : Nat → Prop) : Nat := by
  classical
  exact if h : ∃ i, First p i then Classical.choose h else 0

theorem First.pick_eq {p : Nat → Prop} {i : Nat} (h : First p i) : pick p = i := by
  unfold pick
  split
  · next e => exact (Classical.choose_spec e).unique h
  · next e => exact False.elim (e ⟨i,h⟩)

theorem pick_spec {p : Nat → Prop} (h : ∃ i, p i) : p (pick p) := by
  obtain ⟨i, hi⟩ := First.exists h
  rw [hi.pick_eq]
  exact hi.1

theorem pick_iff {p : Nat → Prop} {i : Nat} :
    pick p = i ↔ First p i ∨ (i = 0 ∧ ∀ j, ¬p j) := by
  constructor
  · rintro rfl
    by_cases e : ∃ i, p i
    · obtain ⟨i, hi⟩ := First.exists e
      exact .inl (hi.pick_eq.symm ▸ hi)
    · have k : ¬ ∃ i, First p i := fun ⟨i, h⟩ => e ⟨i,h.1⟩
      exact .inr ⟨by simp [pick,k], fun j hj => e ⟨j,hj⟩⟩
  · rintro (hi | ⟨rfl,h⟩)
    · exact hi.pick_eq
    · have k : ¬ ∃ i, First p i := fun ⟨i, hi⟩ => h i hi.1
      simp [pick,k]

/-- Finite prefixes have finite lists of representatives. -/
theorem finitePrefixes (n : Nat) :
    ∃ (k : Nat) (a : Nat → Nat → Bool), ∀ x : Nat → Bool, ∃ j, j < k ∧ ∀ i, i < n → a j i = x i := by
  induction n with
  | zero => exact ⟨1, fun _ _ => false, fun _ => ⟨0, by omega, fun _ h => by omega⟩⟩
  | succ n ih =>
    obtain ⟨k,a,ha⟩ := ih
    refine ⟨k+k, fun j i => if i = n then decide (j < k) else
      a (if j < k then j else j-k) i, ?_⟩
    intro x
    obtain ⟨j,hj,h⟩ := ha x
    cases e : x n with
    | true =>
      refine ⟨j, by omega, fun i hi => ?_⟩
      by_cases eq : i = n
      · simp [eq,e,hj]
      · simp [eq,hj,h i (by omega)]
    | false =>
      refine ⟨j+k, by omega, fun i hi => ?_⟩
      have k' : ¬ j+k < k := by omega
      by_cases eq : i = n
      · simp [eq,e,k']
      · simp [eq,k',h i (by omega)]

theorem finiteBound (n : Nat) (f : Nat → Nat) : ∃ k, ∀ i, i < n → f i < k := by
  induction n with
  | zero => exact ⟨0, by intros; omega⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨max k (f n + 1), fun i hi => ?_⟩
    by_cases e : i = n
    · subst i; omega
    · have := hk i (by omega)
      omega

/-- Codec for a countable array of reals. -/
structure Codec where
  pair : Nat → Nat → Nat
  fst : Nat → Nat
  snd : Nat → Nat
  left : ∀ i j, fst (pair i j) = i
  right : ∀ i j, snd (pair i j) = j
  unpair : ∀ n, pair (fst n) (snd n) = n
  small : ∀ i j, j ≤ pair i j

end Sep
