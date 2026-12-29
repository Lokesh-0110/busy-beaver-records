module

public import Elementary.Switch

/-!
# Multilinear interpolation of a prefix rule

Each prefix has its own address. The array operation at level n takes
the parity of the selected fourfold products at that level. Its outputs
are unchanged below k when the arrays are shifted by truncated codes.
-/

@[expose] public section

open OAI.TuringRigidity
open Elementary.Switch

namespace Elementary.Interpolation

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Tuple (n : ℕ) := Fin 4 → Word (n+1)
abbrev Table := (n : ℕ) → Tuple n → Bool

def number : {n : ℕ} → Word n → ℕ
  | 0, _ => 0
  | n+1, p => 2 * number (n := n) (fun i => p i.succ) + if p 0 then 1 else 0

theorem number_lt {n : ℕ} (p : Word n) : number p < 2^n := by
  induction n with
  | zero => simp [number]
  | succ n ih =>
    have h := ih (fun i => p i.succ)
    rw [number, pow_succ]
    split <;> omega

theorem number_injective (n : ℕ) : Function.Injective (number (n := n)) := by
  induction n with
  | zero => exact fun _ _ _ => funext fun i => Fin.elim0 i
  | succ n ih =>
    intro p q he
    rw [number, number] at he
    have h₀ : p 0 = q 0 := by
      cases hp : p 0 <;> cases hq : q 0 <;> simp [hp, hq] at he ⊢ <;> omega
    have h₁ : (fun i : Fin n => p i.succ) = fun i => q i.succ := by
      apply ih
      rw [h₀] at he
      omega
    exact funext fun i => Fin.cases h₀ (fun j => congrFun h₁ j) i

def word (n : ℕ) (X : Oracle) : Word (n+1) := fun i => X i.val
def words (n : ℕ) (D : Quad) : Tuple n := word n ∘ D
def address (n : ℕ) (p : Word (n+1)) : ℕ := Nat.pair n (number p)

theorem address_lt (n : ℕ) (p : Word (n+1)) : address n p < 2^((n+1)*2) := by
  rw [pow_mul]
  apply (Nat.pair_lt_max_add_one_sq _ _).trans_le
  apply Nat.pow_le_pow_left
  exact Nat.succ_le_of_lt (max_lt
    (lt_trans (Nat.lt_succ_self n) (Nat.lt_two_pow_self (n := n+1))) (number_lt p))

theorem terms_card (n : ℕ) : Fintype.card (Tuple n) = 2^((n+1)*4) := by
  simp [Tuple, Word, pow_mul]

def code (k : ℕ) (X : Oracle) : Oracle := fun t =>
  decide (k ≤ t.unpair.1 ∧ t.unpair.2 = number (word t.unpair.1 X))

theorem read_code (k n : ℕ) (X : Oracle) (p : Word (n+1)) :
    code k X (address n p) = true ↔ k ≤ n ∧ p = word n X := by
  unfold code address
  rw [Nat.unpair_pair]
  simp [(number_injective (n+1)).eq_iff]

theorem small_code (k : ℕ) (X : Quad) : Small k (code k ∘ X) := by
  intro i t ht
  have h : t.unpair.1 < k := lt_of_le_of_lt
    (by simpa using Nat.left_le_pair t.unpair.1 t.unpair.2) ht
  simp [code, Nat.not_le.mpr h]

def term (w : Table) (n : ℕ) (D : Quad) (p : Tuple n) : Bool :=
  w n p && decide (∀ i, D i (address n (p i)) = true)

def total {α : Type} (f : α → Bool) (l : List α) : Bool :=
  l.foldr (fun p v => f p ^^ v) false

noncomputable def interpolate (w : Table) (D : Quad) : Oracle := fun n =>
  total (term w n D) (Finset.univ : Finset (Tuple n)).toList

private theorem total_add {α : Type} (f g : α → Bool) (l : List α) :
    total (fun p => f p ^^ g p) l = (total f l ^^ total g l) := by
  have swap : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by decide
  unfold total
  induction l with
  | nil => rfl
  | cons p l ih => rw [List.foldr_cons, ih, List.foldr_cons, List.foldr_cons, swap]

private theorem term_at (w : Table) (n : ℕ) (D : Quad) (p : Tuple n) (i : Fin 4)
    (X : Oracle) :
    term w n (Function.update D i X) p = (X (address n (p i)) &&
      (w n p && decide (∀ j, j ≠ i → D j (address n (p j)) = true))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [term, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hw,h⟩
    refine ⟨by simpa using h i, hw, fun j hj => ?_⟩
    simpa only [Function.update_of_ne hj] using h j
  · rintro ⟨h,hw,hj⟩
    refine ⟨hw,fun j => ?_⟩
    by_cases he : j = i
    · simpa [he] using h
    · simpa only [Function.update_of_ne he] using hj j he

theorem four_linear (w : Table) : FourLinear (interpolate w) := by
  have law : ∀ a b c : Bool, ((a ^^ b) && c) = ((a && c) ^^ (b && c)) := by decide
  intro D i X Y
  funext n
  have h : term w n (Function.update D i (ox X Y)) =
      fun p => term w n (Function.update D i X) p ^^ term w n (Function.update D i Y) p := by
    funext p
    rw [term_at, term_at, term_at]
    exact law _ _ _
  simp only [interpolate, ox, h, total_add]

private theorem total_none {α : Type} {f : α → Bool} (l : List α)
    (h : ∀ p ∈ l, f p = false) : total f l = false := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have ht := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    change (f p ^^ total f l) = false
    rw [ht, h p (by simp)]
    rfl

private theorem total_only {α : Type} {f : α → Bool} (p : α) (l : List α)
    (hn : l.Nodup) (hp : p ∈ l) (h : ∀ q, q ≠ p → f q = false) : total f l = f p := by
  induction l with
  | nil => simp at hp
  | cons q l ih =>
    obtain ⟨hnq,hnl⟩ := List.nodup_cons.mp hn
    change (f q ^^ total f l) = f p
    rcases List.mem_cons.mp hp with rfl|ht
    · have hz : total f l = false :=
        total_none l fun t htl => h t (by rintro rfl; contradiction)
      simp [hz]
    · rw [ih hnl ht, h q (by rintro rfl; contradiction)]
      simp

/-- The prescribed truth table is recovered at every untruncated level. -/
theorem interpolate_code (w : Table) (k : ℕ) (X : Quad) (n : ℕ) :
    interpolate w (code k ∘ X) n = if k ≤ n then w n (words n X) else false := by
  have he : ∀ p, term w n (code k ∘ X) p = true ↔
      w n p = true ∧ k ≤ n ∧ p = words n X := by
    intro p
    simp only [term, Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq, read_code]
    exact and_congr_right fun _ =>
      ⟨fun h => ⟨(h 0).1, funext fun i => (h i).2⟩,
       fun ⟨h,h'⟩ i => ⟨h,congrFun h' i⟩⟩
  unfold interpolate
  split
  · rename_i h
    rw [total_only (words n X) _ (Finset.nodup_toList _)
      (Finset.mem_toList.mpr (Finset.mem_univ _)) (fun q hq => ?_)]
    · apply Bool.eq_iff_iff.mpr
      simp [he,h]
    · exact Bool.eq_false_iff.mpr fun ht => hq ((he q).mp ht).2.2
  · rename_i h
    exact total_none _ fun q _ => Bool.eq_false_iff.mpr fun ht => h ((he q).mp ht).2.1

theorem prefix_code (w : Table) (k : ℕ) (X : Quad) :
    Prefix k (code k ∘ X) (interpolate w) := by
  intro i D n hn
  have he : term w n (flip i (code k ∘ X) D) = term w n D := by
    funext p
    have h : ∀ j, flip i (code k ∘ X) D j (address n (p j)) = D j (address n (p j)) := by
      intro j
      have hz : code k (X i) (address n (p i)) = false :=
        Bool.eq_false_iff.mpr fun h => hn.not_ge ((read_code k n (X i) (p i)).mp h).1
      by_cases h : j = i <;> simp [Switch.flip, toggle, addAll, h, ox, hz]
    simp only [term,h]
  simp only [interpolate, he]

/-- Each bit of the interpolant uses just the finite array slice at
that level. No uniform modulus for the arbitrary input rule is used. -/
theorem continuous_interpolate (w : Table) : Continuous (interpolate w) := by
  refine continuous_pi fun n => ?_
  let read := fun D : Quad => fun i (p : Word (n+1)) => D i (address n p)
  have hr : Continuous read :=
    continuous_pi fun i => continuous_pi fun p =>
      (continuous_apply (address n p)).comp (continuous_apply i)
  let eval := fun v : Fin 4 → Word (n+1) → Bool =>
    total (fun p : Tuple n => w n p && decide (∀ i, v i (p i) = true))
      (Finset.univ : Finset (Tuple n)).toList
  exact (continuous_of_discreteTopology (f := eval)).comp hr

def extend {n : ℕ} (p : Word n) : Oracle := fun j => if h : j < n then p ⟨j,h⟩ else false

def table (W : Quad → Oracle) : Table := fun n p => W (extend ∘ p) n

def Causal (W : Quad → Oracle) : Prop :=
  ∀ n (X Y : Quad), (∀ i j, j ≤ n → X i j = Y i j) → W X n = W Y n

theorem table_value {W : Quad → Oracle} (h : Causal W) (X : Quad) (n : ℕ) :
    table W n (words n X) = W X n := by
  apply h
  intro i j hj
  simp [words, word, extend, Nat.lt_succ_of_le hj]

/-- Evaluation on all four prefix indicators yields the original
operation if its low output is zero. -/
theorem recover {W : Quad → Oracle} (h : Causal W) (k : ℕ) (X : Quad)
    (hz : ∀ n < k, W X n = false) :
    interpolate (table W) (code k ∘ X) = W X := by
  funext n
  rw [interpolate_code, table_value h]
  split
  · rfl
  · exact (hz n (by omega)).symm

theorem coded_switch {W : Quad → Oracle} (h : Causal W) (k : ℕ) (X : Quad)
    (j : Fin 4) (hw : W X = ox (X 0) (X j)) (hl : ∀ n < k, X 0 n = X j n) :
    Small k (code k ∘ X) ∧ Prefix k (code k ∘ X) (interpolate (table W)) ∧
    interpolate (table W) (code k ∘ X) = ox (X 0) (X j) := by
  refine ⟨small_code k X, prefix_code _ _ _, (recover h k X ?_).trans hw⟩
  intro n hn
  simp [hw, ox, hl n hn]

end Elementary.Interpolation
