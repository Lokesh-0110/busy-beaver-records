import Std

/-!
# The address-space obstruction

An oracle given a growing address tape can select a bit from an arbitrarily
large finite block. To make all those selections from one shorter transcript
would require an injection from a larger Boolean cube to a smaller one.
Both the choice of block and the two countable families of translations are
made *before* the base oracles are chosen.
-/

namespace Sep

/-- The number of oracle positions covered at level `n`. -/
def tier (n : Nat) : Nat := 2 ^ (2 ^ (2 ^ n))

theorem tier_pos (n : Nat) : 0 < tier n := Nat.pow_pos (by decide)

theorem tier_mono {i j : Nat} (h : i ≤ j) : tier i ≤ tier j :=
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by decide) h))

theorem le_tier (n : Nat) : n ≤ tier n :=
  Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.le_trans
    (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.le_of_lt Nat.lt_two_pow_self))

private theorem tier_lt {i j : Nat} (h : i < j) : tier i < tier j :=
  Nat.pow_lt_pow_of_lt (by decide) (Nat.pow_lt_pow_of_lt (by decide)
    (Nat.pow_lt_pow_of_lt (by decide) h))

private theorem twice_le_exp (n : Nat) : 2 * n ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    have : 0 < 2 ^ n := Nat.pow_pos (by decide)
    omega

/-- We may start beyond any fixed cylinder and still beat any linear
number of level increments. -/
theorem large_block (k K C : Nat) :
    ∃ n, k ≤ n ∧ tier (K + n * C) < tier (2 ^ n) := by
  let b := k + K + C + 1
  have hb : 2 * b ≤ 2 ^ b := twice_le_exp b
  refine ⟨b + b, by omega, tier_lt ?_⟩
  rw [Nat.pow_add]
  apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul hb hb)
  have h := Nat.mul_le_mul_left (2 * b) (show C + 1 ≤ 2 * b by omega)
  rw [Nat.mul_add, Nat.mul_one] at h
  rw [← Nat.two_mul]
  omega

/-- Position of the last set bit in a prefix of length `m`, defaulting to 0. -/
def lastTrue : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | m+1, Y => if Y m then m else lastTrue m Y

/-- Use a unary selector on a fresh block beginning at position `n`. -/
def addr (n : Nat) (Y : Nat → Bool) : Nat :=
  n + lastTrue (tier (2 ^ n)) (fun i => Y (n + i))

theorem lastTrue_congr (m : Nat) (X Y : Nat → Bool)
    (h : ∀ i, i < m → X i = Y i) : lastTrue m X = lastTrue m Y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [lastTrue, lastTrue, h m (by omega), ih (fun i hi => h i (by omega))]

theorem address_cont (n : Nat) (Y : Nat → Bool) :
    ∃ m, ∀ Y' : Nat → Bool, (∀ i, i < m → Y i = Y' i) → addr n Y = addr n Y' := by
  refine ⟨n + tier (2 ^ n), ?_⟩
  intro Y' h
  unfold addr
  exact congrArg (n + ·) (lastTrue_congr _ _ _ (fun i hi => h (n+i) (by omega)))

private theorem lastTrue_one {m b : Nat} (hb : b < m) :
    lastTrue m (fun i => decide (i = b)) = b := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : m = b
    · simp [lastTrue, h]
    · simp [lastTrue, h, ih (by omega)]

/-- Pack a finite Boolean prefix into the low bits of a natural number. -/
def pack : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | m+1, X => (X 0).toNat + 2 * pack m (fun i => X (i+1))

theorem pack_bound (m : Nat) (X : Nat → Bool) : pack m X < 2 ^ m := by
  induction m generalizing X with
  | zero => simp [pack]
  | succ m ih =>
    rw [pack, Nat.pow_succ]
    have := ih (fun i => X (i+1))
    have := (X 0).toNat_lt
    omega

theorem pack_bit (m : Nat) (X : Nat → Bool) (i : Nat) (hi : i < m) :
    (pack m X).testBit i = X i := by
  induction m generalizing X i with
  | zero => omega
  | succ m ih =>
    rw [pack]
    cases i with
    | zero =>
      rw [Nat.testBit_zero]
      cases X 0 <;> simp [Bool.toNat, Nat.add_mul_mod_self_left]
    | succ i =>
      rw [Nat.testBit_succ, Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (X 0).toNat_lt, Nat.zero_add]
      exact ih _ i (by omega)

/-- A direct finite pigeonhole argument. Remove the last input and reuse
its output as the replacement for the last output. -/
private theorem injection_bound {n m : Nat} (f : Nat → Nat)
    (hf : ∀ i, i < n → f i < m)
    (hinj : ∀ i j, i < n → j < n → f i = f j → i = j) : n ≤ m := by
  induction m generalizing n f with
  | zero =>
    by_cases h : n = 0
    · omega
    · have := hf 0 (by omega)
      omega
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      apply Nat.succ_le_succ
      apply ih (fun i => if f i = m then f n else f i)
      · intro i hi
        have h₁ := hf i (by omega)
        have h₂ := hf n (by omega)
        have h₃ : f i ≠ f n := fun h => (Nat.ne_of_lt hi) (hinj i n (by omega) (by omega) h)
        split <;> omega
      · intro i j hi hj h
        have h₁ : f i ≠ f n := fun h => (Nat.ne_of_lt hi) (hinj i n (by omega) (by omega) h)
        have h₂ : f j ≠ f n := fun h => (Nat.ne_of_lt hj) (hinj j n (by omega) (by omega) h)
        apply hinj i j (by omega) (by omega)
        split at h <;> split at h <;> omega

private theorem collision {M m : Nat} (h : m < M) (A : Nat → Nat → Bool) :
    ∃ x y b : Nat, b < M ∧ x.testBit b ≠ y.testBit b ∧
      ∀ i, i < m → A x i = A y i := by
  apply Classical.byContradiction
  intro hn
  have hle : 2 ^ M ≤ 2 ^ m := by
    apply injection_bound (fun x => pack m (A x)) (fun x _ => pack_bound _ _)
    intro x y hx hy hxy
    apply Nat.eq_of_testBit_eq
    intro b
    by_cases hb : b < M
    · apply Classical.byContradiction
      intro ne
      apply hn
      refine ⟨x, y, b, hb, ne, ?_⟩
      intro i hi
      rw [← pack_bit m (A x) i hi, ← pack_bit m (A y) i hi, hxy]
    · have e := Nat.pow_le_pow_right (by decide : 0 < 2) (show M ≤ b by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx e),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy e)]
  exact (Nat.not_le_of_lt (Nat.pow_lt_pow_of_lt (by decide : 1 < 2) h)) hle

private def mask (n a i : Nat) : Bool :=
  if i < n then false else a.testBit (i - n)

private theorem mask_bit (n a b : Nat) : mask n a (n+b) = a.testBit b := by
  rw [mask, if_neg (by omega), show n + b - n = b by omega]

private theorem select_bit (n : Nat) (Y : Nat → Bool) (b : Nat) (hb : b < tier (2 ^ n)) :
    ∃ j, addr n (fun s => Bool.xor (Y s) (mask n j s)) = n + b := by
  let M := tier (2 ^ n)
  let U := fun i => Bool.xor (Y (n+i)) (decide (i = b))
  refine ⟨pack M U, ?_⟩
  apply congrArg (n + ·)
  apply Eq.trans _ (lastTrue_one hb)
  apply lastTrue_congr
  intro i hi
  dsimp only
  rw [mask_bit, pack_bit M U i hi]
  simp [U, ← Bool.xor_assoc]

/-- For each candidate encoder, some pair of translations yields identical
short transcripts. A translation of the second oracle can direct the
selector to a position distinguishing that pair. -/
theorem counting (F : (Nat → Bool) → Nat → Bool) (k K C : Nat) :
    ∃ (n : Nat) (u v : Nat → Nat → Bool),
      (∀ a i, i < k → u a i = false) ∧ (∀ a i, i < k → v a i = false) ∧
      ∀ X Y : Nat → Bool, ∃ i i' j : Nat,
        (∀ t, t < tier (K+n*C) →
          F (fun s => Bool.xor (X s) (u i s)) t = F (fun s => Bool.xor (X s) (u i' s)) t) ∧
        (fun p => Bool.xor (X p) (u i p)) (addr n (fun s => Bool.xor (Y s) (v j s))) ≠
        (fun p => Bool.xor (X p) (u i' p)) (addr n (fun s => Bool.xor (Y s) (v j s))) := by
  obtain ⟨n, hkn, h⟩ := large_block k K C
  have hs : ∀ a i, i < k → mask n a i = false := by
    intro a i hi
    exact if_pos (Nat.lt_of_lt_of_le hi hkn)
  refine ⟨n, mask n, mask n, hs, hs, ?_⟩
  intro X Y
  obtain ⟨x, y, b, hb, hbit, same⟩ :=
    collision h (fun i => F (fun s => Bool.xor (X s) (mask n i s)))
  obtain ⟨j, hj⟩ := select_bit n Y b hb
  refine ⟨x, y, j, same, ?_⟩
  simp only [hj, mask_bit]
  exact fun he => hbit (Bool.xor_right_inj.mp he)

end Sep
