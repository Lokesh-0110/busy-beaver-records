import Robust.Blocks
import Robust.Parity

/-!
# A four-colour split using bounded simulations

A stage with budget `n` tries at most `n` words and runs each simulation with
budget `n`. It waits until all words shorter than the block start have answers
and there is a diagonal witness in the block. Only the block number and start
have to be kept. Re-running a completed test with a larger budget retains
the answer to each previously settled query.
-/

namespace Robust

/-- All binary words strictly shorter than the given length. -/
def shortWords : Nat → List Word
  | 0 => []
  | s+1 =>
    let prev := shortWords s
    [] :: (prev.map (false :: ·) ++ prev.map (true :: ·))

@[simp] theorem mem_shortWords (w : Word) (s : Nat) :
    w ∈ shortWords s ↔ w.length < s := by
  induction s generalizing w with
  | zero => simp [shortWords]
  | succ s ih =>
    cases w with
    | nil => simp [shortWords]
    | cons b w => cases b <;> simp [shortWords, ih]

theorem shortWords_length (s : Nat) : (shortWords s).length + 1 = 2^s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [shortWords, List.length_cons, List.length_append, List.length_map, Nat.pow_succ]
    omega

/-- Use only whole layers of the binary tree fitting within this budget. -/
def words (n : Nat) : List Word := shortWords (n+1).log2

theorem words_length (n : Nat) : (words n).length ≤ n := by
  have h := Nat.log2_self_le (n := n+1) (Nat.succ_ne_zero n)
  rw [← shortWords_length] at h
  exact Nat.le_of_succ_le_succ h

theorem length_of_mem_words {w : Word} {n : Nat} (h : w ∈ words n) : w.length ≤ n := by
  have := (mem_shortWords w _).mp h
  have := Nat.log2_le_self (n+1)
  omega

theorem words_cover (w : Word) : ∃ t, ∀ n, t ≤ n → w ∈ words n := by
  refine ⟨2^(w.length+1), ?_⟩
  intro n hn
  exact (mem_shortWords _ _).mpr ((Nat.le_log2 (Nat.succ_ne_zero n)).mpr (Nat.le_succ_of_le hn))

/-- A fixed finite set of computations is eventually settled simultaneously. -/
private theorem all_settle (X : Lang) (cert : Word → Nat → Option Bool)
    (ce : ∀ w, ∃ t, ∀ u, t ≤ u → cert w u = some (X w)) (lst : List Word) :
    ∃ t, ∀ n, t ≤ n → ∀ w ∈ lst, cert w n = some (X w) := by
  induction lst with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨r, hr⟩ := ce a
    obtain ⟨t, ht⟩ := ih
    refine ⟨max r t, ?_⟩
    intro n hn w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hr n (by omega)
    · exact ht n (by omega) w hw

/-- Only a pair of different completed outputs witnesses an error. -/
def conflict (a b : Option Bool) : Bool :=
  match a, b with
  | some u, some v => u != v
  | _, _ => false

private theorem conflict_iff {a b : Option Bool} :
    conflict a b = true ↔ ∃ u v, a = some u ∧ b = some v ∧ u ≠ v := by
  cases a <;> cases b <;> simp [conflict]

/-- The first guard ensures the finite search covers *every* shorter word. -/
def doneAt (test : Nat → Word → Nat → Option Bool) (cert : Word → Nat → Option Bool)
    (k s n : Nat) : Bool :=
  let pool := words n
  decide (s ≤ (n+1).log2) &&
    (pool.all (fun w => decide (s ≤ w.length) || (cert w n).isSome) &&
     pool.any (fun w => decide (s ≤ w.length) && conflict (cert w n) (test (k/4) w n)))

variable (X : Lang) (test : Nat → Word → Nat → Option Bool) (family : Nat → Lang)
  (cert : Word → Nat → Option Bool)

theorem doneAt_iff (k s n : Nat) :
    doneAt test cert k s n = true ↔
    s ≤ (n+1).log2 ∧
    (∀ w : Word, w.length < s → ∃ b, cert w n = some b) ∧
    ∃ w ∈ words n, s ≤ w.length ∧
      ∃ a b, cert w n = some a ∧ test (k/4) w n = some b ∧ a ≠ b := by
  simp only [doneAt, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    Bool.or_eq_true, Option.isSome_iff_exists, conflict_iff]
  constructor
  · rintro ⟨cover, ready, witness⟩
    refine ⟨cover, ?_, witness⟩
    intro w hw
    have mem : w ∈ words n := (mem_shortWords w _).mpr (Nat.lt_of_lt_of_le hw cover)
    exact (ready w mem).resolve_left (Nat.not_le.mpr hw)
  · rintro ⟨cover, ready, witness⟩
    refine ⟨cover, ?_, witness⟩
    intro w _
    by_cases h : s ≤ w.length
    · exact .inl h
    · exact .inr (ready w (Nat.lt_of_not_ge h))

/-- Once the test indices and block start are fixed, a permanent witness
eventually appears in the finite pool and all the old answers are available. -/
theorem doneAt_eventual
    (ce : ∀ w, ∃ t, ∀ u, t ≤ u → cert w u = some (X w))
    (te : ∀ e w, ∃ t, ∀ u, t ≤ u → test e w u = some (family e w))
    (err : ∀ e s, ∃ w : Word, s ≤ w.length ∧ X w ≠ family e w) (k s : Nat) :
    ∃ t, ∀ n, t ≤ n → doneAt test cert k s n = true := by
  obtain ⟨w, hw, mismatch⟩ := err (k/4) s
  obtain ⟨a, ha⟩ := all_settle X cert ce (shortWords s)
  obtain ⟨b, hb⟩ := words_cover w
  obtain ⟨c, hc⟩ := ce w
  obtain ⟨d, hd⟩ := te (k/4) w
  refine ⟨max (max a b) (max c d), ?_⟩
  intro n hn
  have mem := hb n (by omega)
  apply (doneAt_iff test cert k s n).mpr
  have bounded := (mem_shortWords _ _).mp mem
  exact ⟨by omega, fun v hv => ⟨_, ha n (by omega) v ((mem_shortWords v s).mpr hv)⟩,
    w, mem, hw, _, _, hc n (by omega), hd n (by omega), mismatch⟩

/-- Keep the original answer on the chosen colour and return zero otherwise. -/
def mask (done : Nat → Nat → Nat → Bool) (X : Lang) (i : Nat) (w : Word) : Bool :=
  if (scan done w.length).1 % 4 = i then X w else false

/-- On each word, the union of the four masks recovers the input language. -/
theorem mask_union (done : Nat → Nat → Nat → Bool) (X : Lang) (w : Word) :
    ((mask done X 0 w || mask done X 1 w) || (mask done X 2 w || mask done X 3 w)) = X w := by
  have h : (scan done w.length).1 % 4 = 0 ∨ (scan done w.length).1 % 4 = 1 ∨
      (scan done w.length).1 % 4 = 2 ∨ (scan done w.length).1 % 4 = 3 := by omega
  rcases h with h | h | h | h <;> simp [mask, h]

theorem mask_ne
    (cs : ∀ w t b, cert w t = some b → b = X w)
    (ce : ∀ w, ∃ t, ∀ u, t ≤ u → cert w u = some (X w))
    (ts : ∀ e w t b, test e w t = some b → b = family e w)
    (te : ∀ e w, ∃ t, ∀ u, t ≤ u → test e w u = some (family e w))
    (err : ∀ e s, ∃ w : Word, s ≤ w.length ∧ X w ≠ family e w)
    (i : Nat) (hi : i < 4) (e : Nat) : mask (doneAt test cert) X i ≠ family e := by
  obtain ⟨s, n, finish, same⟩ := scan_hit (doneAt test cert)
    (doneAt_eventual X test family cert ce te err) (4*e+i)
  obtain ⟨_, _, w, mem, large, a, b, hA, hB, mismatch⟩ :=
    (doneAt_iff test cert _ _ _).mp finish
  have colour : (scan (doneAt test cert) w.length).1 % 4 = i := by
    rw [same _ large (length_of_mem_words mem)]
    omega
  rw [show (4*e+i)/4 = e by omega] at hB
  intro eq
  apply mismatch
  rw [cs _ _ _ hA, ts _ _ _ _ hB, ← eq, mask, if_pos colour]

/-- If a query is outside its mask then it can be answered immediately.
When both queries are in their masks, try the left computation first. -/
def pick (done : Nat → Nat → Nat → Bool) (cert : Word → Nat → Option Bool)
    (i j : Nat) (x y : Word) : Bool × Bool :=
  let n := max x.length y.length
  if (scan done x.length).1 % 4 = i then
    if (scan done y.length).1 % 4 = j then
      match cert x n with
      | some a => (false, a)
      | none => (true, (cert y n).getD false)
    else (true, false)
  else (false, false)

theorem pick_good
    (cs : ∀ w t b, cert w t = some b → b = X w)
    (cm : ∀ w t n b, t ≤ n → cert w t = some b → cert w n = some b)
    (i j : Nat) (op : i + 2 = j) (x y : Word) :
    Good (mask (doneAt test cert) X i x) (mask (doneAt test cert) X j y)
      (pick (doneAt test cert) cert i j x y) := by
  let done := doneAt test cert
  let n := max x.length y.length
  have older (w : Word) (small : w.length ≤ n)
      (gap : (scan done w.length).1 + 2 ≤ (scan done n).1) :
      cert w n = some (X w) := by
    obtain ⟨k, s, t, finish, hw, htn⟩ := scan_old done small gap
    obtain ⟨b, hb⟩ := ((doneAt_iff test cert k s t).mp finish).2.1 w hw
    exact (cs w t b hb) ▸ cm w t n b htn hb
  have hx : x.length ≤ n := Nat.le_max_left _ _
  have hy : y.length ≤ n := Nat.le_max_right _ _
  unfold pick mask
  by_cases a : (scan (doneAt test cert) x.length).1 % 4 = i
  · by_cases b : (scan (doneAt test cert) y.length).1 % 4 = j
    · simp only [a, b, if_true]
      cases h : cert x (max x.length y.length) with
      | some v => exact .inl (by simp [cs x _ v h])
      | none =>
        rcases scan_opposite done op hx hy a b with gap | gap
        · exact False.elim (Option.noConfusion (h.symm.trans (older x hx gap)))
        · have ready : cert y (max x.length y.length) = some (X y) := older y hy gap
          exact .inr (by simp [ready])
    · exact .inr (by simp [a, b])
  · exact .inl (by simp [a])

end Robust
