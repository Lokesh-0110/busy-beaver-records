import Robust.Parity

/-!
# Clocked oracle dialogues

A strategy chooses its next action from the input and a transcript of
oracle replies, most recent first. Each query appends exactly one bit to
that transcript. The proofs here are independent of time bounds on the
pure strategy.
-/

namespace Robust

def clock (k : Nat) (w : Word) := (w.length + 2) ^ k

def sumL (A B : Lang) : Lang
  | [] => false
  | false :: w => A w
  | true :: w => B w

/-- A true tag terminates with the head bit, a false tag asks the oracle. -/
abbrev Strategy := Word → Word → Bool × Word

def play (S : Strategy) (O : Lang) (x h : Word) : Nat → Bool
  | 0 => false
  | k + 1 =>
    let p := S x h
    if p.1 then p.2.headD false else play S O x (O p.2 :: h) k

def runS (S : Strategy) (O : Lang) (x : Word) (k : Nat) : Bool :=
  play S O x [] k

/-- One finite run uses only words of bounded length. This is true for
adaptive queries because equal answers give equal future transcripts. -/
theorem play_local (S : Strategy) (O : Lang) (x h : Word) (k : Nat) :
    ∃ n, ∀ O' : Lang, (∀ q : Word, q.length < n → O' q = O q) →
      play S O' x h k = play S O x h k := by
  induction k generalizing h with
  | zero => exact ⟨0, fun _ _ => rfl⟩
  | succ k ih =>
    let q := (S x h).2
    obtain ⟨n, hn⟩ := ih (O q :: h)
    refine ⟨max (q.length+1) n, ?_⟩
    intro O' agree
    simp only [play]
    split
    · rfl
    · rw [agree q (Nat.le_max_left _ _)]
      exact hn O' fun w hw => agree w (Nat.lt_of_lt_of_le hw (Nat.le_max_right _ _))

theorem runS_local (S : Strategy) (O : Lang) (x : Word) (k : Nat) :
    ∃ n, ∀ O' : Lang, (∀ q : Word, q.length < n → O' q = O q) →
      runS S O' x k = runS S O x k :=
  play_local S O x [] k

theorem runS_sum_local (S : Strategy) (D Z : Lang) (x : Word) (k : Nat) :
    ∃ n, ∀ Z' : Lang, (∀ q : Word, q.length < n → Z' q = Z q) →
      runS S (sumL D Z') x k = runS S (sumL D Z) x k := by
  obtain ⟨n, hn⟩ := runS_local S (sumL D Z) x k
  refine ⟨n, ?_⟩
  intro Z' agree
  apply hn
  intro q hq
  match q with
  | [] => rfl
  | false :: w => rfl
  | true :: w => exact agree w (Nat.lt_of_succ_lt hq)

/-- Service an empty or shared query immediately. Ask for a choice only
when both queries are private. False advances the left machine. -/
def service (Z : Lang) (f : Word → Word → Bool × Bool) : Word → Word → Bool × Bool
  | [], _ => (false, false)
  | true :: q, _ => (false, Z q)
  | false :: _, [] => (true, false)
  | false :: _, true :: r => (true, Z r)
  | false :: q, false :: r => f q r

theorem service_good {A B : Lang} {f : Word → Word → Bool × Bool}
    (hf : ∀ u v, Good (A u) (B v) (f u v)) (Z : Lang) (q r : Word) :
    Good (sumL A Z q) (sumL B Z r) (service Z f q r) := by
  match q, r with
  | [], _ => exact Or.inl rfl
  | true :: _, _ => exact Or.inl rfl
  | false :: _, [] => exact Or.inr rfl
  | false :: _, true :: _ => exact Or.inr rfl
  | false :: q, false :: r => exact hf q r

/-- A bounded loop with left and right histories u,v and remaining clocks
m,n. Each recursive step consumes one clock tick and adds one reply to
the corresponding history. An exhausted clock returns the default bit. -/
def raceLoop (S T : Strategy) (Z : Lang) (f : Word → Word → Bool × Bool)
    (x u v : Word) (m n : Nat) : Nat → Bool
  | 0 => false
  | k + 1 =>
    if m = 0 ∨ n = 0 then false else
    let p := S x u
    let q := T x v
    if p.1 then p.2.headD false else
    if q.1 then q.2.headD false else
    let a := service Z f p.2 q.2
    if a.1 then raceLoop S T Z f x u (a.2 :: v) m (n - 1) k
    else raceLoop S T Z f x (a.2 :: u) v (m - 1) n k

def race (S T : Strategy) (Z : Lang) (f : Word → Word → Bool × Bool)
    (x : Word) (m n : Nat) : Bool :=
  raceLoop S T Z f x [] [] m n (m+n+1)

theorem raceLoop_correct {S T : Strategy} {A B Z : Lang}
    {f : Word → Word → Bool × Bool} {x u v : Word} {m n k : Nat}
    (hf : ∀ u v, Good (A u) (B v) (f u v))
    (h : play S (sumL A Z) x u m = play T (sumL B Z) x v n)
    (bound : m+n < k) :
    raceLoop S T Z f x u v m n k = play S (sumL A Z) x u m := by
  induction k generalizing u v m n with
  | zero => omega
  | succ k ih =>
    cases m with
    | zero => simp [raceLoop, play]
    | succ m =>
      cases n with
      | zero =>
        rw [h]
        simp [raceLoop, play]
      | succ n =>
        simp only [raceLoop, Nat.succ_ne_zero, or_self, if_false, Nat.add_sub_cancel]
        by_cases hs : (S x u).1 = true
        · simp [play, hs]
        by_cases ht : (T x v).1 = true
        · rw [h]
          simp [play, hs, ht]
        have hs' : play S (sumL A Z) x u (m+1) =
            play S (sumL A Z) x (sumL A Z (S x u).2 :: u) m := by
          simp [play, hs]
        have ht' : play T (sumL B Z) x v (n+1) =
            play T (sumL B Z) x (sumL B Z (T x v).2 :: v) n := by
          simp [play, ht]
        rw [if_neg hs, if_neg ht]
        rcases service_good hf Z (S x u).2 (T x v).2 with leftStep | rightStep
        · rw [leftStep, hs']
          exact ih (hs'.symm.trans h) (by omega)
        · rw [rightStep]
          exact ih (h.trans ht') (by omega)

theorem race_correct {S T : Strategy} {A B Z : Lang}
    {f : Word → Word → Bool × Bool} {x : Word} {m n : Nat}
    (hf : ∀ u v, Good (A u) (B v) (f u v))
    (h : runS S (sumL A Z) x m = runS T (sumL B Z) x n) :
    race S T Z f x m n = runS S (sumL A Z) x m :=
  raceLoop_correct hf h (Nat.lt_succ_self _)

end Robust
