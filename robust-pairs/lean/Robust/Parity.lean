import Robust.Baire

/-!
# One choice algorithm from many shared-oracle reductions

The main definability result allows arbitrary shared languages. We exploit
this by putting the two input words on the input tape and storing just two
bits, an activation flag and a masked parity bit, in the shared oracle.
The proof does not require the stronger tally-oracle statement.
-/

namespace Robust

abbrev Word := List Bool
abbrev Lang := Word → Bool

/-- Double each data bit with a leading true, terminate with false, and
append the remaining input. -/
def marked : Word → Word → Word
  | [], rest => false :: rest
  | b :: x, rest => true :: b :: marked x rest

def splitMark : Word → Word × Word
  | true :: b :: bs =>
    let p := splitMark bs
    (b :: p.1, p.2)
  | false :: rest => ([], rest)
  | _ => ([], [])

def left (w : Word) : Word := (splitMark w).1
def right (w : Word) : Word := (splitMark (splitMark w).2).1

def encode (x y : Word) (n : Nat) : Word :=
  marked x (marked y (List.replicate n false))

@[simp] theorem splitMark_marked (x rest : Word) : splitMark (marked x rest) = (x, rest) := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [marked, splitMark, ih]

@[simp] theorem left_encode (x y : Word) (n : Nat) : left (encode x y n) = x := by
  simp [left, encode]

@[simp] theorem right_encode (x y : Word) (n : Nat) : right (encode x y n) = y := by
  simp [right, encode]

theorem marked_length (x rest : Word) :
    (marked x rest).length = 2 * x.length + 1 + rest.length := by
  induction x with
  | nil => simp [marked, Nat.add_comm]
  | cons b x ih =>
    simp only [marked, List.length_cons, ih]
    omega

theorem encode_length (x y : Word) (n : Nat) :
    (encode x y n).length = 2 * (x.length + y.length) + 2 + n := by
  simp only [encode, marked_length, List.length_replicate]
  omega

theorem le_encode_length (x y : Word) (n : Nat) : n ≤ (encode x y n).length := by
  rw [encode_length]
  omega

def target (A active : Lang) (w : Word) : Bool := active w && A (left w)

def parityOracle (A B active : Lang) : Lang
  | [] => false
  | false :: w => active w
  | true :: w => active w && (A (left w) != B (right w))

/-- One extra active input w, with proposed parity p. -/
def patch (F : Lang) (w : Word) (p : Bool) (q : Word) : Bool :=
  if q = false :: w then true else if q = true :: w then p else F q

theorem target_left (A B active : Lang) (w : Word) :
    target A active w = (parityOracle A B active (false :: w) && A (left w)) := rfl

theorem target_right (A B active : Lang) (w : Word) :
    target A active w = (parityOracle A B active (false :: w) &&
      (parityOracle A B active (true :: w) != B (right w))) := by
  simp only [target, parityOracle]
  cases active w <;> cases A (left w) <;> cases B (right w) <;> rfl

theorem patch_correct (A B active : Lang) (w : Word) :
    patch (parityOracle A B active) w (A (left w) != B (right w)) =
      parityOracle A B (fun u => if u = w then true else active u) := by
  funext q
  cases q with
  | nil => simp [patch, parityOracle]
  | cons b u =>
    by_cases h : u = w
    · subst u
      cases b <;> simp [patch, parityOracle]
    · cases b <;> simp [patch, parityOracle, h]

/-- Pointwise correctness on each activation language yields one index and
one finite table working for all pairs of inputs. The two invocations are
ordinary clocked runs, so both have well-defined outputs even though only
one parity is guaranteed to be correct. -/
theorem uniform {D A B : Lang} (run : Nat → Lang → Lang → Word → Bool)
    (locality : ∀ e Z w, ∃ n, ∀ Z' : Lang, (∀ q : Word, q.length < n → Z' q = Z q) →
      run e D Z' w = run e D Z w)
    (cover : ∀ active : Lang, ∃ e, ∀ w,
      run e D (parityOracle A B active) w = target A active w) :
    ∃ (e n : Nat) (F : Lang), (∀ q : Word, n+1 ≤ q.length → F q = false) ∧
      ∀ x y, Good (A x) (B y)
        (answers (run e D (patch F (encode x y n) false) (encode x y n))
                 (run e D (patch F (encode x y n) true) (encode x y n))) := by
  classical
  -- Coordinate i stores the flags for words of length i. Agreement of
  -- coordinates below n thus implies agreement on all short words.
  let flags (s : Nat → Lang) : Lang := fun w => s w.length w
  let ok (e : Nat) (s : Nat → Lang) :=
    ∀ w, run e D (parityOracle A B (flags s)) w = target A (flags s) w
  have bad : ∀ e s, ¬ ok e s → ∃ n : Nat, ∀ t : Nat → Lang,
      (∀ j, j < n → t j = s j) → ¬ ok e t := by
    intro e s fail
    obtain ⟨w, hw⟩ := Classical.not_forall.mp fail
    obtain ⟨r, hr⟩ := locality e (parityOracle A B (flags s)) w
    refine ⟨max (w.length+1) r, ?_⟩
    intro t ht htGood
    have agree (u : Word) (hu : u.length < max (w.length+1) r) : flags t u = flags s u :=
      congrFun (ht u.length hu) u
    have same : ∀ q : Word, q.length < r →
        parityOracle A B (flags t) q = parityOracle A B (flags s) q := by
      intro q hq
      cases q with
      | nil => rfl
      | cons b u =>
        have small : u.length < max (w.length+1) r := by
          simp only [List.length_cons] at hq
          omega
        cases b <;> simp only [parityOracle, agree u small]
    apply hw
    rw [← hr _ same, htGood w]
    simp only [target, agree w (Nat.le_max_left (w.length+1) r)]
  obtain ⟨e, n, s, good⟩ := cylinder (α := fun _ => Lang) ok (fun s => cover (flags s)) bad
  let base : Lang := fun q => if q.length < n then flags s q else false
  let F := parityOracle A B base
  refine ⟨e, n, F, ?_, ?_⟩
  · intro q hq
    cases q with
    | nil => rfl
    | cons b u =>
      simp only [List.length_cons] at hq
      have hu : ¬u.length < n := by omega
      cases b <;> simp [F, parityOracle, base, hu]
  intro x y
  let w := encode x y n
  have hw : n ≤ w.length := le_encode_length x y n
  let t : Nat → Lang := fun i => if i < n then s i else fun q => decide (q = w)
  have agree : ∀ i, i < n → t i = s i := fun i hi => if_pos hi
  have eq : flags t = fun u => if u = w then true else base u := by
    funext u
    by_cases h : u = w
    · subst u
      simp [flags, t, Nat.not_lt.mpr hw]
    · by_cases hu : u.length < n <;> simp [flags, t, base, hu, h]
  have correct := good t agree w
  have hl : left w = x := left_encode x y n
  have hr : right w = y := right_encode x y n
  rw [eq, ← patch_correct, target, if_pos rfl, hl, hr, Bool.true_and] at correct
  apply answers_good
  change (if A x != B y then run e D (patch F w true) w else run e D (patch F w false) w) = A x
  change run e D (patch F w (A x != B y)) w = A x at correct
  cases hp : (A x != B y) <;> rw [hp] at correct <;> exact correct

end Robust
