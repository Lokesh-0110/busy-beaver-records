import Robust.Stack

/-!
# Structured blocks of stack instructions

Registers contain finite binary words, top bit first. The big-step rules
carry upper bounds including all jumps. A block exits by falling through
to its continuation. Loops incur one test even when their body never runs.
-/

namespace Robust.Low

abbrev Store := Nat → Word

def put (s : Store) (i : Nat) (w : Word) : Store :=
  fun j => if j = i then w else s j

def input (w : Word) : Store := put (fun _ => []) 0 w

@[simp] theorem put_same (s : Store) (i : Nat) (w : Word) : put s i w i = w := by
  simp [put]

@[simp] theorem put_other {s : Store} {i j : Nat} {w : Word} (h : j ≠ i) :
    put s i w j = s j := if_neg h

@[simp] theorem put_overwrite (s : Store) (i : Nat) (w v : Word) :
    put (put s i w) i v = put s i v := by
  funext j
  by_cases h : j = i <;> simp [put, h]

@[simp] theorem put_self (s : Store) (i : Nat) : put s i (s i) = s := by
  funext j
  by_cases h : j = i <;> simp [put, h]

theorem put_comm {i j : Nat} (h : j ≠ i) (s : Store) (w v : Word) :
    put (put s i w) j v = put (put s j v) i w := by
  funext k
  by_cases hk : k = j
  · subst k; simp [h]
  · simp [put, hk]

inductive Cmd where
  | skip
  | push (i : Nat) (b : Bool)
  | pop (i : Nat)
  | query (i j : Nat)
  | seq (a b : Cmd)
  | ifEmpty (i : Nat) (a b : Cmd)
  | ifOne (i : Nat) (a b : Cmd)
  | whileNonempty (i : Nat) (c : Cmd)
  deriving Repr

inductive Runs (D : Lang) : Cmd → Store → Store → Nat → Prop where
  | skip {s} : Runs D .skip s s 0
  | push {s i b} : Runs D (.push i b) s (put s i (b :: s i)) 1
  | pop {s i} : Runs D (.pop i) s (put s i (s i).tail) 1
  | query {s i j} : Runs D (.query i j) s (put s j (D (s i) :: s j)) 1
  | seq {a b s u t n m} : Runs D a s u n → Runs D b u t m → Runs D (.seq a b) s t (n+m)
  | empty {i a b s t n} : s i = [] → Runs D a s t n → Runs D (.ifEmpty i a b) s t (n+2)
  | nonempty {i a b s t n} : s i ≠ [] → Runs D b s t n → Runs D (.ifEmpty i a b) s t (n+2)
  | one {i a b s t n} : (s i).headD false = true → Runs D a s t n →
      Runs D (.ifOne i a b) s t (n+2)
  | zero {i a b s t n} : (s i).headD false = false → Runs D b s t n →
      Runs D (.ifOne i a b) s t (n+2)
  | done {i c s} : s i = [] → Runs D (.whileNonempty i c) s s 1
  | more {i c s u t n m} : s i ≠ [] → Runs D c s u n →
      Runs D (.whileNonempty i c) u t m → Runs D (.whileNonempty i c) s t (n+m+2)
  | weaken {c s t n m} : Runs D c s t n → n ≤ m → Runs D c s t m

end Robust.Low
