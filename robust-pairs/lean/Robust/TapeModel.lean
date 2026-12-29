import Robust.Oracle

/-!
# Deterministic multitape oracle machines

Each tape has a finite written interval of bits and blank cells at both ends.
Its head is at a gap inside or at the boundary of that interval. The lists
store the two portions in order of distance from the head. The machine can
inspect either neighbour, or write and cross one cell. A write can extend
the interval by one. Erasing is allowed at an endpoint, to keep the written
interval contiguous. To move across a bit unchanged, inspect it and write
it back while moving. The oracle sees the word from the head to the first
blank on the right. Querying leaves the tape intact.

A finite instruction list mentions only finitely many tape addresses.
The control state is an instruction address, with a self-loop on an
out-of-range jump. Timed deciders must actually halt within the clock.
-/

namespace Robust.TM

structure Tape where
  left : Word
  right : Word
  deriving Repr, DecidableEq

def Tape.writeLeft (t : Tape) (b : Bool) : Tape :=
  ⟨t.left.tail, b :: t.right⟩

def Tape.writeRight (t : Tape) (b : Bool) : Tape :=
  ⟨b :: t.left, t.right.tail⟩

def Tape.erase (t : Tape) : Tape :=
  if t.left = [] then ⟨[], t.right.tail⟩ else t

def Tape.eraseLeft (t : Tape) : Tape :=
  if t.right = [] then ⟨t.left.tail, []⟩ else t

abbrev Bank := Nat → Tape

structure Config where
  pc : Nat
  tapes : Bank

def initial (x : Word) : Config :=
  ⟨0, fun i => ⟨[], if i = 0 then x else []⟩⟩

def Config.putNext (s : Config) (i : Nat) (t : Tape) : Config :=
  ⟨s.pc + 1, fun j => if j = i then t else s.tapes j⟩

inductive Instr where
  | halt (b : Bool)
  | jump (pc : Nat)
  | left (i : Nat) (b : Bool)
  | right (i : Nat) (b : Bool)
  | erase (i : Nat)
  | eraseLeft (i : Nat)
  | branch (i onEmpty onZero onOne : Nat)
  | branchLeft (i onEmpty onZero onOne : Nat)
  | query (i no yes : Nat)
  deriving Repr, DecidableEq

inductive Event where
  | stop (b : Bool)
  | tick (next : Config)

def branchTo (w : Word) (empty onZero onOne : Nat) : Nat :=
  match w with
  | [] => empty
  | false :: _ => onZero
  | true :: _ => onOne

def stepInstr (u : Instr) (D : Lang) (s : Config) : Event :=
  match u with
  | .halt b => .stop b
  | .jump pc => .tick { s with pc := pc }
  | .left i b => .tick (s.putNext i ((s.tapes i).writeLeft b))
  | .right i b => .tick (s.putNext i ((s.tapes i).writeRight b))
  | .erase i => .tick (s.putNext i (s.tapes i).erase)
  | .eraseLeft i => .tick (s.putNext i (s.tapes i).eraseLeft)
  | .branch i a b c => .tick { s with pc := branchTo (s.tapes i).right a b c }
  | .branchLeft i a b c => .tick { s with pc := branchTo (s.tapes i).left a b c }
  | .query i no yes => .tick { s with pc := if D (s.tapes i).right then yes else no }

def step (p : List Instr) (D : Lang) (s : Config) : Event :=
  stepInstr (p.getD s.pc (.jump s.pc)) D s

def execute (p : List Instr) (D : Lang) (s : Config) : Nat → Option Bool
  | 0 => none
  | n+1 =>
    match step p D s with
    | .stop b => some b
    | .tick s' => execute p D s' n

def run (p : List Instr) (D : Lang) (x : Word) (t : Nat) :=
  execute p D (initial x) t

def Poly (X D : Lang) : Prop :=
  ∃ (p : List Instr) (k : Nat), ∀ x, run p D x (clock k x) = some (X x)

def Turing (X D : Lang) : Prop :=
  ∃ p : List Instr, ∀ x, ∃ t, run p D x t = some (X x)

theorem execute_mono (p : List Instr) (D : Lang) (s : Config) (t u : Nat)
    (b : Bool) (h : t ≤ u) : execute p D s t = some b → execute p D s u = some b := by
  induction t generalizing s u with
  | zero => simp [execute]
  | succ t ih =>
    cases u with
    | zero => omega
    | succ u =>
      rw [execute, execute]
      cases step p D s with
      | stop => exact id
      | tick => exact ih _ _ (Nat.le_of_succ_le_succ h)

theorem mono (p : List Instr) (D : Lang) (x : Word) (t u : Nat)
    (b : Bool) (h : t ≤ u) : run p D x t = some b → run p D x u = some b :=
  execute_mono p D (initial x) t u b h

end Robust.TM
