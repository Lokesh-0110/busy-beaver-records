import Robust.StackBackCore

/-!
# Deterministic oracle Turing machines

Each work tape is two-way infinite with symbols blank, zero and one.
The head scans the first cell of the right list. Both lists are padded
implicitly with blanks, including when the head moves beyond the visited
region. Blanks inside either list are ordinary tape symbols.

A separate, initially empty query tape is written from left to right.
A query branches on the oracle bit and clears that tape. The list storing
the buffer is reversed, so each emit writes one symbol in constant time.
All tape addresses are literals in a finite program.
-/

namespace Robust.Classic

abbrev Cell := Option Bool

structure Tape where
  left : List Cell
  right : List Cell
  deriving Repr, DecidableEq

instance : Inhabited Tape := ⟨⟨[],[]⟩⟩

def Tape.scan (t : Tape) := t.right.headD none

def Tape.write (t : Tape) (b : Cell) : Tape := ⟨t.left, b :: t.right.tail⟩

def Tape.moveL (t : Tape) : Tape := ⟨t.left.tail, t.left.headD none :: t.right⟩

def Tape.moveR (t : Tape) : Tape := ⟨t.right.headD none :: t.left, t.right.tail⟩

def put : Nat → Tape → List Tape → List Tape
  | 0, w, [] => [w]
  | 0, w, _ :: ws => w :: ws
  | i+1, w, [] => default :: put i w []
  | i+1, w, v :: ws => v :: put i w ws

@[simp] theorem get_put (i : Nat) (w : Tape) (ws : List Tape) :
    (put i w ws).getD i default = w := by
  induction i generalizing ws with
  | zero => cases ws <;> rfl
  | succ i ih => cases ws <;> exact ih _

theorem get_put_other (i j : Nat) (w : Tape) (ws : List Tape) (hne : j ≠ i) :
    (put i w ws).getD j default = ws.getD j default := by
  induction i generalizing j ws with
  | zero =>
    cases j with
    | zero => contradiction
    | succ j => cases ws <;> rfl
  | succ i ih =>
    cases j with
    | zero => cases ws <;> rfl
    | succ j => cases ws <;> exact ih j _ (by omega)

structure Config where
  pc : Nat
  tapes : List Tape
  buffer : Word
  deriving Repr, DecidableEq

def initial (x : Word) : Config := ⟨0,[⟨[],x.map some⟩],[]⟩

def Config.read (s : Config) (i : Nat) : Tape := s.tapes.getD i default

def Config.putNext (s : Config) (i : Nat) (t : Tape) : Config :=
  ⟨s.pc + 1, put i t s.tapes, s.buffer⟩

inductive Instr where
  | halt (b : Bool)
  | jump (pc : Nat)
  | left (i : Nat)
  | right (i : Nat)
  | write (i : Nat) (b : Cell)
  | branch (i onBlank onZero onOne : Nat)
  | emit (b : Bool)
  | query (no yes : Nat)
  deriving Repr, DecidableEq

inductive Event where
  | stop (b : Bool)
  | tick (next : Config)

def branchTo (b : Cell) (empty onZero onOne : Nat) : Nat :=
  match b with
  | none => empty
  | some false => onZero
  | some true => onOne

def stepInstr (u : Instr) (D : Lang) (s : Config) : Event :=
  match u with
  | .halt b => .stop b
  | .jump pc => .tick { s with pc := pc }
  | .left i => .tick (s.putNext i (s.read i).moveL)
  | .right i => .tick (s.putNext i (s.read i).moveR)
  | .write i b => .tick (s.putNext i ((s.read i).write b))
  | .branch i a b c => .tick { s with pc := branchTo (s.read i).scan a b c }
  | .emit b => .tick ⟨s.pc+1,s.tapes,b::s.buffer⟩
  | .query no yes => .tick ⟨if D s.buffer.reverse then yes else no,s.tapes,[]⟩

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

abbrev State := Config × Option Bool

def tick (p : List Instr) (D : Lang) (s : State) : State :=
  match s.2 with
  | some _ => s
  | none => match step p D s.1 with
    | .stop b => (s.1, some b)
    | .tick t => (t, none)

end Robust.Classic
