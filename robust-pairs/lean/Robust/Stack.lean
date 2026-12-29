import Robust.Number
import Robust.Dialog

/-!
# Deterministic oracle stack machines

Each machine has a finite list of instructions. Its input is stack zero,
the remaining stacks start empty and the top of a stack is the first bit
of the word. Popping an empty stack leaves it empty. Branches inspect
without popping. The query instruction reads the entire source stack,
including the empty word, and pushes one answer bit on the target stack.

Every instruction costs a step, including queries and returns. A jump
outside the program loops forever. Clock exhaustion gives no answer. For
the total clocked version, absence of an answer is interpreted as false.
-/

namespace Robust.Stack

inductive Instr where
  | halt (b : Bool)
  | jump (pc : Nat)
  | push (i : Nat) (b : Bool)
  | pop (i : Nat)
  | branch (i onEmpty onZero onOne : Nat)
  | query (source target : Nat)
  deriving Repr, DecidableEq

/-! ## Program numbers -/

def encodeInstr : Instr → Nat
  | .halt false => joinNat 0 0
  | .halt true => joinNat 1 0
  | .jump pc => joinNat 2 pc
  | .push i false => joinNat 3 i
  | .push i true => joinNat 4 i
  | .pop i => joinNat 5 i
  | .branch i a b c => joinNat 6 (joinNat i (joinNat a (joinNat b c)))
  | .query i j => joinNat 7 (joinNat i j)

def decodeInstr (n : Nat) : Instr :=
  let (tag, arg) := unpair n
  match tag with
  | 0 => .halt false
  | 1 => .halt true
  | 2 => .jump arg
  | 3 => .push arg false
  | 4 => .push arg true
  | 5 => .pop arg
  | 6 =>
    let (i, abc) := unpair arg
    let (a, bc) := unpair abc
    let (b, c) := unpair bc
    .branch i a b c
  | _ => .query (unpair arg).1 (unpair arg).2

@[simp] theorem decode_encode (i : Instr) : decodeInstr (encodeInstr i) = i := by
  cases i with
  | halt b | push _ b => cases b <;> simp [encodeInstr, decodeInstr]
  | _ => simp [encodeInstr, decodeInstr]

private def pack : List Instr → Nat
  | [] => 0
  | i :: p => joinNat (encodeInstr i) (pack p)

private def unpack : Nat → Nat → List Instr
  | 0, _ => []
  | k+1, u =>
    let (v, w) := unpair u
    decodeInstr v :: unpack k w

def code (p : List Instr) : Nat := joinNat p.length (pack p)
def program (e : Nat) : List Instr := unpack (unpair e).1 (unpair e).2

@[simp] theorem program_code (p : List Instr) : program (code p) = p := by
  simp only [program, code, unpair_joinNat]
  induction p with
  | nil => rfl
  | cons i p ih => simp [unpack, pack, ih]

theorem program_surjective (p : List Instr) : ∃ e, program e = p :=
  ⟨code p, program_code p⟩

theorem program_length_le (e : Nat) : (program e).length ≤ e := by
  have len (k u : Nat) : (unpack k u).length = k := by
    induction k generalizing u with
    | zero => rfl
    | succ k ih => simp [unpack, ih]
  rw [program, len]
  exact (unpair_bounds e).1

/-! ## Execution -/

/-- A finite list stores the initialised part of the otherwise empty
stack array. Vacant positions are allocated on demand. -/
def put : Nat → Word → List Word → List Word
  | 0, w, [] => [w]
  | 0, w, _ :: ws => w :: ws
  | i+1, w, [] => [] :: put i w []
  | i+1, w, v :: ws => v :: put i w ws

@[simp] theorem get_put (i : Nat) (w : Word) (ws : List Word) :
    (put i w ws).getD i [] = w := by
  induction i generalizing ws with
  | zero => cases ws <;> rfl
  | succ i ih => cases ws <;> exact ih _

theorem get_put_other (i j : Nat) (w : Word) (ws : List Word) (hne : j ≠ i) :
    (put i w ws).getD j [] = ws.getD j [] := by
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
  stacks : List Word
  deriving Repr

def initial (x : Word) : Config := ⟨0, [x]⟩

def Config.read (s : Config) (i : Nat) : Word := s.stacks.getD i []

def Config.putNext (s : Config) (i : Nat) (w : Word) : Config :=
  ⟨s.pc+1, put i w s.stacks⟩

def Config.push (s : Config) (i : Nat) (b : Bool) : Config :=
  s.putNext i (b :: s.read i)

inductive Event where
  | stop (b : Bool)
  | tick (next : Config)
  | request (word : Word) (target : Nat)

def step (p : List Instr) (s : Config) : Event :=
  match p.getD s.pc (.jump s.pc) with
  | .halt b => .stop b
  | .jump n => .tick { s with pc := n }
  | .push i b => .tick (s.push i b)
  | .pop i => .tick (s.putNext i (s.read i).tail)
  | .branch i a b c =>
    let n := match s.read i with
      | [] => a
      | false :: _ => b
      | true :: _ => c
    .tick { s with pc := n }
  | .query i j => .request (s.read i) j

def execute (p : List Instr) (O : Lang) (s : Config) : Nat → Option Bool
  | 0 => none
  | t+1 =>
    match step p s with
    | .stop b => some b
    | .tick s' => execute p O s' t
    | .request w i => execute p O (s.push i (O w)) t

def run (e : Nat) (O : Lang) (x : Word) (fuel : Nat) : Option Bool :=
  execute (program e) O (initial x) fuel

theorem execute_mono (p : List Instr) (O : Lang) (s : Config) (t u : Nat)
    (b : Bool) (le : t ≤ u) : execute p O s t = some b → execute p O s u = some b := by
  induction t generalizing s u with
  | zero => simp [execute]
  | succ t ih =>
    cases u with
    | zero => omega
    | succ u =>
      rw [execute, execute]
      cases step p s with
      | stop => exact id
      | tick | request => exact ih _ _ (Nat.le_of_succ_le_succ le)

theorem mono (e : Nat) (O : Lang) (x : Word) (t u : Nat) (b : Bool)
    (le : t ≤ u) : run e O x t = some b → run e O x u = some b :=
  execute_mono (program e) O (initial x) t u b le

/-! ## Replay as a pure strategy -/

/-- Replay the available answers in chronological order. On the first
unanswered query, give control back to the external dialogue. -/
def probe (p : List Instr) (s : Config) : Nat → Word → Bool × Word
  | 0, _ => (true, [])
  | t+1, h =>
    match step p s with
    | .stop b => (true, [b])
    | .tick s' => probe p s' t h
    | .request w i =>
      match h with
      | [] => (false, w)
      | a :: as => probe p (s.push i a) t as

def strategy (e k : Nat) : Strategy := fun x h =>
  probe (program e) (initial x) (clock k x) h.reverse

/-- Relate an arbitrary partly replayed transcript to the remaining
computation. Internal ticks spend no dialogue fuel. Each request consumes
one unit from both budgets. -/
theorem play_probe (p : List Instr) (O : Lang) (x : Word) (S : Strategy)
    (s : Config) (h : Word) (t u : Nat) (le : t ≤ u)
    (agrees : ∀ a : Word, S x (a ++ h) = probe p s t a.reverse) :
    play S O x h u = (execute p O s t).getD false := by
  have now : S x h = probe p s t [] := by simpa using agrees []
  induction t generalizing s h u with
  | zero =>
    cases u with
    | zero => rfl
    | succ u => simp [play, now, probe, execute]
  | succ t ih =>
    cases u with
    | zero => omega
    | succ u =>
      cases evt : step p s with
      | stop b => simp [play, now, probe, execute, evt]
      | tick s' =>
        have next (a : Word) : S x (a ++ h) = probe p s' t a.reverse := by
          rw [agrees, probe, evt]
        rw [execute, evt]
        exact ih s' h (u+1) (by omega) next (by simpa using next [])
      | request w i =>
        have next (a : Word) :
            S x (a ++ (O w :: h)) = probe p (s.push i (O w)) t a.reverse := by
          simpa [probe, evt] using agrees (a ++ [O w])
        simp only [play, now, probe, execute, evt, Bool.false_eq_true, if_false]
        exact ih _ _ u (Nat.le_of_succ_le_succ le) next (by simpa using next [])

theorem replay (e k : Nat) (O : Lang) (x : Word) :
    runS (strategy e k) O x (clock k x) = (run e O x (clock k x)).getD false := by
  apply play_probe (program e) O x _ (initial x) [] _ _ (Nat.le_refl _)
  intro a
  simp [strategy]


/-- Rewrite using this lemma before evaluating concrete examples, since
the enumeration uses large unary indices. -/
@[simp] theorem run_code (p : List Instr) (O : Lang) (x : Word) (t : Nat) :
    run (code p) O x t = execute p O (initial x) t := by
  rw [run, program_code]

/-- A single adaptive query suffices to return the oracle bit on the input. -/
theorem query_input (O : Lang) (x : Word) :
    run (code [.query 0 1, .branch 1 2 2 3, .halt false, .halt true]) O x 3 = some (O x) := by
  rw [run_code]
  change execute [.query 0 1, .branch 1 2 2 3, .halt false, .halt true] O ((initial x).push 1 (O x)) 2 = _
  cases O x <;> rfl

/-! ## Size bounds -/

/-- No stack exceeds the initial maximum length plus the number of ticks. -/
def Config.within (s : Config) (n : Nat) : Prop := ∀ i, (s.read i).length ≤ n

theorem initial_within (x : Word) : (initial x).within x.length := by
  intro i
  cases i with
  | zero => exact Nat.le_refl _
  | succ _ => exact Nat.zero_le _

theorem Config.within_put {s : Config} {n : Nat} (h : s.within n)
    (i : Nat) (w : Word) (hw : w.length ≤ n+1) : (s.putNext i w).within (n+1) := by
  intro j
  by_cases eq : j = i
  · subst j
    simpa only [putNext, read, get_put] using hw
  · simp only [putNext, read, get_put_other i j _ _ eq]
    exact Nat.le_succ_of_le (h _)

theorem Config.within_push {s : Config} {n : Nat} (h : s.within n)
    (i : Nat) (b : Bool) : (s.push i b).within (n+1) :=
  within_put h _ _ (Nat.succ_le_succ (h i))

theorem step_within {s s' : Config} {p : List Instr} {n : Nat} (h : s.within n)
    (next : step p s = .tick s') : s'.within (n+1) := by
  unfold step at next
  split at next <;> cases next
  · exact fun i => Nat.le_succ_of_le (h i)
  · exact Config.within_push h _ _
  · apply Config.within_put h
    rw [List.length_tail]
    exact Nat.le_succ_of_le (Nat.le_trans (Nat.sub_le _ _) (h _))
  · exact fun i => Nat.le_succ_of_le (h i)

theorem request_within {s : Config} {p : List Instr} {n i : Nat} {q : Word}
    (h : s.within n) (ask : step p s = .request q i) : q.length ≤ n := by
  unfold step at ask
  split at ask <;> cases ask
  exact h _

/-- In particular, the strategy cannot issue an extremely long query
during an otherwise short run. -/
theorem probe_length (p : List Instr) (s : Config) (n t : Nat) (h : Word)
    (hs : s.within n) : (probe p s t h).2.length ≤ n+t := by
  induction t generalizing s n h with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    rw [probe]
    cases e : step p s with
    | stop => exact Nat.succ_le_succ (Nat.zero_le _)
    | tick s' =>
      rw [show n+t.succ = n+1+t by omega]
      exact ih s' _ h (step_within hs e)
    | request q i =>
      cases h with
      | nil => exact Nat.le_trans (request_within hs e) (Nat.le_add_right _ _)
      | cons a as =>
        rw [show n+t.succ = n+1+t by omega]
        exact ih _ _ as (Config.within_push hs i a)

theorem strategy_length (e k : Nat) (x h : Word) :
    (strategy e k x h).2.length ≤ x.length + clock k x :=
  probe_length _ _ _ _ _ (initial_within x)

end Robust.Stack
