module
public import Elementary.Stacks
public import Elementary.Program

/-! # Compiling time-bounded binary stacks into elementary programs

The compiler reads the finite instruction table, translates every
transition to a constant arithmetic expression, then iterates with
an explicit configuration bound. The use of a cap does not affect
any genuine computation. No program index or use bound depends on
the oracle.
-/

@[expose] public section
open OAI.TuringRigidity

namespace Elementary.Stack.Compiler

variable {q : ℕ}

def branch (x y a b : Prog) : Prog :=
  let e := Prog.bin 9 x y
  .bin 0 (.bin 1 e a) (.bin 1 (.bin 2 (.num 1) e) b)

theorem eval_branch (x y a b : Prog) (X : Oracle) (n : ℕ) :
    (branch x y a b).eval X n =
      if x.eval X n = y.eval X n then a.eval X n else b.eval X n := by
  by_cases h : x.eval X n = y.eval X n <;> simp [branch,Prog.eval,op,h]

def select (s : Prog) (f : Fin q → Prog) : List (Fin q) → Prog
  | [] => .num 0
  | i :: t => branch s (.num i.val) (f i) (select s f t)

theorem eval_select (s : Prog) (f : Fin q → Prog) (X : Oracle) (n : ℕ) {i : Fin q}
    (hi : s.eval X n = i.val) {l : List (Fin q)} (hl : i ∈ l) :
    (select s f l).eval X n = (f i).eval X n := by
  induction l with
  | nil => simp at hl
  | cons a l ih =>
    rw [select,eval_branch,hi,Prog.eval]
    by_cases h : i = a
    · subst a; simp
    · rw [ite_eq_right (fun hh => h (Fin.ext hh))]
      exact ih ((List.mem_cons.mp hl).resolve_left h)

def lookup (s : Prog) (f : Fin q → Prog) : Prog := select s f (List.finRange q)

theorem eval_lookup (s : Prog) (f : Fin q → Prog) (X : Oracle) (n : ℕ) {i : Fin q}
    (hi : s.eval X n = i.val) :
    (lookup s f).eval X n = (f i).eval X n :=
  eval_select _ _ _ _ hi (List.mem_finRange _)

def peek (s : Prog) (f : Option Bool → Prog) : Prog :=
  branch s (.num 0) (f none)
    (branch (.bin 4 (.bin 2 s (.num 1)) (.num 2)) (.num 0) (f (some false)) (f (some true)))

theorem eval_peek (s : Prog) (f : Option Bool → Prog) (X : Oracle) (n : ℕ) {w : Tape}
    (hs : s.eval X n = index w) :
    (peek s f).eval X n = (f w.head?).eval X n := by
  cases w with
  | nil => simp [peek, eval_branch,hs,index,Prog.eval]
  | cons b w =>
    rw [peek,eval_branch,eval_branch]
    simp only [Prog.eval,op,hs,index,List.head?_cons]
    cases b
    · simp only [Bool.toNat_false]
      rw [ite_eq_right (by omega),ite_eq_left (by omega)]
    · simp only [Bool.toNat_true]
      rw [ite_eq_right (by omega),ite_eq_right (by omega)]

def ask (s : Prog) (f : Bool → Prog) : Prog :=
  branch (.ask s) (.num 1) (f true) (f false)

theorem eval_ask (s : Prog) (f : Bool → Prog) (X : Oracle) (n : ℕ) :
    (ask s f).eval X n = (f (X (s.eval X n))).eval X n := by
  rw [ask,eval_branch,Prog.eval,Prog.eval]
  cases X (s.eval X n) <;> simp

def update (s : Prog) : Op → Prog
  | .stay => s
  | .pop => .bin 3 (.bin 2 s (.num 1)) (.num 2)
  | .push b => .bin 0 (.bin 0 (.bin 1 (.num 2) s) (.num 1)) (.num b.toNat)

theorem eval_update (s : Prog) (d : Op) (X : Oracle) (n : ℕ) {w : Tape}
    (hs : s.eval X n = index w) :
    (update s d).eval X n = index (d.act w) := by
  cases d with
  | stay => exact hs
  | pop =>
    cases w with
    | nil => simp [update,Prog.eval,op,hs,index,Op.act]
    | cons b w =>
      cases b <;> simp only [update,Prog.eval,op,hs,index,Op.act,List.tail_cons,
        Bool.toNat_true,Bool.toNat_false] <;> omega
  | push b => simp only [update,Prog.eval,op,hs,index,Op.act]

def fst (p : Prog) : Prog := .bin 7 p (.num 0)
def snd (p : Prog) : Prog := .bin 8 p (.num 0)
def pack (s l r t : Prog) : Prog := .bin 6 (.bin 6 s l) (.bin 6 r t)

def state := fst (fst .input)
def left := snd (fst .input)
def right := fst (snd .input)
def query := snd (snd .input)

theorem read_state (X : Oracle) (c : Config q) : state.eval X c.code = c.state.val := by
  simp [state,fst,Prog.eval,op,Config.code]
theorem read_left (X : Oracle) (c : Config q) : left.eval X c.code = index c.left := by
  simp [left,fst,snd,Prog.eval,op,Config.code]
theorem read_right (X : Oracle) (c : Config q) : right.eval X c.code = index c.right := by
  simp [right,fst,snd,Prog.eval,op,Config.code]
theorem read_query (X : Oracle) (c : Config q) : query.eval X c.code = index c.query := by
  simp [query,snd,Prog.eval,op,Config.code]

def exec (d : Command q) : Prog :=
  pack (.num d.next.val) (update left d.left) (update right d.right) (update query d.query)

theorem eval_exec (X : Oracle) (c : Config q) (d : Command q) :
    (exec d).eval X c.code = (c.act d).code := by
  simp only [exec,pack,Prog.eval,op,eval_update _ _ _ _ (read_left X c),
    eval_update _ _ _ _ (read_right X c),eval_update _ _ _ _ (read_query X c)]
  rfl

def step (M : Machine q) : Prog :=
  lookup state fun s => if (M.halt s).isSome then .input else
    peek left fun l => peek right fun r => peek query fun t =>
      ask query fun b => exec (M.instruction s l r t b)

theorem eval_step (M : Machine q) (X : Oracle) (c : Config q) :
    (step M).eval X c.code = (M.step X c).code := by
  rw [step,eval_lookup _ _ _ _ (read_state X c),Machine.step]
  split
  · rfl
  · rw [eval_peek _ _ _ _ (read_left X c), eval_peek _ _ _ _ (read_right X c),
      eval_peek _ _ _ _ (read_query X c),eval_ask,read_query,eval_exec]

def clock : Clock → Prog
  | .input => .input
  | .num n => .num n
  | .add a b => .bin 0 (clock a) (clock b)
  | .mul a b => .bin 1 (clock a) (clock b)
  | .exp a => .bin 5 (clock a) (.num 0)

theorem eval_clock (c : Clock) (X : Oracle) (i : ℕ) :
    (clock c).eval X i = c.val i := by
  induction c <;> simp_all [clock,Prog.eval,op,Clock.val]

def cap (q : ℕ) (c : Clock) : Clock :=
  let b := Clock.mul (.add (.add (.num q) .input) (.num 1)) (.exp (.mul (.num 2) c))
  .mul (.mul b b) (.mul b b)

def start (M : Machine q) : Prog := pack (.num M.initial.val) .input (.num 0) (.num 0)

theorem eval_start (M : Machine q) (X : Oracle) (i : ℕ) :
    (start M).eval X i = (M.start i).code := by
  simp [start,pack,Prog.eval,op,Machine.start,Config.code,index,index_input]

def run (M : Machine q) (c : Clock) : Prog :=
  .loop (clock c) (clock (cap q c)) (start M) (step M)

private theorem eval_iter (M : Machine q) (X : Oracle) (i n t C : ℕ) (ht : t ≤ n)
    (hc : ∀ j ≤ n, (M.run X i j).code < C) :
    (fun x => min ((step M).eval X x) C)^[t] (min (M.start i).code C) =
      (M.run X i t).code := by
  induction t with
  | zero =>
    have hs : (M.start i).code < C := hc 0 (Nat.zero_le _)
    rw [min_eq_left hs.le]
    rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',ih (by omega)]
    rw [eval_step,← show M.run X i (t+1) = M.step X (M.run X i t) from Function.iterate_succ_apply' _ _ _]
    exact min_eq_left (hc _ ht).le

theorem eval_run (M : Machine q) (c : Clock) (X : Oracle) (i : ℕ) :
    (run M c).eval X i = (M.run X i (c.val i)).code := by
  rw [run,Prog.eval,eval_clock,eval_clock,eval_start]
  exact eval_iter M X i (c.val i) _ _ le_rfl (fun j hj => M.code_bound X i j _ hj)

/-- A timed-out run returns false. -/
def compile (M : Machine q) (c : Clock) : Prog :=
  lookup (fst (fst (run M c))) fun s => .num ((M.halt s).getD false).toNat

theorem eval_compile (M : Machine q) (c : Clock) (X : Oracle) (i : ℕ) :
    (compile M c).output X i = (M.halt (M.run X i (c.val i)).state).getD false := by
  have he : (fst (fst (run M c))).eval X i = (M.run X i (c.val i)).state.val := by
    simp only [fst,Prog.eval,op,eval_run,Config.code,Nat.unpair_pair]
  rw [compile,Prog.output,eval_lookup _ _ _ _ he,Prog.eval]
  cases (M.halt (M.run X i (c.val i)).state).getD false <;> rfl

end Elementary.Stack.Compiler

namespace Elementary.Stack

theorem input_length_bound (i : ℕ) : (input i).length ≤ i := by
  have h (w : Tape) : w.length ≤ index w := by
    induction w with
    | nil => exact le_refl _
    | cons b w ih => rw [List.length_cons,index]; omega
  simpa only [index_input] using h (input i)

variable {q : ℕ}

/-- The machine decides A relative to X with a fixed elementary clock
on the input word length. The machine may diverge on other oracles. -/
def Machine.Decides (M : Machine q) (c : Clock) (A X : Oracle) :=
  ∀ i, ∃ t ≤ c.val (input i).length, M.halt (M.run X i t).state = some (A i)

theorem Machine.compile_correct (M : Machine q) (c : Clock) {A X : Oracle}
    (h : M.Decides c A X) : (Compiler.compile M c).output X = A := by
  funext i
  obtain ⟨t,ht,hh⟩ := h i
  rw [Compiler.eval_compile,M.stable X i t _ (ht.trans (c.mono (input_length_bound i))) hh]
  rfl

theorem Machine.elementary (M : Machine q) (c : Clock) {A X : Oracle}
    (h : M.Decides c A X) : ∃ f, EFun f ∧ f X = A :=
  ⟨_,⟨Compiler.compile M c,rfl⟩,M.compile_correct c h⟩

end Elementary.Stack
