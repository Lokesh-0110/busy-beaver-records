import Robust.StackBackCore
import Robust.TapeModel

/-!
# Simulating stack instructions on ordinary work tapes

Store the stack with its top immediately right of the head and with
nothing to the left. Crossing the blank on the left while writing a bit
pushes that bit. Erasing the immediate right cell pops a bit. A query
is evaluated first and only then is its answer pushed, so the source
and destination of a query are allowed to be the same tape.

The compiled program reserves five positions per instruction. Only
three transitions are used on any execution path through such a block.
-/

namespace Robust.TM.StackSimulation

def block (pc : Nat) (cmd : Stack.Instr) (off : Nat) : Instr :=
  match cmd, off with
  | .halt b, 0 => .halt b
  | .jump j, 0 => .jump (5*j)
  | .push i b, 0 => .left i b
  | .pop i, 0 => .erase i
  | .branch i a b c, 0 => .branch i (5*a) (5*b) (5*c)
  | .query i _, 0 => .query i (5*pc+1) (5*pc+3)
  | .query _ j, 1 => .left j false
  | .query _ j, 3 => .left j true
  | _, _ => .jump (5*(pc+1))

def compile (p : List Stack.Instr) : List Instr :=
  List.ofFn fun i : Fin (5 * p.length) =>
    let pc := i.val / 5
    block pc (p.getD pc (.jump pc)) (i.val % 5)

theorem fetch {p : List Stack.Instr} {pc off : Nat} {cmd : Stack.Instr}
    (hp : pc < p.length) (h : p.getD pc (.jump pc) = cmd) (small : off < 5)
    (fallback : Instr) :
    (compile p).getD (5*pc+off) fallback = block pc cmd off := by
  unfold compile
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega),
      Option.getD_some, List.getElem_ofFn]
  change block ((5*pc+off)/5) (p.getD _ _) ((5*pc+off)%5) = _
  rw [show (5*pc+off)/5 = pc by omega, show (5*pc+off)%5 = off by omega, h]

/-- The top bit is the symbol immediately to the right of the head. -/
def image (s : Stack.Config) : Config :=
  ⟨5*s.pc, fun i => ⟨[],s.read i⟩⟩

theorem image_initial (w : Word) : image (Stack.initial w) = initial w := by
  unfold image initial
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i => simp [Stack.Config.read, Stack.initial, List.getD_eq_getElem?_getD]

theorem write_eq (s : Stack.Config) (i j : Nat) (w : Word) :
    {({image s with pc := j}.putNext i ⟨[],w⟩) with pc := 5*(s.pc+1)} =
      image (s.putNext i w) := by
  simp only [image, Config.putNext, Stack.Config.putNext]
  congr 1
  funext k
  by_cases h : k = i
  · subst k; simp only [if_true, Stack.Config.read, Stack.get_put]
  · simp only [if_neg h, Stack.Config.read, Stack.get_put_other i k _ _ h]

theorem instr_at {p : List Stack.Instr} {pc : Nat} {cmd : Stack.Instr}
    (hp : pc < p.length) (h : p.getD pc (.jump pc) = cmd) (off : Nat) (small : off < 5)
    (D : Lang) (s : Config) (eq : s.pc = 5*pc+off) :
    step (compile p) D s = stepInstr (block pc cmd off) D s := by
  unfold step
  rw [eq,fetch hp h small]

private theorem outside (p : List Stack.Instr) (D : Lang) (s : Stack.Config)
    (hs : p.length ≤ s.pc) (t : Nat) : Stack.execute p D s t = none := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Stack.execute, Stack.step, List.getD_eq_getElem?_getD, List.getElem?_eq_none hs]
    exact ih

theorem simulate (p : List Stack.Instr) (D : Lang) (s : Stack.Config) (t u : Nat)
    (b : Bool) (hu : 3*t ≤ u) (hs : Stack.execute p D s t = some b) :
    execute (compile p) D (image s) u = some b := by
  induction t generalizing s u with
  | zero => contradiction
  | succ t ih =>
    have hp : s.pc < p.length := by
      apply Nat.lt_of_not_ge
      intro h
      rw [outside p D s h] at hs
      contradiction
    obtain ⟨u, rfl⟩ : ∃ n, u = n+3 := ⟨u-3, by omega⟩
    rw [Stack.execute, Stack.step] at hs
    cases h : p.getD s.pc (.jump s.pc) with
    | halt a =>
      rw [h] at hs
      rw [execute, instr_at hp h 0 (by decide) _ _ rfl]
      exact hs
    | jump j =>
      rw [h] at hs
      rw [execute, instr_at hp h 0 (by decide) _ _ rfl]
      exact ih {s with pc := j} (u+2) (by omega) hs
    | push i a =>
      rw [h] at hs
      rw [execute, instr_at hp h 0 (by decide) _ _ rfl]
      simp only [block, stepInstr]
      rw [execute, instr_at hp h 1 (by decide) _ _ rfl]
      simp only [block, stepInstr]
      exact (congrArg (fun z => execute (compile p) D z (u+1)) (write_eq s i (5*s.pc) (a :: s.read i))).trans
        (ih (s.push i a) (u+1) (by omega) hs)
    | pop i =>
      rw [h] at hs
      rw [execute, instr_at hp h 0 (by decide) _ _ rfl]
      simp only [block, stepInstr]
      rw [execute, instr_at hp h 1 (by decide) _ _ rfl]
      simp only [block, stepInstr]
      exact (congrArg (fun z => execute (compile p) D z (u+1)) (write_eq s i (5*s.pc) (s.read i).tail)).trans
        (ih (s.putNext i (s.read i).tail) (u+1) (by omega) hs)
    | branch i e f g =>
      rw [h] at hs
      rw [execute, instr_at hp h 0 (by decide) _ _ rfl]
      simp only [block, stepInstr]
      change execute _ _ {image s with pc := branchTo (s.read i) (5*e) (5*f) (5*g)} (u+2) = _
      cases eq : s.read i with
      | nil =>
        simp only [eq] at hs
        exact ih {s with pc := e} (u+2) (by omega) hs
      | cons x xs =>
        cases x
        · simp only [eq] at hs
          exact ih {s with pc := f} (u+2) (by omega) hs
        · simp only [eq] at hs
          exact ih {s with pc := g} (u+2) (by omega) hs
    | query i j =>
      rw [h] at hs
      rw [execute, instr_at hp h 0 (by decide) _ _ rfl]
      simp only [block, stepInstr]
      change execute _ _ {image s with pc := if D (s.read i) then 5*s.pc+3 else 5*s.pc+1} (u+2) = _
      cases eq : D (s.read i)
      · simp only [eq, Bool.false_eq_true, if_false] at hs ⊢
        rw [execute, instr_at hp h 1 (by decide) _ _ rfl]
        simp only [block, stepInstr]
        rw [execute, instr_at hp h 2 (by decide) _ _ rfl]
        simp only [block, stepInstr]
        exact (congrArg (fun z => execute (compile p) D z u) (write_eq s j (5*s.pc+1) (false :: s.read j))).trans
          (ih (s.push j false) u (by omega) hs)
      · simp only [eq, if_true] at hs ⊢
        rw [execute, instr_at hp h 3 (by decide) _ _ rfl]
        simp only [block, stepInstr]
        rw [execute, instr_at hp h 4 (by decide) _ _ rfl]
        simp only [block, stepInstr]
        exact (congrArg (fun z => execute (compile p) D z u) (write_eq s j (5*s.pc+3) (true :: s.read j))).trans
          (ih (s.push j true) u (by omega) hs)


/-- The finite tape program is independent of the oracle and input. -/
theorem run_compile (e : Nat) (D : Lang) (w : Word) (t u : Nat) (b : Bool)
    (hu : 3*t ≤ u) (hs : Stack.run e D w t = some b) :
    run (compile (Stack.program e)) D w u = some b := by
  unfold run
  rw [← image_initial]
  exact simulate _ _ _ t u b hu hs

private theorem room (k : Nat) (w : Word) : 3 * clock k w ≤ clock (k+2) w := by
  rw [clock, clock, Nat.pow_add, Nat.mul_comm 3]
  exact Nat.mul_le_mul_left _ (Nat.le_trans (by decide : 3 ≤ 2^2)
    (Nat.pow_le_pow_left (by omega) _))

end Robust.TM.StackSimulation

namespace Robust.TM
open StackSimulation

theorem of_stack_poly {X D : Lang} (h : Stack.HaltsPoly X D) : Poly X D := by
  obtain ⟨e,k,h⟩ := h
  exact ⟨compile (Stack.program e), k+2, fun w => run_compile _ _ _ _ _ _ (room k w) (h w)⟩

theorem of_stack_turing {X D : Lang} (h : Stack.Turing X D) : Turing X D := by
  obtain ⟨e,h⟩ := h
  refine ⟨compile (Stack.program e), fun w => ?_⟩
  obtain ⟨t,ht⟩ := h w
  exact ⟨3*t, run_compile _ _ _ t _ _ (Nat.le_refl _) ht⟩

end Robust.TM
