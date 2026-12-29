import Robust.ClassicBounds
import Robust.ClassicStep
import Robust.BlockCodeFP

/-!
# Simulating a fixed multitape program up to a unary time bound

The finite interpreter stops changing the configuration after the first
halt. At each stage the state fits in space linear in input length and
elapsed time. The two uses below are a polynomial clock and an unbounded
search for the first successful simulation.
-/
namespace Robust.Classic
open Low

def trace (p : List Instr) (D : Lang) (s : State) : Nat → State
  | 0 => s
  | n+1 => tick p D (trace p D s n)

private theorem trace_succ (p : List Instr) (D : Lang) (s : State) (n : Nat) :
    trace p D s (n+1) = trace p D (tick p D s) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [trace,ih,← trace]

private theorem stopped (p : List Instr) (D : Lang) (s : Config) (b : Bool) (n : Nat) :
    trace p D (s,some b) n = (s,some b) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [trace,ih]; rfl

theorem trace_correct (p : List Instr) (D : Lang) (s : Config) (n : Nat) :
    (trace p D (s,none) n).2 = execute p D s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [trace_succ,execute]
    simp only [tick]
    cases step p D s with
    | tick t => exact ih t
    | stop b => simp only [stopped]

variable {p : List Instr} {D : Lang} {c : Nat}

private theorem trace_space (h : ∀ s t, step p D s = .tick t → size t ≤ size s + c)
    (s : State) (n : Nat) : size (trace p D s n).1 ≤ size s.1 + n * c := by
  induction n with
  | zero => simp [trace]
  | succ n ih =>
    rw [trace,Nat.succ_mul]
    generalize trace p D s n = z at *
    obtain ⟨u,(_|b)⟩ := z
    · simp only [tick] at ih ⊢
      cases e : step p D u with
      | tick t => exact Nat.le_trans (h u t e) (by omega)
      | stop b => simp only; omega
    · simp only [tick] at ih ⊢
      omega

private theorem trace_bound (h : ∀ s t, step p D s = .tick t → size t ≤ size s + c)
    (x : Word) (n : Nat) :
    size (trace p D (initial x,none) n) ≤ 16*x.length + 2*(n*c) + 18 := by
  have sp := trace_space h (initial x,none) n
  have init : size (initial x) = 8*x.length+8 := by
    change size ((0 : Nat),[Tape.mk [] (x.map some)],([] : Word)) = _
    simp only [size_pair,size_word,size_nat,tapes_cons_size,tape_size,tapes_nil_size,
      List.length_nil,List.length_map]
    omega
  have small (v : State) : size v ≤ 2*size v.1 + 2 := by
    rcases v with ⟨s,(_|b)⟩ <;> rw [size_pair]
    · change 2*size s + 1 + 0 ≤ 2*size s + 2
      omega
    · exact Nat.le_refl _
  exact Nat.le_trans (small _) (by simp only at sp; omega)

private theorem bounded_run (h : ∀ s t, step p D s = .tick t → size t ≤ size s + c) :
    FP D (fun a : Word × Nat => run p D a.1 a.2) := by
  have init : FP D (fun x : Word => initial x) :=
    configFP.comp (.pair (.const 0) (.pair initialFP (.const [])))
  have ev : FP D (fun a : Word × Nat => trace p D (initial a.1,none) a.2) := by
    refine FP.iter (s := fun a i => trace p D (initial a.1,none) i) .snd
      (.pair (init.comp .fst) (.const none)) (fp_tick p) (by intros; rfl) ?_
    refine ⟨.add (.add (.mul (.fixed 16) .arg)
      (.mul (.fixed 2) (.mul .arg (.fixed c)))) (.fixed 18), ?_⟩
    rintro ⟨x,n⟩ i hi
    refine Nat.le_trans (trace_bound h x i) ?_
    simp only [Budget.eval,size_pair,size_word,size_nat]
    have := Nat.mul_le_mul_right c (by omega : i ≤ 2*x.length+1+n)
    omega
  exact (FP.snd.comp ev).congr fun a => trace_correct p D _ _

private theorem answer : FP D (fun o : Option Bool => o.getD false) :=
  .recode (fun o => pack o) .head (fun _ => rfl) (by rintro (_|b) <;> rfl)

theorem runFP (p : List Instr) : FP D (fun a : Word × Nat => run p D a.1 a.2) := by
  obtain ⟨c,h⟩ := step_size p
  exact bounded_run (h D)

theorem poly_to_stacks {X : Lang} (h : Poly X D) : Stack.HaltsPoly X D := by
  obtain ⟨p,k,halt⟩ := h
  have f : FP D X := by
    refine (answer.comp ((runFP p).comp (.pair .ident (FP.pow k)))).congr ?_
    intro x
    rw [halt]
    rfl
  exact f.stack

theorem turing_to_stacks {X : Lang} (h : Turing X D) : Stack.Turing X D := by
  obtain ⟨p,halt⟩ := h
  refine FP.search (f := run p D) (runFP p) halt ?_
  intro x t b hit
  obtain ⟨u,hu⟩ := halt x
  exact Option.some.inj ((mono p D x t (max t u) b (Nat.le_max_left _ _) hit).symm.trans
    (mono p D x u (max t u) (X x) (Nat.le_max_right _ _) hu))

end Robust.Classic
