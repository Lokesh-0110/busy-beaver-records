module
public import Elementary.StackMoves
public import Elementary.StackIO

/-!
# Linking a finite fragment to a binary-stack decider

The machine follows the fragment's control states, then reads the top of the
left stack at the exit in one further step. Distinct absorbing states record
the two possible answers. The clock is converted from word index to input
length with the same bound for all oracles.
-/

@[expose] public section
open OAI.TuringRigidity
namespace Elementary.Stack

namespace Closing

abbrev States (P : Flow) := Option P.Q ⊕ Bool

variable {P : Flow} {q : ℕ} (e : States P ≃ Fin q)

def readout : States P → Option Bool
  | .inl _ => none
  | .inr b => some b

def execute (s : States P) (v : View) : Command q :=
  match s with
  | .inl (some a) =>
    let d := P.move a v
    ⟨e (.inl (P.jump a v)), d.l, d.r, d.z⟩
  | .inl none => ⟨e (.inr (v.l.getD false)), .stay, .stay, .stay⟩
  | .inr b => ⟨e (.inr b), .stay, .stay, .stay⟩

def machine : Machine q where
  initial := e (.inl (some P.entry))
  halt := fun s => readout (e.symm s)
  instruction := fun s l r z b => execute e (e.symm s) ⟨l,r,z,b⟩

def frame (s : Option P.Q) (w : Work) : Config q := ⟨e (.inl s), w.l, w.r, w.z⟩

theorem advance (X : Oracle) (a : P.Q) (w : Work) :
    (machine e).step X (frame e (some a) w) =
    frame e (P.jump a (w.peek X)) (w.act (P.move a (w.peek X))) := by
  simp only [Machine.step, machine, frame, Equiv.symm_apply_apply]
  rfl

theorem finish (X : Oracle) (b : Bool) (l : Tape) :
    (machine e).halt ((machine e).step X (frame e none ⟨tok b.toNat l, [], []⟩)).state =
      some b := by
  simp only [Machine.step, machine, frame, Equiv.symm_apply_apply, readout, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, Config.act, execute]
  cases b <;> rfl

/-- A path can carry unused time at its end. Extract the actual number of
machine transitions before the exit is reached. -/
theorem run_path {X : Oracle} {s : Option P.Q} {w v : Work} {n : ℕ}
    (h : P.Path X s w v n) :
    ∃ t ≤ n, ((machine e).step X)^[t] (frame e s w) = frame e none v := by
  induction h with
  | done => exact ⟨0, Nat.zero_le _, rfl⟩
  | more _ ih =>
    obtain ⟨t,ht,he⟩ := ih
    exact ⟨t+1, Nat.succ_le_succ ht, by rw [Function.iterate_succ_apply, advance, he]⟩

end Closing

theorem index_length (w : Tape) : index w + 1 < 2 ^ (w.length + 1) := by
  induction w with
  | nil => decide
  | cons b w ih =>
    rw [index, List.length_cons, Nat.pow_succ 2 (w.length + 1)]
    have := Bool.toNat_le b
    omega

theorem input_length_exp (i : ℕ) : i ≤ 2 ^ ((input i).length + 1) := by
  have h := index_length (input i)
  rw [index_input] at h
  omega

/-- Close a fragment computing an answer token into an oracle machine with
one clock on the input length. -/
theorem closure (P : Flow) (t : Clock) (f : Oracle → Oracle)
    (h : ∀ X i, ∃ l, Flow.Does P X ⟨input i,[],[]⟩ ⟨tok (f X i).toNat l,[],[]⟩ (t.val i)) :
    ∃ (q : ℕ) (M : Machine q) (c : Clock), ∀ X, M.Decides c (f X) X := by
  let e := Fintype.equivFin (Closing.States P)
  let lengthClock := Clock.exp (.add .input (.num 1))
  refine ⟨_, Closing.machine e, .add (lengthClock.subst t) (.num 1), ?_⟩
  intro X i
  obtain ⟨l,hl⟩ := h X i
  obtain ⟨s,hs,he⟩ := Closing.run_path e hl
  refine ⟨s+1, ?_, ?_⟩
  · rw [Clock.val, Clock.val_subst]
    exact Nat.succ_le_succ (hs.trans (t.mono (input_length_exp i)))
  · unfold Machine.run
    rw [Function.iterate_succ_apply']
    change (Closing.machine e).halt
      (((Closing.machine e).step X) (((Closing.machine e).step X)^[s]
        (Closing.frame e (some P.entry) ⟨input i, [], []⟩))).state = _
    rw [he]
    exact Closing.finish e X _ l

end Elementary.Stack
