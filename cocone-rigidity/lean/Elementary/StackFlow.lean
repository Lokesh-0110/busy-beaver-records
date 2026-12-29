module
public import Elementary.StackCompiler

/-! # Finite fragments of the three-stack machine

The single exit of a fragment can be linked to any other entry.
All step counts below are upper bounds in actual machine transitions.
-/
@[expose] public section
open OAI.TuringRigidity
namespace Elementary.Stack

structure Work where
  l : Tape
  r : Tape
  z : Tape
structure View where
  l : Option Bool
  r : Option Bool
  z : Option Bool
  bit : Bool
structure Move where
  l : Op
  r : Op
  z : Op

def Work.peek (X : Oracle) (w : Work) : View := ⟨w.l.head?, w.r.head?, w.z.head?, X (index w.z)⟩
def Work.act (w : Work) (d : Move) : Work := ⟨d.l.act w.l,d.r.act w.r,d.z.act w.z⟩
def nop : Move := ⟨.stay,.stay,.stay⟩

structure Flow where
  Q : Type
  finite : Fintype Q
  entry : Q
  move : Q → View → Move
  jump : Q → View → Option Q

namespace Flow
attribute [instance] Flow.finite

inductive Path (P : Flow) (X : Oracle) : Option P.Q → Work → Work → ℕ → Prop
  | done {w t} : Path P X none w w t
  | more {q w v t} :
    Path P X (P.jump q (Work.peek X w)) (w.act (P.move q (Work.peek X w))) v t →
    Path P X (some q) w v (t+1)

def Does (P : Flow) (X : Oracle) (w v : Work) (t : ℕ) := Path P X (some P.entry) w v t

variable {X : Oracle} {P R : Flow} {u v w : Work} {i j : ℕ}

theorem Path.mono {q : Option P.Q} (h : Path P X q u v i) (ht : i ≤ j) :
    Path P X q u v j := by
  induction h generalizing j with
  | done => exact .done
  | more _ ih =>
    cases j with
    | zero => omega
    | succ j => exact .more (ih (by omega))

theorem Does.mono (h : Does P X u v i) (ht : i ≤ j) : Does P X u v j := Path.mono h ht

def atomic (f : View → Move) : Flow :=
  ⟨Unit,inferInstance,(),fun _ => f,fun _ _ => none⟩

theorem one (f : View → Move) (X : Oracle) (u : Work) :
    Does (atomic f) X u (u.act (f (Work.peek X u))) 1 := Path.more Path.done

/-- Transport a finite path along an embedding of control states. -/
private theorem link (f : P.Q → R.Q) (r : Option R.Q)
    (hm : ∀ q a, R.move (f q) a = P.move q a)
    (hj : ∀ q a, R.jump (f q) a = (P.jump q a).elim r (fun p => some (f p)))
    {q : Option P.Q} (h : Path P X q u v i) (k : Path R X r v w j) :
    Path R X (q.elim r (fun p => some (f p))) u w (j+i) := by
  induction h with
  | done => exact Path.mono k (by omega)
  | @more p z v t _ ih =>
    rw [Nat.add_succ]
    change Path R X (some (f p)) z w _
    apply Path.more
    rw [hj,hm]
    exact ih k

def seq (P R : Flow) : Flow where
  Q := P.Q ⊕ R.Q
  finite := inferInstance
  entry := .inl P.entry
  move := Sum.elim P.move R.move
  jump := fun q a => Sum.elim
    (fun p => (P.jump p a).elim (some (.inr R.entry)) (fun p' => some (.inl p')))
    (fun r => (R.jump r a).elim none (fun r' => some (.inr r'))) q

theorem Does.seq (h : Does P X u v i) (k : Does R X v w j) : Does (P.seq R) X u w (i+j) := by
  rw [Nat.add_comm]
  have hl := link (R := P.seq R) (P := R) Sum.inr none (fun _ _ => rfl)
    (fun _ _ => rfl) k (Path.done (t := 0))
  rw [Nat.zero_add] at hl
  exact link (R := P.seq R) (P := P) Sum.inl (some (.inr R.entry))
    (fun _ _ => rfl) (fun _ _ => rfl) h hl

def branch (b : View → Bool) (P R : Flow) : Flow where
  Q := Option (P.Q ⊕ R.Q)
  finite := inferInstance
  entry := none
  move := fun q => q.elim (fun _ => nop) (Sum.elim P.move R.move)
  jump := fun q a => q.elim (some (some (if b a then .inl P.entry else .inr R.entry)))
    (Sum.elim (fun p => (P.jump p a).elim none (fun p' => some (some (.inl p'))))
      (fun r => (R.jump r a).elim none (fun r' => some (some (.inr r')))))

theorem yes {b : View → Bool} (e : b (Work.peek X u) = true) (h : Does P X u v i) :
    Does (branch b P R) X u v (i+1) := by
  apply Path.more
  change Path (branch b P R) X (some (some (if b (Work.peek X u) then .inl P.entry else .inr R.entry))) u v i
  rw [e,ite_eq_left rfl]
  have hl := link (R := branch b P R) (P := P) (fun p => some (.inl p)) none
    (fun _ _ => rfl) (fun _ _ => rfl) h (Path.done (t := 0))
  rw [Nat.zero_add] at hl
  exact hl

theorem no {b : View → Bool} (e : b (Work.peek X u) = false) (h : Does R X u v i) :
    Does (branch b P R) X u v (i+1) := by
  apply Path.more
  change Path (branch b P R) X (some (some (if b (Work.peek X u) then .inl P.entry else .inr R.entry))) u v i
  rw [e,ite_eq_right (by decide)]
  have hl := link (R := branch b P R) (P := R) (fun r => some (.inr r)) none
    (fun _ _ => rfl) (fun _ _ => rfl) h (Path.done (t := 0))
  rw [Nat.zero_add] at hl
  exact hl

def loop (b : View → Bool) (P : Flow) : Flow where
  Q := Option P.Q
  finite := inferInstance
  entry := none
  move := fun q => q.elim (fun _ => nop) P.move
  jump := fun q a => q.elim (if b a then some (some P.entry) else none)
    (fun p => (P.jump p a).elim (some none) (fun p' => some (some p')))

theorem stop {b : View → Bool} (e : b (Work.peek X u) = false) :
    Does (loop b P) X u u 1 := by
  apply Path.more
  change Path (loop b P) X (if b (Work.peek X u) then some (some P.entry) else none) u u 0
  rw [e,ite_eq_right (by decide)]
  exact .done

theorem again {b : View → Bool} (e : b (Work.peek X u) = true) (h : Does P X u v i)
    (k : Does (loop b P) X v w j) : Does (loop b P) X u w (i+1+j) := by
  rw [show i+1+j = j+i+1 by omega]
  apply Path.more
  change Path (loop b P) X (if b (Work.peek X u) then some (some P.entry) else none) u w _
  rw [e,ite_eq_left rfl]
  exact link (R := loop b P) (P := P) some (some none)
    (fun _ _ => rfl) (fun _ _ => rfl) h k

end Flow
end Elementary.Stack
