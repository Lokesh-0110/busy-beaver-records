import Robust.Value
import Robust.Tree

/-!
# Iteration in the oracle interpreter

Each iteration calls the step procedure once. Its first output bit
selects between immediate return and continuing with the new state.
The bound counts queries on a single path in the decision tree.
-/
namespace Robust.VM

def iterate (step out : Value → Tree Value) (a : Value) (i : Nat) (s : Value) :
    Nat → Tree Value
  | 0 => out (.pair a s)
  | k+1 =>
    (step (.pair a (.pair (.num i) s))).bind fun p =>
      if p.fst.asBit then .ret p.snd.fst
      else iterate step out a (i+1) p.snd.snd k

theorem iterate_bounded {step out : Value → Tree Value} {b : Nat}
    (hs : ∀ v, (step v).bounded b) (ho : ∀ v, (out v).bounded b)
    (a : Value) (i : Nat) (s : Value) (n : Nat) :
    (iterate step out a i s n).bounded ((n+1)*b) := by
  induction n generalizing i s with
  | zero => simpa only [iterate, Nat.zero_add, Nat.one_mul] using ho (.pair a s)
  | succ n ih =>
    rw [iterate, Nat.succ_mul, Nat.add_comm _ b]
    apply Tree.bounded_bind (hs _)
    intro p
    split
    · exact Tree.bounded_ret _ _
    · exact ih _ _

open Data (width)
variable {α σ β : Type} [Data α] [Data σ] [Data β]
  {typedStep : α × Nat × σ → Bool × β × σ} {typedOut : α × σ → β}
  {step out : Value → Tree Value} {D : Lang} {cap : Nat}

private theorem iterate_aux {a : α} {s : σ} {i k limit : Nat}
    (inc : ∀ a i s, (typedStep (a,i,s)).1 = false →
      width (typedStep (a,i,s)).2.2 ≤ width s + i + 4)
    (ticks : i + k ≤ limit)
    (reserve : width (a,i,s) + k*(limit+5) ≤ cap)
    (hs : ∀ v, width v ≤ cap → (step (val v)).run D = val (typedStep v))
    (ho : ∀ v, width v ≤ cap → (out (val v)).run D = val (typedOut v)) :
    (iterate step out (val a) i (val s) k).run D =
      val (loopRun typedStep typedOut a i s k) := by
  induction k generalizing i s with
  | zero =>
    have h : width (a,s) ≤ cap := by
      simp only [Data.width_pair, Data.width_counter] at reserve ⊢
      omega
    simpa only [iterate, loopRun, val_pair] using ho (a,s) h
  | succ k ih =>
    have h := hs (a,i,s) (by omega)
    simp only [val_pair, val_num] at h
    simp only [iterate, Tree.run_bind, h, loopRun]
    generalize e : typedStep (a,i,s) = p
    obtain ⟨b,r,t⟩ := p
    cases b with
    | false =>
      have live : (typedStep (a,i,s)).1 = false := by rw [e]
      have next := PolyBound.loopReserve inc live ticks reserve
      rw [e] at next
      simpa using ih (i := i+1) (s := t) (by omega) next
    | true => simp [Tree.run]

/-- Agreement of the component programs on all inputs within the width
budget suffices for agreement on the entire iteration. -/
theorem iterate_correct
    (inc : ∀ a i s, (typedStep (a,i,s)).1 = false →
      width (typedStep (a,i,s)).2.2 ≤ width s + i + 4)
    (a : α) (start : σ) (n : Nat)
    (reserve : width (a,0,start) + n*(n+5) ≤ cap)
    (hs : ∀ v, width v ≤ cap → (step (val v)).run D = val (typedStep v))
    (ho : ∀ v, width v ≤ cap → (out (val v)).run D = val (typedOut v)) :
    (iterate step out (val a) 0 (val start) n).run D =
      val (loopRun typedStep typedOut a 0 start n) :=
  iterate_aux (limit := n) inc (by omega) reserve hs ho

end Robust.VM
