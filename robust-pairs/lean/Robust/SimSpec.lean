import Robust.FeedLemmas

namespace Robust.Low.Sim
open VM

def limit (m : Nat) := 100 * (m+1)
def cap (m : Nat) := 1000 * (limit m * limit m) + 1000*limit m + 1000
def fee (n : Nat) := 16*(n+1)^4
def slots (r : Nat) := (2*r+7)*(fee r + 1)

/-- A caller has the budget for every child whose allowance is at most r. -/
def Ready (m r : Nat) : Prop :=
  ∀ b e v h, b ≤ r → e ≤ limit m → v.mass ≤ limit m → h.length ≤ m →
    Work op resume (cap m) (start b e v h) ((eval b e v).feed h) (fee r)

/-- Executing this action at any sufficiently small frame yields the
specified answer. This allows each phase to be checked separately. -/
def Performs (m : Nat) (a : Act) (y : Reply) (n : Nat) : Prop :=
  ∀ x, size x ≤ cap m → op x = a → Work op resume (cap m) x y n

variable {m r : Nat} {a : Act} {x c : State} {z y : Reply} {n k : Nat}

theorem Performs.done (m : Nat) (y : Reply) : Performs m (finish y) y 1 :=
  fun _ hx h => .done hx h

theorem Performs.weaken (h : Performs m a y n) (le : n ≤ k) : Performs m a y k :=
  fun x hx e => .weaken (h x hx e) le

theorem Performs.next (sub : Work op resume (cap m) x z n)
    (small : size (resume (c,z)) ≤ cap m)
    (rest : Performs m (op (resume (c,z))) y k) :
    Performs m (call x c) y (1+n+k) :=
  fun _ hx h => .next hx h sub (rest _ small rfl)

def Handles (m r tag : Nat) : Prop :=
  ∀ (a : Nat) (v : Value) (h : Word), r ≤ m → a ≤ r → v.mass ≤ r → h.length ≤ m →
  Ready m r →
    Performs m (initial r tag a v h)
      ((instr r (eval r) (child r) tag a v).feed h) (slots r)

theorem frame_size {b e j i : Nat} {v u : Value} {h w : Word} {z : Reply}
    (hb : b ≤ limit m) (he : e ≤ limit m) (hv : v.mass ≤ limit m)
    (hh : h.length ≤ limit m) (hj : j ≤ limit m) (hi : i ≤ limit m)
    (hu : u.mass ≤ limit m) (hw : w.length ≤ limit m) (hz : z.2.1.mass ≤ limit m)
    (ht : z.2.2.length ≤ limit m) : size (frame b e v h j i u w z) ≤ cap m := by
  obtain ⟨f,p,q⟩ := z
  simp only at hz ht
  have := Nat.mul_le_mul hv hv
  have := Nat.mul_le_mul hu hu
  have := Nat.mul_le_mul hz hz
  simp only [frame,cap,size_pair,size_value,size_nat,size_word,size_bit,Nat.mul_assoc]
  omega

theorem feed_both {r m e : Nat} {v : Value} {h : Word} (hr : r ≤ m) (hh : h.length ≤ m) :
    let z := (eval r e v).feed h
    z.2.1.mass ≤ 4*r+2 ∧ z.2.2.length ≤ m := by
  have f := feed_bounds r e v h
  refine ⟨f.1, ?_⟩
  cases eq : ((eval r e v).feed h).1
  · exact Nat.le_trans (f.2.2 eq).1 hr
  · exact Nat.le_trans (f.2.1 eq) hh

theorem Performs.pass_run {b e : Nat} {v : Value} {h : Word} (ih : Ready m r)
    (hb : b ≤ r) (he : e ≤ limit m) (hv : v.mass ≤ limit m) (hh : h.length ≤ m) (hr : r ≤ m) :
    Performs m (pass b e v h) ((eval b e v).feed h) (1+fee r+1) := by
  have hs := feed_both (e := e) (v := v) (Nat.le_trans hb hr) hh
  unfold pass more
  apply Performs.next (ih _ _ _ _ hb he hv hh)
  · rw [resume_frame]
    apply frame_size <;> simp only [limit, blank, Value.mass, List.length_nil] <;> omega
  · exact Performs.done _ _

end Robust.Low.Sim
