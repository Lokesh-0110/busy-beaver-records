import Robust.Stack

/-!
# Finite adaptive oracle computations

A branch of a decision tree records one possible transcript of oracle
replies. Binding composes computations. Substitution answers each query
by running a separate decision tree. Bounds count queries along each
branch and limit the length of every query.
-/

namespace Robust.VM

inductive Tree (α : Type) where
  | ret (x : α)
  | ask (q : Word) (k : Bool → Tree α)

namespace Tree

variable {α β : Type}

def run (t : Tree α) (D : Lang) : α :=
  match t with
  | .ret x => x
  | .ask q k => run (k (D q)) D

def bind (t : Tree α) (f : α → Tree β) : Tree β :=
  match t with
  | .ret x => f x
  | .ask q k => .ask q (fun b => bind (k b) f)

def subst (t : Tree α) (f : Word → Tree Bool) : Tree α :=
  match t with
  | .ret x => .ret x
  | .ask q k => (f q).bind (fun b => subst (k b) f)

@[simp] theorem run_ret (x : α) (D : Lang) : (ret x).run D = x := rfl

@[simp] theorem run_ask (q : Word) (k : Bool → Tree α) (D : Lang) :
    (ask q k).run D = (k (D q)).run D := rfl

@[simp] theorem run_bind (t : Tree α) (f : α → Tree β) (D : Lang) :
    (t.bind f).run D = (f (t.run D)).run D := by
  induction t with
  | ret => rfl
  | ask q k ih => exact ih (D q)

@[simp] theorem run_subst (t : Tree α) (f : Word → Tree Bool) (D : Lang) :
    (t.subst f).run D = t.run (fun q => (f q).run D) := by
  induction t with
  | ret => rfl
  | ask q k ih =>
    rw [subst, run_bind]
    exact ih ((f q).run D)

/-- Fuel limits the number of remaining queries. The cap on query lengths
is preserved when following an answer to a subtree. -/
def within (t : Tree α) (fuel cap : Nat) : Prop :=
  match t with
  | .ret _ => True
  | .ask q k => q.length ≤ cap ∧ 0 < fuel ∧ ∀ b, within (k b) (fuel-1) cap

def bounded (t : Tree α) (n : Nat) : Prop := t.within n n

variable {n m a b : Nat} {t : Tree α}

theorem within_mono (ht : t.within n a) (hf : n ≤ m) (hc : a ≤ b) :
    t.within m b := by
  induction t generalizing n m with
  | ret => trivial
  | ask q k ih =>
    obtain ⟨len, pos, next⟩ := ht
    exact ⟨Nat.le_trans len hc, Nat.lt_of_lt_of_le pos hf,
      fun r => ih r (next r) (Nat.sub_le_sub_right hf _)⟩

theorem bounded_ret (x : α) (n : Nat) : (ret x).bounded n := by
  trivial

theorem bounded_ask {q : Word} {k : Bool → Tree α} (hq : q.length ≤ n+1)
    (hk : ∀ r, (k r).bounded n) : (ask q k).bounded (n+1) :=
  ⟨hq, Nat.succ_pos _, fun r => within_mono (hk r) (Nat.le_refl _) (Nat.le_succ _)⟩

theorem bounded_query (q : Word) : (ask q ret).bounded (q.length+1) :=
  bounded_ask (Nat.le_succ _) (fun r => bounded_ret r _)

theorem bounded_mono (ht : t.bounded n) (le : n ≤ m) : t.bounded m :=
  within_mono ht le le

theorem within_bind {f : α → Tree β} (ht : t.within n a)
    (hf : ∀ x, (f x).within m a) : (t.bind f).within (n+m) a := by
  induction t generalizing n with
  | ret x => exact within_mono (hf x) (Nat.le_add_left _ _) (Nat.le_refl _)
  | ask q k ih =>
    obtain ⟨len, pos, next⟩ := ht
    rw [bind, within]
    exact ⟨len, by omega, fun r => within_mono (ih r (next r)) (by omega) (Nat.le_refl _)⟩

theorem bounded_bind {f : α → Tree β} (ht : t.bounded n)
    (hf : ∀ x, (f x).bounded m) : (t.bind f).bounded (n+m) :=
  within_bind (within_mono ht (Nat.le_refl _) (Nat.le_add_right _ _))
    (fun x => within_mono (hf x) (Nat.le_refl _) (Nat.le_add_left _ _))

theorem within_subst {f : Word → Tree Bool} (ht : t.within n a)
    (hf : ∀ q : Word, q.length ≤ a → (f q).bounded m) : (t.subst f).bounded (n*m) := by
  induction t generalizing n with
  | ret x => exact bounded_ret x _
  | ask q k ih =>
    obtain ⟨len, pos, next⟩ := ht
    cases n with
    | zero => contradiction
    | succ n =>
      rw [Nat.succ_mul, Nat.add_comm, subst]
      exact bounded_bind (hf q len) (fun r => ih r (next r))

theorem bounded_subst {f : Word → Tree Bool} (ht : t.bounded n)
    (hf : ∀ q : Word, q.length ≤ n → (f q).bounded m) : (t.subst f).bounded (n*m) :=
  within_subst ht hf

private theorem run_agree {D E : Lang} (h : t.within m n)
    (agree : ∀ q : Word, q.length ≤ n → D q = E q) : t.run D = t.run E := by
  induction t generalizing m with
  | ret => rfl
  | ask q k ih =>
    obtain ⟨len, _, next⟩ := h
    rw [run_ask, run_ask, agree q len]
    exact ih _ (next _)

theorem run_congr {D E : Lang} (h : t.bounded n)
    (agree : ∀ q : Word, q.length ≤ n → D q = E q) : t.run D = t.run E :=
  run_agree h agree

/-! ## Operational replay -/

/-- Consume a chronological transcript. Either a leaf is reached or
the next query has no answer yet. -/
def front : Tree Bool → Word → Bool × Word
  | .ret r, _ => (true, [r])
  | .ask q _, [] => (false, q)
  | .ask _ k, r :: h => front (k r) h

/-- Strategies receive the latest answer first. -/
def action (t : Tree Bool) (h : Word) : Bool × Word := t.front h.reverse

private theorem front_length {u : Tree Bool} (hu : u.within n a) (h : Word) :
    (u.front h).2.length ≤ a+1 := by
  induction u generalizing n h with
  | ret => exact Nat.succ_le_succ (Nat.zero_le _)
  | ask q k ih =>
    obtain ⟨len, _, next⟩ := hu
    cases h with
    | nil => exact Nat.le_succ_of_le len
    | cons r h => exact ih r (next r) h

theorem action_length {t : Tree Bool} (ht : t.bounded n) (h : Word) :
    (t.action h).2.length ≤ n+1 :=
  front_length ht h.reverse

private theorem play_front {u : Tree Bool} {S : Strategy} {x h : Word}
    (hu : u.within n a) (agrees : ∀ r : Word, S x (r ++ h) = u.front r.reverse)
    (lt : n < m) (D : Lang) : play S D x h m = u.run D := by
  induction u generalizing n m h with
  | ret r =>
    cases m with
    | zero => omega
    | succ m =>
      have now : S x h = (true, [r]) := by simpa [front] using agrees []
      simp [play, now]
  | ask q k ih =>
    obtain ⟨_, pos, next⟩ := hu
    cases m with
    | zero => omega
    | succ m =>
      have now : S x h = (false, q) := by simpa [front] using agrees []
      simp only [play, now, Bool.false_eq_true, if_false, run_ask]
      refine ih (D q) (next _) ?_ (by omega)
      intro r
      simpa [front] using agrees (r ++ [D q])

/-- One extra fuel unit allows the strategy to return the answer after
the final oracle query. -/
theorem replay {t : Tree Bool} {S : Strategy} {x : Word}
    (ht : t.bounded n) (hS : S x = t.action) (lt : n < m) (D : Lang) :
    runS S D x m = t.run D := by
  apply play_front ht _ lt D
  intro r
  rw [hS, List.append_nil]
  rfl

end Tree

/-! ## Stack interpreter -/

/-- Split at each oracle instruction and continue separately for the
two possible answers. Internal ticks spend fuel without creating a node. -/
def executeTree (p : List Stack.Instr) (s : Stack.Config) : Nat → Tree (Option Bool)
  | 0 => .ret none
  | t+1 =>
    match Stack.step p s with
    | .stop b => .ret (some b)
    | .tick s' => executeTree p s' t
    | .request q i => .ask q (fun b => executeTree p (s.push i b) t)

def stackTree (e : Nat) (w : Word) (t : Nat) : Tree (Option Bool) :=
  executeTree (Stack.program e) (Stack.initial w) t

@[simp] theorem run_executeTree (p : List Stack.Instr) (s : Stack.Config) (t : Nat) (D : Lang) :
    (executeTree p s t).run D = Stack.execute p D s t := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    rw [executeTree, Stack.execute]
    cases Stack.step p s with
    | stop => rfl
    | tick | request => exact ih _

@[simp] theorem run_stackTree (e : Nat) (w : Word) (t : Nat) (D : Lang) :
    (stackTree e w t).run D = Stack.run e D w t :=
  run_executeTree _ _ _ _

theorem within_executeTree (p : List Stack.Instr) (s : Stack.Config) (t n : Nat)
    (hs : s.within n) : (executeTree p s t).within t (n+t) := by
  induction t generalizing s n with
  | zero => trivial
  | succ t ih =>
    rw [executeTree, show n+t.succ = n+1+t by omega]
    cases ev : Stack.step p s with
    | stop => trivial
    | tick s' =>
      exact Tree.within_mono (ih s' _ (Stack.step_within hs ev)) (Nat.le_succ _) (Nat.le_refl _)
    | request q i =>
      have len := Stack.request_within hs ev
      exact ⟨by omega, Nat.succ_pos _, fun b => ih _ _ (Stack.Config.within_push hs i b)⟩

theorem bounded_stackTree (e : Nat) (w : Word) (t : Nat) :
    (stackTree e w t).bounded (w.length+t) :=
  Tree.within_mono (within_executeTree _ _ _ _ (Stack.initial_within w))
    (Nat.le_add_left _ _) (Nat.le_refl _)

end Robust.VM

