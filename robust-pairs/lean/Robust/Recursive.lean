import Robust.Frames

/-! # Bounded recursion via a stack of continuations -/
namespace Robust.Low
abbrev Action (α β : Type) := Bool × β × α × α
def finish {α β : Type} [Inhabited α] (y : β) : Action α β := (true,y,default,default)
def call {α β : Type} [Inhabited β] (x c : α) : Action α β := (false,default,x,c)

variable {α β : Type} [Wire α] [Wire β] [Inhabited α] [Inhabited β]
  {D : Lang} {op : α → Action α β} {resume : α × β → α}

inductive Work (op : α → Action α β) (resume : α × β → α) (cap : Nat) :
    α → β → Nat → Prop where
  | done {x y} (hx : size x ≤ cap) (h : op x = finish y) : Work op resume cap x y 1
  | next {x y z a c n m} (hx : size x ≤ cap) (h : op x = call a c)
      (sub : Work op resume cap a z n)
      (rest : Work op resume cap (resume (c,z)) y m) : Work op resume cap x y (1+n+m)
  | weaken {x y n m} : Work op resume cap x y n → n ≤ m → Work op resume cap x y m

def drive (op : α → Action α β) (resume : α × β → α) (p : α × Frames α) :
    α × Frames α :=
  let u := op p.1
  if u.1 then
    if p.2.isEmpty then p else (resume (p.2.peek default,u.2.1), p.2.rest)
  else (u.2.2.1, .cons u.2.2.2 p.2)

omit [Inhabited β] in
theorem drive_fp (o : FP D op) (k : FP D resume) : FP D (drive op resume) := by
  have u := o.comp (FP.fst (β := Frames α))
  exact .cond (.comp .fst u)
    (.cond (Frames.fpEmpty.comp .snd) .ident
      (.pair (k.comp (.pair ((Frames.fpPeek default).comp .snd) (.comp .fst (.comp .snd u))))
        (Frames.fpRest.comp .snd)))
    (.pair (.comp .fst (.comp .snd (.comp .snd u)))
      (Frames.fpCons.comp (.pair (.comp .snd (.comp .snd (.comp .snd u))) .snd)))

variable {x : α} {y : β} {n cap : Nat}

omit [Wire β] in
/-- A derivation uses fewer than its budget in transitions to reach a
finished control state. Frames beneath the active computation survive
unchanged, and all intermediate configurations respect the same bound. -/
theorem Work.path (h : Work op resume cap x y n) (s : Frames α) {B : Nat}
    (lo : 2*cap+1 ≤ B)
    (store : ∀ x, size x ≤ cap → 2*size (op x).2.2.2 + 1 ≤ B) :
    ∃ m z, m < n ∧ rounds (drive op resume) (x,s) m = (z,s) ∧ op z = finish y ∧
      ∀ i, i ≤ m → size (rounds (drive op resume) (x,s) i) ≤ n*B + size s := by
  induction h generalizing s with
  | @done x y hx endAt =>
    refine ⟨0,x,Nat.zero_lt_succ _,rfl,endAt,?_⟩
    intro i hi
    have : i = 0 := by omega
    subst i
    rw [rounds, size_pair, Nat.one_mul]
    omega
  | @weaken x y n m h le ih =>
    obtain ⟨i,z,lt,path,ret,bound⟩ := ih s
    refine ⟨i,z,by omega,path,ret,fun k hk => ?_⟩
    exact Nat.le_trans (bound k hk) (Nat.add_le_add_right (Nat.mul_le_mul_right B le) _)
  | @next x y z a c u v hx step sub rest ihs ihr =>
    obtain ⟨j,b,lj,child,retB,fitsB⟩ := ihs (.cons c s)
    obtain ⟨k,d,lk,cont,retD,fitsD⟩ := ihr s
    have push : drive op resume (x,s) = (a,.cons c s) := by simp [drive,step,call]
    have pop : drive op resume (b,.cons c s) = (resume (c,z),s) := by
      simp [drive,retB,finish,Frames.isEmpty,Frames.peek,Frames.rest]
    have front : rounds (drive op resume) (x,s) (j+1+1) = (resume (c,z),s) := by
      rw [rounds, rounds_start, push, child, pop]
    refine ⟨j+1+1+k,d,by omega,?_,retD,?_⟩
    · rw [rounds_add, front, cont]
    intro i hi
    have bound := store x hx
    simp only [step,call] at bound
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    by_cases late : j+1+1 ≤ i
    · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le late
      rw [rounds_add, front]
      have := fitsD l (by omega)
      omega
    · cases i with
      | zero => rw [rounds,size_pair]; omega
      | succ i =>
        rw [rounds_start,push]
        have := fitsB i (by omega)
        rw [Frames.size_cons] at this
        omega

omit [Wire α] [Wire β] [Inhabited β] in
private theorem parked (op : α → Action α β) (resume : α × β → α)
    (x : α) (y : β) (endAt : op x = finish y) (k : Nat) :
    rounds (drive op resume) (x,.nil) k = (x,.nil) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rounds, ih]; simp [drive, endAt, finish, Frames.isEmpty]

omit [Wire β] in
theorem Work.run (h : Work op resume cap x y n) {B : Nat}
    (lo : 2*cap+1 ≤ B) (store : ∀ x, size x ≤ cap → 2*size (op x).2.2.2 + 1 ≤ B) :
    (op (rounds (drive op resume) (x,.nil) n).1).2.1 = y ∧
      ∀ i, i ≤ n → size (rounds (drive op resume) (x,.nil) i) ≤ n*B := by
  obtain ⟨k,z,hk,path,ret,bound⟩ := h.path .nil lo store
  have late (i : Nat) (hi : k ≤ i) : rounds (drive op resume) (x,.nil) i = (z,.nil) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [rounds_add,path,parked op resume z y ret]
  simp only [Frames.size_nil,Nat.add_zero] at bound
  constructor
  · rw [late n (Nat.le_of_lt hk)]
    exact congrArg (fun p : Action α β => p.2.1) ret
  · intro i _
    by_cases early : i ≤ k
    · exact bound i early
    rw [late i (by omega), ← path]
    exact bound k (Nat.le_refl _)

theorem FP.budget (q : Budget) : FP D q.eval := by
  induction q with
  | arg => exact .ident
  | fixed n => exact .const n
  | add p q a b => exact FP.add.comp (.pair a b)
  | mul p q a b => exact FP.mul.comp (.pair a b)
  | pow p k a =>
    induction k with
    | zero =>
      refine (FP.const (D := D) (α := Nat) (1 : Nat)).congr ?_
      intro n
      simp [Budget.eval]
    | succ k ih =>
      refine (FP.mul.comp (.pair ih a)).congr ?_
      intro n
      simp [Budget.eval,Nat.pow_succ]

/-- Run the explicit stack of pending continuations for q steps. The
top-level final state is stationary, so unused fuel is harmless. -/
theorem FP.recurse {γ : Type} [Wire γ] {start : γ → α} {f : γ → β}
    (init : FP D start) (o : FP D op) (k : FP D resume)
    (p q : Budget)
    (h : ∀ x, Work op resume (p.eval (size x)) (start x) (f x) (q.eval (size x))) :
    FP D f := by
  have stack : FP D (fun x => (op x).2.2.2) :=
    FP.snd.comp (FP.snd.comp (FP.snd.comp o))
  obtain ⟨r,hr⟩ := stack.small
  let B : Budget := .add (.mul (.fixed 2) (.add p (r.comp p))) (.fixed 1)
  have lo (x : γ) : 2*p.eval (size x) + 1 ≤ B.eval (size x) := by
    simp only [B, Budget.eval]
    omega
  have store (x : γ) (z : α) (lim : size z ≤ p.eval (size x)) :
      2*size (op z).2.2.2 + 1 ≤ B.eval (size x) := by
    have hh : size (op z).2.2.2 ≤ r.eval (p.eval (size x)) := Nat.le_trans (hr z) (r.mono lim)
    simp only [B, Budget.eval, Budget.eval_comp]
    omega
  let states (x : γ) := rounds (drive op resume) (start x,.nil)
  have res : FP D (fun x : γ => states x (q.eval (size x))) := by
    refine FP.iter (s := states) (n := fun x => q.eval (size x))
      ((FP.budget q).comp (FP.len.comp FP.wire))
      (FP.pair init (FP.const (Frames.nil : Frames α))) (drive_fp o k) (fun _ _ _ => rfl) ?_
    exact ⟨.mul q B,fun x i le => ((h x).run (lo x) (store x)).2 i le⟩
  exact (FP.fst.comp (FP.snd.comp (o.comp (FP.fst.comp res)))).congr
    (fun x => ((h x).run (lo x) (store x)).1)

end Robust.Low
