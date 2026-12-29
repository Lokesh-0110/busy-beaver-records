module
public import Elementary.StackMoves

/-! # A calculus of stack-realizable scalar expressions

A context describes a family of initial stacks with a common resource
parameter. Each realizer pushes one unary token, leaves the former
stack untouched and works above arbitrary contents of the second stack.
-/
@[expose] public section
open OAI.TuringRigidity
namespace Elementary.Stack
open Flow

structure Frame (α : Type) where
  oracle : α → Oracle
  tape : α → Tape
  size : α → ℕ

variable {α β : Type}
def Frame.atMap (c : Frame α) (s : β → α) : Frame β :=
  ⟨c.oracle ∘ s, c.tape ∘ s, c.size ∘ s⟩

def Frame.push (c : Frame α) (f : α → ℕ) : Frame α :=
  ⟨c.oracle, fun x => tok (f x) (c.tape x), fun x => c.size x + f x⟩

def R (c : Frame α) (f : α → ℕ) : Prop :=
  ∃ (t : Clock) (P : Flow), ∀ x,
    f x ≤ t.val (c.size x) ∧
    ∀ r, Does P (c.oracle x) ⟨c.tape x,r,[]⟩ ⟨tok (f x) (c.tape x),r,[]⟩ (t.val (c.size x))

variable {c : Frame α} {f g h : α → ℕ}
namespace R

theorem congr (h : R c f) (e : ∀ x, f x = g x) : R c g := (funext e : f = g) ▸ h

theorem pull (h : R c f) (s : β → α) : R (c.atMap s) (fun b => f (s b)) := by
  obtain ⟨t,P,hp⟩ := h
  exact ⟨t,P,fun b => hp (s b)⟩

theorem top (c : Frame α) (f : α → ℕ) : R (c.push f) f := by
  refine ⟨.add (.mul (.num 6) .input) (.num 9),dup,fun x => ?_⟩
  simp only [Clock.val,Frame.push]
  exact ⟨by omega,fun r => (run_dup _ _ _ _ _).mono (by omega)⟩

theorem up (h : R c f) {g : α → ℕ} : R (c.push g) f := by
  obtain ⟨a,P,ha⟩ := h
  refine ⟨.add (.add (.mul (.num 4) .input) (.mul (.num 5) a)) (.num 12),
    lr.seq (P.seq (lz.seq (rl.seq zl))),fun x => ?_⟩
  have hv := (ha x).1.trans (a.mono (Nat.le_add_right _ (g x)))
  simp only [Clock.val,Frame.push]
  refine ⟨by omega, fun r => ?_⟩
  have ht := a.mono (Nat.le_add_right (c.size x) (g x))
  exact ((run_lr (c.oracle x) (g x) (c.tape x) r []).seq (((ha x).2 (tok (g x) r)).seq
    ((run_lz _ _ _ _ _).seq ((run_rl _ _ _ _ _).seq (run_zl _ _ _ _ _))))).mono (by omega)

theorem cut (h : R c f) (k : R (c.push f) g) : R c g := by
  obtain ⟨a,P,ha⟩ := h
  obtain ⟨b,Q,hb⟩ := k
  refine ⟨.add (.add (.mul (.num 3) a) (.mul (.num 5) ((Clock.add .input a).subst b))) (.num 9),
    P.seq (Q.seq under),fun x => ?_⟩
  obtain ⟨hu,hP⟩ := ha x
  obtain ⟨hv,hQ⟩ := hb x
  have ht := b.mono (Nat.add_le_add_left hu (c.size x))
  simp only [Clock.val,Clock.val_subst,Frame.push] at *
  exact ⟨by omega,fun r => ((hP r).seq ((hQ r).seq (run_under _ _ _ _ _ _))).mono (by omega)⟩

theorem zero (c : Frame α) : R c (fun _ => 0) :=
  ⟨.num 1,fixed ⟨.push false,.stay,.stay⟩,fun _ =>
    ⟨Nat.zero_le _,fun _ => fixed_run _ _ _⟩⟩

theorem succ (h : R c f) : R c (fun x => f x + 1) := by
  obtain ⟨a,P,ha⟩ := h
  refine ⟨.add a (.num 1),P.seq (fixed ⟨.push true,.stay,.stay⟩),fun x =>
    ⟨Nat.succ_le_succ (ha x).1, fun r => ?_⟩⟩
  rw [tok_succ]
  exact ((ha x).2 r).seq (fixed_run _ _ _)

theorem const (c : Frame α) (n : ℕ) : R c (fun _ => n) := by
  induction n with
  | zero => exact zero c
  | succ n ih => exact ih.succ

def positive (v : View) := v.l == some true

theorem pred (h : R c f) : R c (fun x => f x - 1) := by
  obtain ⟨a,P,ha⟩ := h
  refine ⟨.add a (.num 2),P.seq (branch positive (fixed ⟨.pop,.stay,.stay⟩) (fixed nop)),
    fun x => ⟨(Nat.sub_le _ _).trans ((ha x).1.trans (Nat.le_add_right _ _)),fun r => ?_⟩⟩
  apply ((ha x).2 r).seq
  dsimp only
  cases f x with
  | zero => exact no rfl (fixed_run _ _ _)
  | succ n =>
    rw [tok_succ]
    exact yes rfl (fixed_run _ _ _)

theorem ifZero {h' : α → ℕ} (h : R c f) (hg : R c g) (hk : R c h') :
    R c (fun x => if f x = 0 then g x else h' x) := by
  obtain ⟨a,P,ha⟩ := h
  obtain ⟨b,Q,hb⟩ := hg
  obtain ⟨d,T,hd⟩ := hk
  refine ⟨.add (.add (.add (.mul (.num 3) a) b) d) (.num 4),
    P.seq (branch positive (erase.seq T) (erase.seq Q)),fun x => ?_⟩
  obtain ⟨hu,hP⟩ := ha x
  obtain ⟨hv,hQ⟩ := hb x
  obtain ⟨hw,hT⟩ := hd x
  simp only [Clock.val]
  refine ⟨by split <;> omega,fun r => ?_⟩
  by_cases e : f x = 0
  · rw [ite_eq_left e]
    have hno : positive (Work.peek (c.oracle x) ⟨tok (f x) (c.tape x),r,[]⟩) = false := by
      rw [e]; rfl
    exact ((hP r).seq (no hno ((run_erase _ _ _ _ _).seq (hQ r)))).mono (by omega)
  · rw [ite_eq_right e]
    have hy : positive (Work.peek (c.oracle x) ⟨tok (f x) (c.tape x),r,[]⟩) = true := by
      obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero e
      rw [hn,tok_succ]; rfl
    exact ((hP r).seq (yes hy ((run_erase _ _ _ _ _).seq (hT r)))).mono (by omega)
end R
end Elementary.Stack
