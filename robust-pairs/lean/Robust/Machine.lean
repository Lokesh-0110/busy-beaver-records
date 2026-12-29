import Robust.Fuel
import Robust.Iteration

/-!
# A polynomially clocked oracle interpreter

The tree is a denotation. Only the branch selected by the replies is
executed. Even an ill-formed program has a total clocked semantics.
Instruction operands are unary indices. An outer allowance b buys child
allowances r = share b, including nested calls of the interpreter itself.
-/

namespace Robust.VM

def Tree.convert (t : Tree α) (f : α → β) : Tree β :=
  t.bind fun x => .ret (f x)

@[simp] theorem Tree.run_convert (t : Tree α) (f : α → β) (D : Lang) :
    (t.convert f).run D = f (t.run D) := by simp [convert]

theorem Tree.bounded_convert {t : Tree α} {n : Nat} (ht : t.bounded n) (f : α → β) :
    (t.convert f).bounded n :=
  Tree.bounded_bind (m := 0) ht (fun x => Tree.bounded_ret (f x) 0)

abbrev Engine := Nat → Value → Tree Value
abbrev Inner := Nat → Word → Tree Bool
def blank := Value.bit false

def ticks (i : Nat) (w : Word) (r : Nat) : Nat :=
  capPow (w.length+2) (unpair i).2 (r+1)

def price (i : Nat) (w : Word) := clock (unpair i).2 w

theorem ticks_eq (i : Nat) (w : Word) (r : Nat) :
    ticks i w r = min (r+1) (price i w) := capPow_eq _ _ _

@[simp] theorem ticks_le (i : Nat) (w : Word) (r : Nat) :
    ticks i w r ≤ r ↔ price i w ≤ r := by rw [ticks_eq]; omega

def askBy (low : Engine) (e : Nat) (q : Word) : Tree Bool :=
  (low e (.word q)).convert Value.asBit

def trial (inner : Inner) (i : Nat) (w : Word) (t : Nat) : Tree (Option Bool) :=
  if ticks i w t ≤ t then (inner i w).convert some else .ret none

def instr (r : Nat) (low : Engine) (inner : Inner) (tag arg : Nat) (v : Value) :
    Tree Value :=
  let a := (unpair arg).1
  let b := (unpair arg).2
  let c := (unpair b).1
  let d := (unpair b).2
  match tag with
  | 0 => .ret (atom a b r v)
  | 1 => .ret v
  | 2 => (low a v).bind fun u => (low b v).convert (Value.pair u)
  | 3 => (low b v).bind (low a)
  | 4 => (low a v).bind fun u => if u.asBit then low c v else low d v
  | 5 => (low a v).bind fun u => match u.asWord with
      | [] => low c v
      | h::t => low d (.pair v (.pair (.bit h) (.word t)))
  | 6 => (low a v).bind fun u => match u.asOpt with
      | none => low c v
      | some h => low d (.pair v (.bit h))
  | 7 => .ask v.asWord (fun b => .ret (.bit b))
  | 8 =>
    let w := v.fst.asWord
    let t := v.snd.asNum
    if w.length + t ≤ r then
      ((stackTree a w t).subst (askBy low b)).convert Value.opt
    else .ret blank
  | 9 => .ret (val ((inner arg v.fst.asWord).action v.snd.asWord))
  | 10 =>
    ((trial inner v.fst.asNum v.snd.fst.asWord v.snd.snd.asNum).subst
      (askBy low arg)).convert Value.opt
  | _ =>
    (low (unpair d).2 v).bind fun fuel =>
      if fuel.asNum ≤ r then
        (low (unpair d).1 v).bind fun state =>
          iterate (low a) (low c) v 0 state fuel.asNum
      else .ret blank

def eval (b e : Nat) (v : Value) : Tree Value :=
  let r := share b
  if h : 0 < b then
    if e ≤ r ∧ v.mass ≤ r then
      let inner : Inner := fun i w =>
        let t := ticks i w r
        if ht : t ≤ r then
          (eval (t-1) (unpair i).1 (.word w)).convert Value.asBit
        else .ret false
      instr r (eval r) inner (unpair e).1 (unpair e).2 v
    else .ret blank
  else .ret blank
termination_by b
decreasing_by
  all_goals
    have := share_lt h
    try have hsmall : ticks i w (share b) ≤ share b := ht
    omega

def tree (i : Nat) (w : Word) : Tree Bool :=
  (eval (price i w - 1) (unpair i).1 (.word w)).convert Value.asBit

def child (r : Nat) : Inner := fun i w =>
  if ticks i w r ≤ r then tree i w else .ret false

theorem child_eq (r i : Nat) (w : Word) (h : price i w ≤ r) :
    child r i w = tree i w := by simp [child, h]

theorem eval_eq (b e : Nat) (v : Value) :
    eval b e v =
      if 0 < b ∧ e ≤ share b ∧ v.mass ≤ share b then
        instr (share b) (eval (share b)) (child (share b)) (unpair e).1 (unpair e).2 v
      else .ret blank := by
  rw [eval]
  by_cases h : 0 < b
  · simp only [h, ↓reduceDIte, true_and]
    split
    · congr 1
      funext i w
      simp only [child, ticks_eq, tree]
      split
      · rw [Nat.min_eq_right (by omega)]
      · rfl
    · rfl
  · simp [h]

end Robust.VM
