import Robust.BasicFP
import Lean

namespace Robust.Low
namespace FP
variable {D : Lang} {α β γ : Type} [Wire α] [Wire β] [Wire γ]

theorem getL {f : α → β × γ} (h : FP D f) : FP D (fun x => (f x).1) :=
  FP.fst.comp h

theorem getR {f : α → β × γ} (h : FP D f) : FP D (fun x => (f x).2) :=
  FP.snd.comp h

theorem plus {f g : α → Nat} (a : FP D f) (b : FP D g) :
    FP D (fun x => f x + g x) := FP.add.comp (.pair a b)
theorem minus {f g : α → Nat} (a : FP D f) (b : FP D g) :
    FP D (fun x => f x - g x) := FP.sub.comp (.pair a b)
theorem times {f g : α → Nat} (a : FP D f) (b : FP D g) :
    FP D (fun x => f x * g x) := FP.mul.comp (.pair a b)
theorem equal {f g : α → Nat} (a : FP D f) (b : FP D g) :
    FP D (fun x => decide (f x = g x)) := FP.eqN.comp (.pair a b)
theorem atMost {f g : α → Nat} (a : FP D f) (b : FP D g) :
    FP D (fun x => decide (f x ≤ g x)) := FP.le.comp (.pair a b)
theorem testEq {f g : α → Nat} {u v : α → β} (a : FP D f) (b : FP D g)
    (c : FP D u) (d : FP D v) :
    FP D (fun x => if f x = g x then u x else v x) :=
  (FP.cond (equal a b) c d).congr (by intro; simp)
theorem testLe {f g : α → Nat} {u v : α → β} (a : FP D f) (b : FP D g)
    (c : FP D u) (d : FP D v) :
    FP D (fun x => if f x ≤ g x then u x else v x) :=
  (FP.cond (atMost a b) c d).congr (by intro; simp)
theorem length {f : α → Word} (h : FP D f) : FP D (fun x => (f x).length) :=
  FP.len.comp h
theorem prepend {f : α → Bool} {g : α → Word} (h : FP D f) (k : FP D g) :
    FP D (fun x => f x :: g x) := FP.cons.comp (.pair h k)
end FP
end Robust.Low

open Lean Elab Tactic Meta

open Robust.Low in
elab "fp_base" : tactic => withMainContext do
  let goal ← getMainGoal
  let tgt ← instantiateMVars (← goal.getType)
  unless tgt.isAppOf ``FP do throwError "expected FP"
  let f := tgt.appArg!
  let body := if f.isLambda then f.bindingBody! else mkApp f (.bvar 0)
  let body := body.headBeta.consumeMData
  let k := body.getAppFn.constName?.getD .anonymous
  let useRule (nm : Name) : TacticM Unit := do
    let m ← mkConstWithFreshMVarLevels nm
    let gs ← goal.apply m
    replaceMainGoal gs
  if body == .bvar 0 then useRule ``FP.ident
  else if !body.hasLooseBVars then useRule ``FP.const
  else if k == ``Prod.fst then useRule ``FP.getL
  else if k == ``Prod.snd then useRule ``FP.getR
  else if k == ``Prod.mk then useRule ``FP.pair
  else if k == ``HAdd.hAdd then useRule ``FP.plus
  else if k == ``HMul.hMul then useRule ``FP.times
  else if k == ``HSub.hSub then useRule ``FP.minus
  else if k == ``List.length then useRule ``FP.length
  else if k == ``List.cons then useRule ``FP.prepend
  else if k == ``ite then
    let pr := body.getAppArgs[1]!
    if pr.isAppOf ``LE.le then useRule ``FP.testLe
    else if pr.isAppOf ``Eq && pr.getAppArgs[0]!.isConstOf ``Nat then useRule ``FP.testEq
    else useRule ``FP.cond
  else if k == ``decide then
    let pr := body.getAppArgs[0]!
    if pr.isAppOf ``LE.le then useRule ``FP.atMost else useRule ``FP.equal
  else throwError "unhandled FP operation {k}"
