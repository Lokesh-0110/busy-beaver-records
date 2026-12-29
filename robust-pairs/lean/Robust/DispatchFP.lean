import Robust.AtomFP
import Robust.Dispatch

/-!
# A feasible transition of the interpreter

Each transition operates on concrete encodings of values and control
information. All matching on words and optional bits is reduced to the
corresponding wire tests before composing the elementary operations.
-/

namespace Robust.Low
open VM

variable {D : Lang} {α : Type} [Wire α]

private theorem vPairComp {f g : α → Value} (a : FP D f) (b : FP D g) :
    FP D (fun x => Value.pair (f x) (g x)) := FP.vPair.comp (.pair a b)

private theorem optSome : FP D (@some Bool) :=
  .recode id .ident (fun _ => rfl) (fun _ => rfl)

private theorem optPresent : FP D (@Option.isSome Bool) :=
  (FP.bnot.comp (FP.empty.comp FP.wire)).congr (by rintro (_|_) <;> rfl)

private theorem optRead : FP D (fun o : Option Bool => o.getD false) :=
  (FP.head.comp FP.wire).congr (by rintro (_|_) <;> rfl)

private theorem vTicks {i : α → Nat} {w : α → Word} {t : α → Nat}
    (a : FP D i) (b : FP D w) (c : FP D t) :
    FP D (fun x => VM.ticks (i x) (w x) (t x)) :=
  FP.capPow.comp (.pair (b.length.plus (.const 2))
    (.pair (FP.unpair.comp a).getR (c.plus (.const 1))))

private theorem vAtom {a b c : α → Nat} {v : α → Value}
    (i : FP D a) (j : FP D b) (k : FP D c) (w : FP D v) :
    FP D (fun x => VM.atom (a x) (b x) (c x) (v x)) :=
  FP.atom.comp (.pair i (.pair j (.pair k w)))

private theorem vProbe {a t : α → Nat} {w h : α → Word}
    (i : FP D a) (j : FP D w) (k : FP D t) (r : FP D h) :
    FP D (fun x => (VM.stackTree (a x) (w x) (t x)).feed (h x)) :=
  FP.stackProbe.comp (.pair i (.pair j (.pair k r)))

private theorem vAppend {f g : α → Word} (a : FP D f) (b : FP D g) :
    FP D (fun x => f x ++ g x) := FP.append.comp (.pair a b)

end Robust.Low

open Lean Elab Tactic Meta

-- Select a composition rule for the VM-specific operations. The
-- dispatcher below combines these with the ordinary product rules.
open Robust Robust.VM Robust.Low in
elab "fp_control" : tactic => withMainContext do
  let goal ← getMainGoal
  let tgt ← instantiateMVars (← goal.getType)
  unless tgt.isAppOf ``FP do throwError "expected FP"
  let f := tgt.appArg!
  let body := if f.isLambda then f.bindingBody! else mkApp f (.bvar 0)
  let head := body.headBeta.consumeMData.getAppFn
  let applyRule (nm : Name) : TacticM Unit := do
    let m ← mkConstWithFreshMVarLevels nm
    replaceMainGoal (← goal.apply m)
  let useComp (nm : Name) : TacticM Unit := do
    let nm := mkIdent nm
    evalTactic (← `(tactic| apply Robust.Low.FP.comp $nm:ident))
  if head.isConstOf ``Value.pair then applyRule ``vPairComp
  else if head.isConstOf ``VM.atom then applyRule ``vAtom
  else if head.isConstOf ``VM.ticks then applyRule ``vTicks
  else if head.isConstOf ``Tree.feed then applyRule ``vProbe
  else if head.isConstOf ``HAppend.hAppend then applyRule ``vAppend
  else if head.isConstOf ``Value.fst then useComp ``FP.vFst
  else if head.isConstOf ``Value.snd then useComp ``FP.vSnd
  else if head.isConstOf ``Value.mass then useComp ``FP.vMass
  else if head.isConstOf ``Value.bit then useComp ``FP.vBit
  else if head.isConstOf ``Value.num then useComp ``FP.vNum
  else if head.isConstOf ``Value.word then useComp ``FP.vWord
  else if head.isConstOf ``Value.opt then useComp ``FP.vOpt
  else if head.isConstOf ``Value.asBit then useComp ``FP.vAsBit
  else if head.isConstOf ``Value.asNum then useComp ``FP.vAsNum
  else if head.isConstOf ``Value.asWord then useComp ``FP.vAsWord
  else if head.isConstOf ``Value.asOpt then useComp ``FP.vAsOpt
  else if head.isConstOf ``Option.some then useComp ``optSome
  else if head.isConstOf ``Option.isSome then useComp ``optPresent
  else if head.isConstOf ``Option.getD then useComp ``optRead
  else if head.isConstOf ``List.headD then useComp ``FP.head
  else if head.isConstOf ``List.tail then useComp ``FP.tail
  else if head.isConstOf ``List.isEmpty then useComp ``FP.empty
  else if head.isConstOf ``List.reverse then useComp ``FP.reverse
  else if head.isConstOf ``VM.share then useComp ``FP.share
  else if head.isConstOf ``Robust.unpair then useComp ``FP.unpair
  else throwError "unhandled control operation {head}"

namespace Robust.Low.Sim
open VM
variable {D : Lang}

/-- Each index past the final entry selects that same entry. In
particular the default is allowed to depend on the rest of the input. -/
private theorem table {α β : Type} [Wire α] [Wire β] (f : Nat → α → β) (n : Nat)
    (lo : ∀ i, i ≤ n → FP D (f i))
    (hi : ∀ i, n ≤ i → ∀ x, f i x = f n x) :
    FP D (fun p : Nat × α => f p.1 p.2) := by
  induction n generalizing f with
  | zero =>
    exact ((lo 0 (Nat.le_refl 0)).comp .snd).congr fun p => (hi p.1 (Nat.zero_le _) p.2).symm
  | succ n ih =>
    have rest := ih (fun i => f (i+1))
      (fun i h => lo _ (Nat.succ_le_succ h)) (fun i h => hi _ (Nat.succ_le_succ h))
    exact (FP.cond (FP.isZero.comp .fst) ((lo 0 (Nat.zero_le _)).comp .snd)
      (rest.comp (.pair (FP.pred.comp .fst) .snd))).congr (by rintro ⟨_|_,x⟩ <;> rfl)

private abbrev Input := Nat × Nat × Value × Word
private def instruction (i : Nat) (p : Input) := initial p.1 i p.2.1 p.2.2.1 p.2.2.2

set_option maxHeartbeats 2000000 in
private theorem instrFP (i : Nat) (h : i ≤ 11) : FP D (instruction i) := by
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|i
  all_goals try omega
  all_goals
    unfold instruction
    simp only [↓reduceIte,initial,subAsk,ret,more,start,frame,finish,call]
    repeat' first | fp_base | fp_control

private theorem initialFP :
    FP D (fun p : Nat × Input => instruction p.1 p.2) := by
  refine table instruction 11 instrFP ?_
  intro i hi x
  obtain ⟨n,rfl⟩ : ∃ n, i = n + 11 := ⟨i-11,by omega⟩
  rfl

private theorem initialComp {α : Type} [Wire α] {r t a : α → Nat}
    {v : α → Value} {h : α → Word}
    (f : FP D r) (g : FP D t) (k : FP D a) (u : FP D v) (w : FP D h) :
    FP D (fun x => initial (r x) (t x) (a x) (v x) (h x)) :=
  initialFP.comp (.pair g (.pair f (.pair k (.pair u w))))

private def job (i : Nat) (x : State) :=
  stage i x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1.2.1 x.2.1.2.2.1 x.2.1.2.2.2 x.2.2

set_option maxHeartbeats 4000000 in
private theorem jobFP (i : Nat) (h : i ≤ 11) : FP D (job i) := by
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|i
  all_goals try omega
  all_goals
    unfold job
    simp only [stage,bindNext,subAnswer,subAgain,subAsk,loopFuel,loopInit,loopNext,
      loopAct,raw,ret,pass,more,start,frame,finish,call]
    repeat' first | fp_base | fp_control | apply initialComp

theorem fp_op : FP D op := by
  have dispatch : FP D (fun p : Nat × State => job p.1 p.2) := by
    refine table job 11 jobFP ?_
    intro i hi x
    obtain ⟨n,rfl⟩ : ∃ n, i = n + 11 := ⟨i-11,by omega⟩
    rfl
  exact dispatch.comp (.pair (.comp .fst (.comp .fst .snd)) .ident)

theorem fp_resume : FP D resume := by unfold resume; repeat' fp_base

end Robust.Low.Sim
