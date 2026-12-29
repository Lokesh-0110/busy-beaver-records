import Robust.ClassicConfig
import Robust.BasicFP

/-!
# One transition of a fixed three-symbol oracle machine

The table of instructions is fixed, so indexing it needs only finitely
many zero tests. A query reverses the accumulated output, reads a single
oracle answer, and starts the next query with an empty buffer.
-/

namespace Robust.Classic
open Low
variable {D : Lang}

private theorem pcFP : FP D Config.pc := FP.fst.comp unpackFP
private theorem tapesFP : FP D Config.tapes := FP.fst.comp (FP.snd.comp unpackFP)
private theorem bufferFP : FP D Config.buffer := FP.snd.comp (FP.snd.comp unpackFP)

private theorem mkFP {pc : Config → Nat} {ts : Config → List Tape} {w : Config → Word}
    (i : FP D pc) (t : FP D ts) (b : FP D w) :
    FP D (fun s => Config.mk (pc s) (ts s) (w s)) :=
  configFP.comp (.pair i (.pair t b))

private theorem editFP (i : Nat) {f : Tape → Tape} (hf : FP D f) :
    FP D (fun s : Config => s.putNext i (f (s.read i))) :=
  mkFP (FP.succ.comp pcFP)
    ((putFP i).comp (.pair (hf.comp ((readFP i).comp tapesFP)) tapesFP)) bufferFP

private theorem branchFP (i a b c : Nat) :
    FP D (fun s : Config => branchTo (s.read i).scan a b c) := by
  have w : FP D (fun s : Config => pack (s.read i).scan) :=
    FP.wire.comp (scanFP.comp ((readFP i).comp tapesFP))
  refine (FP.cond (FP.empty.comp w) (.const a)
    (.cond (FP.head.comp w) (.const c) (.const b))).congr ?_
  intro s
  generalize (s.read i).scan = o
  rcases o with _|(_|_) <;> rfl

private def next (s : Config) : Event → Config × Option Bool
  | .stop b => (s,some b)
  | .tick t => (t,none)

private theorem instructionFP (u : Instr) :
    FP D (fun s : Config => next s (stepInstr u D s)) := by
  cases u with
  | halt b => exact .pair .ident (.const (some b))
  | jump i => exact .pair (mkFP (.const i) tapesFP bufferFP) (.const none)
  | left i => exact .pair (editFP i moveLFP) (.const none)
  | right i => exact .pair (editFP i moveRFP) (.const none)
  | write i b => exact .pair (editFP i (writeFP b)) (.const none)
  | branch i a b c => exact .pair (mkFP (branchFP i a b c) tapesFP bufferFP) (.const none)
  | emit b => exact .pair (mkFP (FP.succ.comp pcFP) tapesFP
      ((FP.push b).comp bufferFP)) (.const none)
  | query no yes =>
    have q : FP D (fun s : Config => if D s.buffer.reverse then yes else no) :=
      .cond (FP.ask.comp (FP.reverse.comp bufferFP)) (.const yes) (.const no)
    exact .pair (mkFP q tapesFP (.const [])) (.const none)

private theorem selectFP (p : List Instr) :
    FP D (fun x : Nat × Config => next x.2 (stepInstr (p.getD x.1 (.jump x.2.pc)) D x.2)) := by
  induction p with
  | nil =>
    refine (FP.pair (FP.snd (D := D) (α := Nat) (β := Config))
      (FP.const (none : Option Bool))).congr ?_
    rintro ⟨_|_,s⟩ <;> rfl
  | cons u p ih =>
    refine (FP.cond (FP.isZero.comp .fst) ((instructionFP u).comp .snd)
      (ih.comp (.pair (FP.pred.comp .fst) .snd))).congr ?_
    rintro ⟨_|_,s⟩ <;> rfl

theorem fp_tick (p : List Instr) : FP D (tick p D) := by
  have live : FP D (fun s : Config => next s (step p D s)) :=
    (selectFP p).comp (.pair pcFP .ident)
  have fresh : FP D (fun x : Config × Option Bool => (pack x.2).isEmpty) :=
    FP.empty.comp (FP.wire.comp .snd)
  refine (FP.cond fresh (live.comp .fst) .ident).congr ?_
  rintro ⟨s, _|b⟩
  · simp only [tick]
    cases step p D s <;> rfl
  · rfl

end Robust.Classic
