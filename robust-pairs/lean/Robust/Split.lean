import Robust.Loops
import Robust.WordsLoop

/-!
# Programs for the four-colour construction

Compile the stage test from the two fuel-bounded evaluators. The only
unbounded parameter in a stage is the input size and each word search
uses the finite pool from `Diagonal`.
-/

namespace Robust

variable {L : Library} {D : Lang} {cert : Cert}

private theorem fastAnd {α : Type} [Data α] {f g : α → Bool} (hf : Fast L D f) (hg : Fast L D g) :
    Fast L D (fun p => f p && g p) := by
  have e : (fun p => f p && g p) = (fun p => if f p then g p else false) := by
    funext p
    cases f p <;> rfl
  rw [e]
  exact hf.cond hg (.const false)

private theorem fastOr {α : Type} [Data α] {f g : α → Bool} (hf : Fast L D f) (hg : Fast L D g) :
    Fast L D (fun p => f p || g p) := by
  have e : (fun p => f p || g p) = (fun p => if f p then true else g p) := by
    funext p
    cases f p <;> rfl
  rw [e]
  exact hf.cond (.const true) hg

/-- A finite case analysis on the three possible simulation results. -/
private theorem fastBranch {α β : Type} [Data α] [Data β] {f : α → Option Bool} (hf : Fast L D f)
    (g : α → Option Bool → β) (hg : ∀ v, Fast L D (fun p => g p v)) :
    Fast L D (fun p => g p (f p)) := by
  have e : (fun p => g p (f p)) = (fun p =>
      match f p with
      | none => g p none
      | some b => if b then g p (some true) else g p (some false)) := by
    funext p
    cases f p with
    | none => rfl
    | some b => cases b <;> rfl
  rw [e]
  exact hf.optCase (hg none) (Fast.cond .snd ((hg (some true)).comp .fst)
    ((hg (some false)).comp .fst))

private theorem fastTable {α β : Type} [Data α] [Data β] {f g : α → Option Bool} (op : Option Bool → Option Bool → β)
    (hf : Fast L D f) (hg : Fast L D g) : Fast L D (fun p => op (f p) (g p)) :=
  fastBranch hf (fun p a => op a (g p)) fun a =>
    fastBranch hg (fun _ b => op a b) fun b => .const (op a b)

private theorem fastMax {α : Type} [Data α] {f g : α → Nat} (hf : Fast L D f) (hg : Fast L D g) :
    Fast L D (fun p => max (f p) (g p)) := by
  simpa only [Nat.max_def, decide_eq_true_eq] using
    (Fast.le.comp (hf.pair hg)).cond hg hf

/-- Each of the two word loops sees the entire stage input together
with its current word. -/
theorem fast_scan (hc : Fast L D (fun p : Word × Nat => cert p.1 p.2)) :
    Fast L D (scan (doneAt (L.test D) cert)) := by
  apply Fast.scanN
  let Stage := Nat × Nat × Nat
  have k : Fast L D (fun p : Stage => p.1) := .fst
  have s : Fast L D (fun p : Stage => p.2.1) := .comp .fst .snd
  have n : Fast L D (fun p : Stage => p.2.2) := .comp .snd .snd
  have guard := Fast.le.comp (s.pair (Fast.lg.comp (Fast.add.comp (n.pair (.const 1)))))
  have large : Fast L D (fun p : Stage × Word => decide (p.1.2.1 ≤ p.2.length)) :=
    Fast.le.comp ((s.comp .fst).pair (Fast.len.comp .snd))
  have out : Fast L D (fun p : Stage × Word => cert p.2 p.1.2.2) :=
    hc.comp (.pair .snd (n.comp .fst))
  have trial : Fast L D (fun p : Stage × Word => L.test D (p.1.1/4) p.2 p.1.2.2) :=
    (Fast.universal Fast.ask).comp ((Fast.div4.comp (k.comp .fst)).pair
      (.pair .snd (n.comp .fst)))
  have ready := fastBranch out (fun _ a => a.isSome) (fun a => .const a.isSome)
  have old := n.allW (fastOr large ready)
  have witness := n.anyW (fastAnd large (fastTable conflict out trial))
  exact fastAnd guard (fastAnd old witness)

private theorem fastColour (hc : Fast L D (fun p : Word × Nat => cert p.1 p.2))
    (i : Nat) : Fast L D (fun w : Word => decide
      ((scan (doneAt (L.test D) cert) w.length).1 % 4 = i)) :=
  Fast.eqN.comp ((Fast.mod4.comp (Fast.fst.comp ((fast_scan hc).comp .len))).pair (.const i))

theorem fast_pick (hc : Fast L D (fun p : Word × Nat => cert p.1 p.2)) (i j : Nat) :
    Fast L D (fun p : Word × Word => pick (doneAt (L.test D) cert) cert i j p.1 p.2) := by
  have size : Fast L D (fun p : Word × Word => max p.1.length p.2.length) :=
    fastMax (Fast.len.comp .fst) (Fast.len.comp .snd)
  have bits := fastTable (fun a b =>
      match a with
      | some v => (false, v)
      | none => (true, b.getD false))
    (hc.comp (.pair .fst size)) (hc.comp (.pair .snd size))
  have first := (fastColour hc i).comp (Fast.fst (β := Word))
  have second := (fastColour hc j).comp (Fast.snd (α := Word))
  simpa only [pick, decide_eq_true_eq] using
    first.cond (second.cond bits (.const (true, false))) (.const (false, false))

theorem fast_mask (hc : Fast L D (fun p : Word × Nat => cert p.1 p.2)) (X : Lang) (i : Nat) :
    PRed L (mask (doneAt (L.test D) cert) X i) (sumL X D) := by
  simpa only [PRed, mask, decide_eq_true_eq] using
    ((fastColour hc i).change (fast_right X D)).cond (fast_left X D) (.const false)

end Robust
