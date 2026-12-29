import Robust.StackProbeFields
import Robust.Feed

/-!
# Bounded replay of a variable-index stack program

The transcript arrives in chronological order. A return consumes no
additional answers. An uncovered query stops the probe, preserving its
word. Exhausted simulation fuel is distinct from an uncovered query.
-/
namespace Robust.Low
namespace StackProbe

private abbrev Receipt := Bool × Option Bool × Word
private abbrev Tail := Nat × List Word × Receipt
private abbrev State := Nat × Tail
private abbrev Input := Nat × Word × Nat × Word

private def live (s : Stack.Config) (h : Word) : Tail := (s.pc,s.stacks,true,none,h)

private def after (s : Stack.Config) (h : Word) (ev : Stack.Event) : Tail :=
  match ev with
  | .stop b => (s.pc,s.stacks,true,some b,h)
  | .tick s' => live s' h
  | .request q j =>
    match h with
    | [] => (s.pc,s.stacks,false,none,q)
    | b::t => live (s.push j b) t

private def action (u : Stack.Instr) (s : Stack.Config) (h : Word) : Tail :=
  after s h (match u with
  | .halt b => .stop b
  | .jump n => .tick { s with pc := n }
  | .push i b => .tick (s.push i b)
  | .pop i => .tick (s.putNext i (s.read i).tail)
  | .branch i a b c =>
    let n := match s.read i with
      | [] => a
      | false :: _ => b
      | true :: _ => c
    .tick { s with pc := n }
  | .query i j => .request (s.read i) j)

private def tagged (tag arg pc : Nat) (m : List Word) (h : Word) : Tail :=
  if tag = 0 then (pc,m,true,some false,h)
  else if tag = 1 then (pc,m,true,some true,h)
  else if tag = 2 then (arg,m,true,none,h)
  else if tag = 3 then (pc+1,Stack.put arg (false :: m.getD arg []) m,true,none,h)
  else if tag = 4 then (pc+1,Stack.put arg (true :: m.getD arg []) m,true,none,h)
  else if tag = 5 then (pc+1,Stack.put arg (m.getD arg []).tail m,true,none,h)
  else
    let i := (unpair arg).1
    let j := (unpair arg).2
    let q := m.getD i []
    if tag = 6 then
      let z := (unpair j).2
      let n := if q.isEmpty then (unpair j).1
        else if q.headD false then (unpair z).2 else (unpair z).1
      (n,m,true,none,h)
    else if h.isEmpty then (pc,m,false,none,q)
    else (pc+1,Stack.put j (h.headD false :: m.getD j []) m,true,none,h.tail)

private theorem tag_eq (x : Nat) (s : Stack.Config) (h : Word) :
    tagged (unpair x).1 (unpair x).2 s.pc s.stacks h =
      action (Stack.decodeInstr x) s h := by
  simp only [Stack.decodeInstr]
  generalize unpair x = p
  rcases p with ⟨_ | _ | _ | _ | _ | _ | _ | t, arg⟩
  all_goals try rfl
  · simp only [tagged, action, after, live, Stack.Config.read]
    generalize s.stacks.getD (unpair arg).1 [] = q
    cases q with
    | nil => rfl
    | cons b q => cases b <;> rfl
  · cases h <;> rfl

variable {D : Lang} {α : Type} [Wire α]

private theorem unpair_comp {f : α → Nat} (h : FP D f) : FP D (fun x => unpair (f x)) :=
  FP.unpair.comp h

private theorem read_comp {f : α → List Word} {i : α → Nat} (h : FP D f) (k : FP D i) :
    FP D (fun x => (f x).getD (i x) []) := FP.readField.comp (.pair k h)

private theorem put_comp {f : α → List Word} {i : α → Nat} {w : α → Word}
    (h : FP D i) (k : FP D w) (m : FP D f) :
    FP D (fun x => Stack.put (i x) (w x) (f x)) := FP.writeField.comp (.pair h (.pair k m))

private theorem tail_comp {f : α → Word} (h : FP D f) : FP D (fun x => (f x).tail) :=
  FP.tail.comp h

private theorem head_comp {f : α → Word} (h : FP D f) : FP D (fun x => (f x).headD false) :=
  FP.head.comp h

private theorem empty_comp {f : α → Word} (h : FP D f) : FP D (fun x => (f x).isEmpty) :=
  FP.empty.comp h

private theorem taggedFP :
    FP D (fun x : Nat × Nat × Nat × List Word × Word =>
      tagged x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  unfold tagged
  dsimp only
  repeat' first | fp_base | apply read_comp | apply put_comp | apply empty_comp |
    apply unpair_comp | apply head_comp | apply tail_comp

private def body (e : Nat) (s : Stack.Config) (h : Word) : Tail :=
  after s h (Stack.step (Stack.program e) s)

private theorem bodyFP :
    FP D (fun x : Nat × Nat × List Word × Word => body x.1 ⟨x.2.1,x.2.2.1⟩ x.2.2.2) := by
  let Q := Nat × Nat × List Word × Word
  have code : FP D (fun x : Q => unpair (FP.instrCode x.1 x.2.1)) :=
    FP.unpair.comp (FP.instrCodeFP.comp (.pair .fst (FP.fst.comp .snd)))
  have dispatch := taggedFP.comp (FP.pair (FP.fst.comp code) (FP.pair (FP.snd.comp code) .snd))
  have ready : FP D (fun x : Q => decide (x.2.1+1 ≤ (unpair x.1).1)) := by
    repeat' first | fp_base | apply unpair_comp
  have noOp : FP D (fun x : Q => (x.2.1,x.2.2.1,true,(none : Option Bool),x.2.2.2)) := by
    repeat' fp_base
  refine (FP.cond ready dispatch noOp).congr ?_
  rintro ⟨e,pc,m,h⟩
  change (if decide (pc+1 ≤ (unpair e).1) then
    tagged (unpair (FP.instrCode e pc)).1 (unpair (FP.instrCode e pc)).2 pc m h
    else (pc,m,true,none,h)) = body e ⟨pc,m⟩ h
  simp only [body, Stack.step, FP.instrCode_eq, decide_eq_true_eq]
  split
  · exact tag_eq _ ⟨pc,m⟩ h
  · rfl

private def advance (z : State) : State :=
  if z.2.2.2.1 then
    if (pack z.2.2.2.2.1).isEmpty then
      (z.1, body z.1 ⟨z.2.1,z.2.2.1⟩ z.2.2.2.2.2)
    else z
  else z

private theorem advanceFP : FP D advance := by
  have h : FP D (fun z : State => (z.1,z.2.1,z.2.2.1,z.2.2.2.2.2)) := by
    repeat' fp_base
  have bit : FP D (fun z : State => z.2.2.2.1) := by repeat' fp_base
  have o : FP D (fun z : State => z.2.2.2.2.1) := by repeat' fp_base
  exact .cond bit (.cond (FP.empty.comp (FP.wire.comp o)) (.pair .fst (bodyFP.comp h)) .ident)
    .ident

private def go (z : State) : Nat → State
  | 0 => z
  | k+1 => go (advance z) k

private theorem go_succ (z : State) (n : Nat) : go z (n+1) = advance (go z n) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => exact ih _

private theorem go_stable (z : State) (n : Nat) (fix : advance z = z) : go z n = z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [go, fix, ih]

private theorem go_receipt (e : Nat) (s : Stack.Config) (h : Word) (t : Nat) :
    (go (e, live s h) t).2.2.2 = (VM.executeTree (Stack.program e) s t).feed h := by
  induction t generalizing s h with
  | zero => rfl
  | succ t ih =>
    rw [go, VM.executeTree]
    change (go (e, body e s h) t).2.2.2 = _
    unfold body
    cases a : Stack.step (Stack.program e) s with
    | stop b => rw [go_stable _ _ rfl]; rfl
    | tick s' => exact ih _ _
    | request q j =>
      cases h with
      | nil => rw [go_stable _ _ rfl]; rfl
      | cons b h => exact ih _ _

private def Fits (e : Nat) (z : State) (n : Nat) : Prop :=
  z.1 = e ∧ (Stack.Config.mk z.2.1 z.2.2.1).bounded e n ∧
    z.2.2.2.2.2.length ≤ n

private theorem widen {e n : Nat} {s : Stack.Config} (fit : s.bounded e n) :
    s.bounded e (n+1) :=
  ⟨fit.1, fit.2.1, fun i => Nat.le_succ_of_le (fit.2.2 i)⟩

private theorem activeBound (e : Nat) (s : Stack.Config) (h : Word) (n : Nat)
    (fit : s.bounded e n) (len : h.length ≤ n) :
    Fits e (e, body e s h) (n+1) := by
  unfold body
  have next (D : Lang) := Stack.advance_bounded D fit
  unfold Stack.advance at next
  cases a : Stack.step (Stack.program e) s <;> rw [a] at next
  case stop b => exact ⟨rfl, widen fit, Nat.le_succ_of_le len⟩
  case tick s' => exact ⟨rfl, next nilLang, Nat.le_succ_of_le len⟩
  case request q i =>
    cases h with
    | nil =>
      have qlen := Stack.request_within fit.2.2 a
      exact ⟨rfl, widen fit, Nat.le_succ_of_le qlen⟩
    | cons b h =>
      have ht : h.length ≤ n+1 := by rw [List.length_cons] at len; omega
      exact ⟨rfl, next (fun _ => b), ht⟩

private theorem advanceBound (e : Nat) (z : State) (n : Nat) (fit : Fits e z n) :
    Fits e (advance z) (n+1) := by
  have stay : Fits e z (n+1) := ⟨fit.1, widen fit.2.1, Nat.le_succ_of_le fit.2.2⟩
  rw [advance]
  split
  · split
    · rw [fit.1]
      exact activeBound _ _ _ _ fit.2.1 fit.2.2
    · exact stay
  · exact stay

private def start (p : Input) : State :=
  (p.1, live (Stack.initial p.2.1) p.2.2.2)

private theorem startFP : FP D start :=
  .pair .fst (.pair (.const 0) (.pair
    (FP.pushField.comp (.pair (.comp .fst .snd) (.const [])))
    (.pair (.const true) (.pair (.const none) (.comp .snd (.comp .snd .snd))))))

private theorem goBound (x : Input) (i : Nat) (lim : i ≤ x.2.2.1) :
    Fits x.1 (go (start x) i) (size x) := by
  let n := x.2.1.length + x.2.2.2.length
  have initial : Fits x.1 (start x) n := by
    have fit : (Stack.initial x.2.1).bounded x.1 n :=
      ⟨Nat.zero_le _, Nat.succ_le_succ (Nat.zero_le _),
       fun j => Nat.le_trans (Stack.initial_within _ j) (Nat.le_add_right _ _)⟩
    exact ⟨rfl,fit,Nat.le_add_left _ _⟩
  have old (j : Nat) : Fits x.1 (go (start x) j) (n+j) := by
    induction j with
    | zero => exact initial
    | succ j ih => rw [go_succ]; exact advanceBound _ _ _ ih
  have le : n+i ≤ size x := by
    rcases x with ⟨e,w,t,h⟩
    simp only [n, size_pair, size_nat, size_word] at *
    omega
  obtain ⟨a,⟨b,c,d⟩,z⟩ := old i
  exact ⟨a,⟨b,c,fun j => Nat.le_trans (d j) le⟩, Nat.le_trans z le⟩

private theorem optSize (o : Option Bool) : size o ≤ 1 := by
  cases o with
  | none => exact Nat.zero_le _
  | some _ => exact Nat.le_refl 1

private def budget : Budget :=
  .add (.add (.mul (.fixed 6) .arg) (.fixed 10))
       (.mul (.fixed 2) (.mul (.add .arg (.fixed 1)) (.add (.mul (.fixed 2) .arg) (.fixed 1))))

private theorem fitSize (x : Input) (z : State) (h : Fits x.1 z (size x)) :
    size z ≤ budget.eval (size x) := by
  obtain ⟨he,⟨pc,len,st⟩,tail⟩ := h
  have he' : x.1 ≤ size x := by
    rcases x with ⟨e,w,t,u⟩
    simp only [size_pair, size_nat, size_word]
    omega
  have stacks := Nat.le_trans (stacks_size_le z.2.2.1 _ st)
    (Nat.mul_le_mul_right _ (Nat.le_trans len (Nat.succ_le_succ he')))
  rcases z with ⟨i,j,m,b,o,w⟩
  have os := optSize o
  simp only [Nat.succ_eq_add_one,budget, Budget.eval, size_pair, size_nat, size_bit, size_word] at *
  omega

private theorem orbit : FP D (fun x : Input => go (start x) x.2.2.1) := by
  refine FP.iter (s := fun x i => go (start x) i) (.comp .fst (.comp .snd .snd))
    startFP advanceFP (fun _ _ _ => go_succ _ _) ⟨budget, ?_⟩
  exact fun x i le => fitSize x _ (goBound x i le)

theorem replayFP : FP D (fun p : Input =>
    (VM.stackTree p.1 p.2.1 p.2.2.1).feed p.2.2.2) :=
  (FP.snd.comp (FP.snd.comp (FP.snd.comp orbit))).congr
    fun _ => go_receipt _ _ _ _

end StackProbe

theorem FP.stackProbe {D : Lang} :
    FP D (fun p : Nat × Word × Nat × Word =>
      (VM.stackTree p.1 p.2.1 p.2.2.1).feed p.2.2.2) :=
  StackProbe.replayFP

end Robust.Low
