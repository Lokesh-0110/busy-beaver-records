import Robust.Concrete

/-!
# Oracle stack programs with an unbounded restart loop

The same finite program syntax has two modes. A raw program executes stack
instructions. A search program repeatedly runs a pair of clocked stack
programs on the original input paired with a growing unary counter. The
first accepting program decides the bit, with the positive test taking
priority in a tie.

The fuel counts instructions in raw mode and rounds in search mode. In
search mode the inner clocks are fixed polynomials of the padded input
length, and the unary counter never exceeds the fuel. The finite simulation
is implemented below by two clocked dialogues.
-/

namespace Robust.Stack

inductive Interpreter where
  | raw (e : Nat)
  | search (yes yesClock no noClock : Nat)
  deriving Repr, DecidableEq

/-- One round tests the unary witness of length t. -/
def round (yes no : Lang) (x : Word) (t : Nat) : Option Bool :=
  let w := encode x (List.replicate t false) 0
  if yes w then some true else if no w then some false else none

/-- Starting at s, stop at the first successful round within n trials. -/
def firstHit (f : Nat → Option Bool) (s : Nat) : Nat → Option Bool
  | 0 => none
  | n+1 =>
    match f s with
    | some b => some b
    | none => firstHit f (s+1) n

def Interpreter.run (i : Interpreter) (D : Lang) (x : Word) (n : Nat) : Option Bool :=
  match i with
  | .raw e => Stack.run e D x n
  | .search e k f l => firstHit (round (decideAt e k D) (decideAt f l D) x) 0 n

/-- Clocked use of the interpreter defaults to false on timeout. -/
def Bounded (X D : Lang) : Prop :=
  ∃ (i : Interpreter) (k : Nat), X = fun w => (i.run D w (clock k w)).getD false

/-- Unbounded use requires a terminating execution on each input. -/
def Restart (X D : Lang) : Prop :=
  ∃ i : Interpreter, ∀ x, ∃ n, i.run D x n = some (X x)

variable {X D : Lang}

theorem of_turing (h : Turing X D) : Restart X D := by
  obtain ⟨e, he⟩ := h
  exact ⟨.raw e, he⟩

theorem of_poly (h : Poly X D) : Bounded X D := by
  obtain ⟨e, k, rfl⟩ := h
  exact ⟨.raw e, k, rfl⟩

theorem firstHit_mono (f : Nat → Option Bool) (s n m : Nat) (b : Bool) (le : n ≤ m) :
    firstHit f s n = some b → firstHit f s m = some b := by
  induction n generalizing s m with
  | zero => simp [firstHit]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [firstHit, firstHit]
      cases f s with
      | some _ => exact id
      | none => exact ih _ m (Nat.le_of_succ_le_succ le)

theorem Interpreter.mono (i : Interpreter) (D : Lang) (x : Word) (n m : Nat)
    (b : Bool) (le : n ≤ m) : i.run D x n = some b → i.run D x m = some b := by
  cases i with
  | raw e => exact Stack.mono e D x n m b le
  | search e k f l => exact firstHit_mono _ _ n m b le

/-- If a successful trial is within range, the controller succeeds and
reports a value that occurred in a trial, possibly an earlier one. -/
private theorem firstHit_found (f : Nat → Option Bool) (s t : Nat) (b : Bool)
    (ok : f (s+t) = some b) :
    ∃ a u, firstHit f s (t+1) = some a ∧ f u = some a := by
  induction t generalizing s with
  | zero =>
    rw [Nat.add_zero] at ok
    exact ⟨b, s, by simp [firstHit, ok], ok⟩
  | succ t ih =>
    rw [firstHit]
    cases hv : f s with
    | some a => exact ⟨a, s, rfl, hv⟩
    | none => exact ih (s+1) (by rw [show s+1+t = s+t.succ by omega]; exact ok)

theorem firstHit_complete {yes no : Lang}
    (hy : ∀ x, X x = true ↔ ∃ t, yes (encode x (List.replicate t false) 0) = true)
    (hn : ∀ x, X x = false ↔ ∃ t, no (encode x (List.replicate t false) 0) = true)
    (x : Word) : ∃ t, firstHit (round yes no x) 0 t = some (X x) := by
  have hits : ∃ t b, round yes no x t = some b := by
    cases bit : X x with
    | true =>
      obtain ⟨t,ht⟩ := (hy x).mp bit
      exact ⟨t, true, by simp [round, ht]⟩
    | false =>
      obtain ⟨t,ht⟩ := (hn x).mp bit
      have reject : yes (encode x (List.replicate t false) 0) ≠ true := by
        intro hit
        exact Bool.noConfusion (bit.symm.trans ((hy x).mpr ⟨t,hit⟩))
      exact ⟨t, false, by simp [round, reject, ht]⟩
  obtain ⟨t,b,hit⟩ := hits
  obtain ⟨a,u,found,event⟩ := firstHit_found (round yes no x) 0 t b (by simpa using hit)
  refine ⟨t+1, found.trans (congrArg some ?_)⟩
  simp only [round] at event
  split at event
  · rename_i y
    exact (Option.some.inj event).symm.trans ((hy x).mpr ⟨u,y⟩).symm
  · split at event
    · rename_i n
      exact (Option.some.inj event).symm.trans ((hn x).mpr ⟨u,n⟩).symm
    · contradiction

/-- Disjoint, exhaustive verifiers yield a terminating restart program. -/
theorem of_unboundedSearch (h : UnboundedSearch X D) : Restart X D := by
  obtain ⟨yes, no, ⟨e,k,he⟩, ⟨f,l,hf⟩, hy, hn⟩ := h
  refine ⟨.search e k f l, ?_⟩
  intro x
  simp only [Interpreter.run, ← he, ← hf]
  exact firstHit_complete hy hn x

/-! ## Bounded simulation

Each dummy query advances the counter by one because the transcript
length increases by one. The reply bit itself is ignored. A dialogue
returning false on timeout can test for one specified result. Testing
for both distinguishes timeout from either result.
-/

private def flag (b : Bool) : Option Bool → Bool
  | none => false
  | some a => if a then b else !b

private def action (b : Bool) : Option Bool → Bool × Word
  | none => (false, [])
  | some a => if a then (true,[b]) else (true,[!b])

private def detector (yes no : Lang) (b : Bool) : Strategy := fun x h =>
  action b (round yes no x h.length)

private theorem detect (yes no : Lang) (b : Bool) (x h : Word) (n : Nat) :
    play (detector yes no b) nilLang x h n = flag b (firstHit (round yes no x) h.length n) := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [play, firstHit]
    unfold detector
    cases round yes no x h.length with
    | some a => cases a <;> rfl
    | none => exact ih (false :: h)

private theorem fast_detector {L : Library} {yes no : Lang} (hy : PRed L yes D) (hn : PRed L no D) (b : Bool) :
    Fast L D (fun p : Word × Word => detector yes no b p.1 p.2) := by
  have arg : Fast L D (fun p : Word × Word =>
      encode p.1 (List.replicate p.2.length false) 0) :=
    .comp (.enc 0) (.pair .fst (.comp .pad (.comp .len .snd)))
  have test : Fast L D (fun p : Word × Word => round yes no p.1 p.2.length) :=
    .cond (hy.comp arg) (.const (some true))
      (.cond (hn.comp arg) (.const (some false)) (.const none))
  exact Fast.optCase (g := fun q => if q.2 then (true,[b]) else (true,[!b]))
    test (.const (false,[])) (.cond .snd (.const _) (.const _))

private theorem fast_flag {L : Library} {yes no : Lang} (hy : PRed L yes D) (hn : PRed L no D) (b : Bool) :
    Fast L D (fun p : Word × Nat => flag b (firstHit (round yes no p.1) 0 p.2)) := by
  have h := Fast.interact (S := detector yes no b) (O := fun _ : (Word × Nat) × Word => false)
    (x := Prod.fst) (k := Prod.snd) (fast_detector hy hn b) (.const _) .fst .snd
  exact h.congrFn (funext fun p => (detect yes no b p.1 [] p.2).symm)

theorem fast_firstHit {L : Library} {yes no : Lang} (hy : PRed L yes D) (hn : PRed L no D) :
    Fast L D (fun p : Word × Nat => firstHit (round yes no p.1) 0 p.2) := by
    have hit := fast_flag hy hn
    have alg := Fast.cond (hit true) (.const (some true))
      (.cond (hit false) (.const (some false)) (.const none))
    refine alg.congrFn ?_
    funext p
    cases firstHit (round yes no p.1) 0 p.2 with
    | none => rfl
    | some a => cases a <;> rfl

theorem Interpreter.fast (i : Interpreter) (D : Lang) :
    Fast machines D (fun p : Word × Nat => i.run D p.1 p.2) := by
  cases i with
  | raw e => exact .stack e .ask
  | search e k f l =>
    exact fast_firstHit (poly_fast ⟨e,k,rfl⟩) (poly_fast ⟨f,l,rfl⟩)

theorem bounded_fast (h : Bounded X D) : PRed machines X D := by
  obtain ⟨i, k, rfl⟩ := h
  have test := (i.fast D).comp (.pair .ident (.pow k))
  have h := Fast.optCase (g := @Prod.snd Word Bool) test (.const false) .snd
  refine h.congrFn ?_
  funext w
  cases i.run D w (clock k w) <;> rfl

theorem restart_fast (h : Restart X D) : TRed machines X D := by
  obtain ⟨i, hi⟩ := h
  refine ⟨i.run D, i.fast D, ?_, i.mono D, ?_⟩
  · intro x t b he
    obtain ⟨n, hn⟩ := hi x
    have h₁ := i.mono D x t (max t n) b (Nat.le_max_left _ _) he
    have h₂ := i.mono D x n (max t n) _ (Nat.le_max_right _ _) hn
    exact Option.some.inj (h₁.symm.trans h₂)
  · intro x
    obtain ⟨n,hn⟩ := hi x
    exact ⟨n, fun u le => i.mono D x n u _ le hn⟩

theorem restart_eq (compile : Compilation) : Restart = TRed machines := by
  funext X D
  apply propext
  refine ⟨restart_fast, ?_⟩
  rw [← search_eq compile]
  exact of_unboundedSearch

theorem bounded_eq (compile : Compilation) : Bounded = PRed machines := by
  funext X D
  exact propext ⟨bounded_fast, fun h => of_poly (compile h)⟩

end Robust.Stack
