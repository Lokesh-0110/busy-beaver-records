import Robust.Compiler
import Robust.Restart

/-!
# Clocked and unclocked use of the same oracle machine

Neither predicate on languages mentions formulas, adequacy or Fast.
A program is a raw stack program or a pair of clocked verifier programs
with a unary search controller. An outer clock bounds stack steps or
controller rounds. The two verifier indices are fixed throughout a run.
-/

namespace Robust.VM

/-- Execute a numbered verifier with its own polynomial allowance. -/
def decideAt (i : Nat) (D : Lang) (w : Word) := (tree i w).run D

inductive Program
  | raw (e : Nat)
  | search (yes no : Nat)
  deriving DecidableEq, Repr

def Program.run (p : Program) (D : Lang) (x : Word) (n : Nat) : Option Bool :=
  match p with
  | .raw e => Stack.run e D x n
  | .search i j => Stack.firstHit (Stack.round (decideAt i D) (decideAt j D) x) 0 n

/-- Clocked computation defaults to false when its allowance expires. -/
def Poly (X D : Lang) : Prop :=
  ∃ (p : Program) (k : Nat), ∀ w, (p.run D w (clock k w)).getD false = X w

/-- The same program must eventually halt on each input. -/
def Turing (X D : Lang) : Prop :=
  ∃ p : Program, ∀ w, ∃ t, p.run D w t = some (X w)

variable {X D : Lang}

theorem raw_poly (h : Stack.Poly X D) : Poly X D := by
  obtain ⟨e,k,rfl⟩ := h
  exact ⟨.raw e,k,fun _ => rfl⟩

theorem raw_turing (h : Stack.Turing X D) : Turing X D := by
  obtain ⟨e,he⟩ := h
  exact ⟨.raw e,he⟩

theorem numbered (i : Nat) (D : Lang) : PRed library (decideAt i D) D := by
  rw [show decideAt i D = library.run i D from (funext (replay i D)).symm]
  exact run_fast _ _ _

theorem number (h : PRed library X D) : ∃ i, X = decideAt i D := by
  obtain ⟨i,hi⟩ := complete h
  exact ⟨i,hi.trans (funext (replay i D))⟩

theorem Program.mono (p : Program) (D : Lang) (x : Word) (t u : Nat) (b : Bool)
    (h : t ≤ u) : p.run D x t = some b → p.run D x u = some b := by
  cases p with
  | raw e => exact Stack.mono e D x t u b h
  | search _ _ => exact Stack.firstHit_mono _ _ t u b h

theorem Program.fast (p : Program) (D : Lang) :
    Fast library D (fun z : Word × Nat => p.run D z.1 z.2) := by
  cases p with
  | raw e => exact .stack e .ask
  | search i j => exact Stack.fast_firstHit (numbered i D) (numbered j D)

theorem poly_iff : Poly X D ↔ PRed library X D := by
  constructor
  · rintro ⟨p,k,h⟩
    have test := (p.fast D).comp (.pair .ident (.pow k))
    have alg := Fast.optCase (g := @Prod.snd Word Bool) test (.const false) .snd
    refine alg.congrFn ?_
    funext x
    rw [← h x]
    cases p.run D x (clock k x) <;> rfl
  · intro h
    -- In a single round the yes verifier sees the input paired with
    -- the empty witness. Default false handles negative inputs.
    obtain ⟨i, hi⟩ := number (D := D) (X := fun w => X (left w)) (Fast.comp h .leftW)
    refine ⟨.search i i, 0, ?_⟩
    intro x
    simp only [Program.run, clock, Nat.pow_zero, Stack.firstHit, Stack.round, ← hi, left_encode]
    cases X x <;> rfl

theorem turing_iff : Turing X D ↔ TRed library X D := by
  constructor
  · rintro ⟨p,hp⟩
    refine ⟨p.run D, p.fast D, ?_, p.mono D, ?_⟩
    · intro w t b ht
      obtain ⟨u,hu⟩ := hp w
      have a := p.mono D w t (max t u) b (Nat.le_max_left _ _) ht
      have c := p.mono D w u (max t u) _ (Nat.le_max_right _ _) hu
      exact Option.some.inj (a.symm.trans c)
    · intro w
      obtain ⟨t,ht⟩ := hp w
      exact ⟨t, fun u h => p.mono D w t u _ h ht⟩
  · intro h
    obtain ⟨Y,N,hy,hn,yes,no⟩ := (search_iff library X D).mpr h
    obtain ⟨i,rfl⟩ := number hy
    obtain ⟨j,rfl⟩ := number hn
    exact ⟨.search i j, Stack.firstHit_complete yes no⟩

theorem poly_eq : Poly = PRed library :=
  funext fun _ => funext fun _ => propext poly_iff

theorem turing_eq : Turing = TRed library :=
  funext fun _ => funext fun _ => propext turing_iff

/-- An equivalent one-index definition of polynomial-time reducibility. -/
theorem poly_number : Poly X D ↔ ∃ i, X = decideAt i D := by
  rw [poly_iff]
  exact ⟨number, fun ⟨i,h⟩ => h.symm ▸ numbered i D⟩

end Robust.VM
