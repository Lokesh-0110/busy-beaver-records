import Robust
import Lean

/-!
Inspect hypotheses as well as axiom dependencies. A premise of a theorem
is part of its type and will not appear in the output of #print axioms.
-/

open Robust Robust.Stack

#print Compilation
#check parameterFree
#check choice_iff
#check criterion
#check parameterFreeDefinability
#check onRepresentatives
#check Stack.withJoin
#check Stack.recursive

#print axioms cylinder
#print axioms uniform
#print axioms race_correct
#print axioms pick_good
#print axioms mask_ne
#print axioms Fast.parallel
#print axioms Fast.scanN
#print axioms Fast.partialRun
#print axioms Fast.interact
#print axioms Fast.anyW
#print axioms choice_iff
#print axioms criterion
#print axioms definability
#print axioms search_iff
#print axioms program_surjective
#print axioms replay
#print axioms attempt_bounds
#print axioms Fast.growth
#print axioms Fast.query_growth
#print axioms sound
#print axioms eventual
#print axioms poly_fast
#print axioms turing_to_tred
#print axioms restart_fast
#print axioms native_definability
#print axioms parameterFreeDefinability
#print axioms onRepresentatives
#print axioms representatives
#print axioms Stack.withJoin
#print axioms Stack.recursive

-- The two branches of the parity trick, with the same first answer.
example : answers true true = (false, true) := rfl
example : answers true false = (true, true) := rfl

-- A successful test at length 2 first changes the colour at length 3.
example : scan (fun _ _ t => t == 2) 2 = (0, 0) := by decide
example : scan (fun _ _ t => t == 2) 3 = (1, 3) := by decide

-- The universal trial has to distinguish a clocked default from a timeout.
example (D : Lang) (w : Word) : attempt D (joinNat 0 0) w 0 = none := by
  simp [attempt_eq, clock]

example (D : Lang) (w : Word) : attempt D (joinNat 0 0) w 1 = some false := by
  rw [attempt_eq, unpair_joinNat]
  rfl

-- This concrete stack program returns the oracle's answer on the input.
example (D : Lang) : Poly D D := by
  refine ⟨code [.query 0 1, .branch 1 2 2 3, .halt false, .halt true], 2, ?_⟩
  funext w
  have h : 3 ≤ clock 2 w := by
    have h₀ := Nat.pow_le_pow_left (Nat.le_add_left 2 w.length) 2
    exact Nat.le_trans (by decide : 3 ≤ 2^2) h₀
  rw [decideAt, Stack.mono _ D w 3 _ _ h (query_input D w)]
  rfl

-- Reject additional axioms in the main results, including dependencies
-- through imported constants. The type inspections above still matter.
open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``Robust.Stack.parameterFreeDefinability, ``Robust.Stack.onRepresentatives,
               ``Robust.Stack.withJoin, ``Robust.Stack.recursive, ``Robust.criterion,
               ``Robust.Fast.growth, ``Robust.Fast.query_growth, ``Robust.Stack.attempt_bounds,
               ``Robust.choice_iff, ``Robust.Stack.native_definability] do
    for dep in (← collectAxioms decl) do
      unless allowed.contains dep do
        throwError "Unexpected axiom {dep} in {decl}"
