import Robust
import Lean

/-!
Inspect hypotheses as well as axiom dependencies. A premise of a theorem
is part of its type and will not appear in the output of #print axioms.
-/

open Robust Robust.Stack

-- Pure order coding in the ordinary Turing degrees.
#print Coding.CountableArity
#check Coding.classic
#check Coding.coupled
#check Coding.countable_ternary
#check Coding.subset_codes
#check Coding.graph_codes
#check Coding.arity_iff
#check Coding.coding
#check Coding.relation_codes
#print axioms Coding.coupled
#print axioms Coding.countable_ternary
#print axioms Coding.arity_iff
#print axioms Coding.coding
#print axioms Coding.relation_codes

-- Ordinary three-symbol work tapes and a dedicated query tape.
#print Classic.Poly
#print Classic.Turing
#check Classic.poly_iff_vm
#check Classic.turing_iff_vm
#check Classic.onRepresentatives
#check Classic.parameterFreeDefinability
#check Classic.withJoin
#check Classic.recursive
#check Classic.exists_definition

#print axioms Classic.poly_iff_vm
#print axioms Classic.turing_iff_vm
#print axioms Classic.criterion
#print axioms Classic.onRepresentatives
#print axioms Classic.parameterFreeDefinability
#print axioms Classic.representatives
#print axioms Classic.withJoin
#print axioms Classic.recursive
#print axioms Classic.exists_definition

-- The two translations, including actual halting within a polynomial.
#print TM.Poly
#print TM.Turing
#check VM.poly_iff_halts
#check VM.poly_iff_stack
#check VM.turing_iff_stack
#check TM.poly_iff_vm
#check TM.turing_iff_vm
#check TM.onRepresentatives
#check TM.parameterFreeDefinability
#check TM.withJoin
#check TM.recursive
#check TM.exists_definition

#print axioms Low.Sim.fp_feed
#print axioms VM.poly_iff_halts
#print axioms VM.poly_iff_stack
#print axioms VM.turing_iff_stack
#print axioms TM.poly_iff_vm
#print axioms TM.turing_iff_vm
#print axioms TM.criterion
#print axioms TM.onRepresentatives
#print axioms TM.parameterFreeDefinability
#print axioms TM.representatives
#print axioms TM.withJoin
#print axioms TM.recursive
#print axioms TM.exists_definition

-- Main oracle machine. These statements have no compiler premise.
#print VM.Poly
#print VM.Turing
#check VM.compile
#check VM.adequate
#check VM.onRepresentatives
#check VM.parameterFreeDefinability
#check VM.withJoin
#check VM.recursive
#check VM.exists_definition

#print axioms VM.eval_bounded
#print axioms VM.eval_leaf_mass
#print axioms VM.eval_mass
#print axioms VM.Calls.bound
#print axioms VM.compile
#print axioms VM.complete
#print axioms VM.adequate
#print axioms VM.raw_poly
#print axioms VM.raw_turing
#print axioms VM.poly_iff
#print axioms VM.turing_iff
#print axioms VM.criterion
#print axioms VM.onRepresentatives
#print axioms VM.parameterFreeDefinability
#print axioms VM.representatives
#print axioms VM.withJoin
#print axioms VM.recursive
#print axioms VM.exists_definition

-- The earlier derivation for the smaller stack instruction set.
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

-- Erase the middle symbol of a word, then cross the blank.
example (D : Lang) :
    Classic.run [.right 0, .write 0 none, .right 0, .branch 0 4 4 5,
      .halt false, .halt true] D [false,false,true] 5 = some true := rfl

-- Emit bits in order and branch on their concatenation.
example :
    Classic.run [.emit true, .emit false, .query 3 4, .halt false, .halt true]
      (fun x => x == [true,false]) [] 4 = some true := by decide

-- Querying a second time sees an empty buffer.
example :
    Classic.run [.emit true, .query 2 3, .query 3 4, .halt false, .halt true]
      List.isEmpty [] 4 = some true := by decide

-- The concrete query opcode returns the oracle bit when given enough fuel.
example (D : Lang) (w : Word) (b : Nat) (h : VM.charge (joinNat 7 0 + w.length + 1) ≤ b) :
    (VM.eval b (joinNat 7 0) (.word w)).run D = .bit (D w) := by
  have le := VM.le_share h
  have pos : 0 < b := by unfold VM.charge at h; omega
  rw [VM.eval_eq, if_pos ⟨pos, by omega, by rw [VM.Value.mass]; omega⟩, unpair_joinNat]
  rfl

-- Use the order formula on every representative of the diagonal.
example (D : Lang) :
    parameterFree.Holds VM.degrees.le (bindTwo (VM.degrees.deg D) (VM.degrees.deg D)) :=
  (VM.onRepresentatives D D).mpr (VM.turing_iff.mpr (TRed.of_PRed Fast.ask))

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
  for decl in [``Robust.Coding.classic, ``Robust.Coding.coupled, ``Robust.Coding.countable_ternary,
               ``Robust.Coding.subset_codes, ``Robust.Coding.graph_codes, ``Robust.Coding.arity_iff, ``Robust.Coding.coding,
               ``Robust.Coding.relation_codes, ``Robust.Classic.poly_iff_vm, ``Robust.Classic.turing_iff_vm,
               ``Robust.Classic.poly_iff_stacks, ``Robust.Classic.turing_iff_stacks,
               ``Robust.Classic.poly_iff_tapes, ``Robust.Classic.turing_iff_tapes,
               ``Robust.Classic.criterion, ``Robust.Classic.onRepresentatives,
               ``Robust.Classic.parameterFreeDefinability, ``Robust.Classic.representatives,
               ``Robust.Classic.withJoin, ``Robust.Classic.recursive, ``Robust.Classic.exists_definition,
               ``Robust.TM.poly_iff_vm, ``Robust.TM.turing_iff_vm, ``Robust.Low.Sim.fp_feed,
               ``Robust.VM.poly_iff_halts, ``Robust.VM.poly_iff_stack, ``Robust.VM.turing_iff_stack,
               ``Robust.TM.criterion, ``Robust.TM.onRepresentatives, ``Robust.TM.representatives,
               ``Robust.TM.parameterFreeDefinability, ``Robust.TM.withJoin,
               ``Robust.TM.recursive, ``Robust.TM.exists_definition,
               ``Robust.VM.compile, ``Robust.VM.adequate, ``Robust.VM.eval_bounded,
               ``Robust.VM.Calls.bound, ``Robust.VM.eval_leaf_mass, ``Robust.VM.eval_mass, ``Robust.VM.exists_definition,
               ``Robust.VM.parameterFreeDefinability, ``Robust.VM.onRepresentatives,
               ``Robust.VM.withJoin, ``Robust.VM.recursive,
               ``Robust.Stack.parameterFreeDefinability, ``Robust.Stack.onRepresentatives,
               ``Robust.Stack.withJoin, ``Robust.Stack.recursive, ``Robust.criterion,
               ``Robust.Fast.growth, ``Robust.Fast.query_growth, ``Robust.Stack.attempt_bounds,
               ``Robust.choice_iff, ``Robust.Stack.native_definability] do
    for dep in (← collectAxioms decl) do
      unless allowed.contains dep do
        throwError "Unexpected axiom {dep} in {decl}"
