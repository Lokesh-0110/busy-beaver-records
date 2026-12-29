import Elementary

#check Elementary.visible_witnesses
#check Elementary.Decoder.decode_from_equations
#check Elementary.total_work
#print axioms Elementary.probe_exists
#print axioms Elementary.visible_witnesses
#print axioms Elementary.Switch.FourLinear.cancel
#print axioms Elementary.Switch.Transports.cube
#print axioms Elementary.SwitchPrograms.run_generic
#print axioms Elementary.Interpolation.coded_switch
#print axioms Elementary.Decoder.reliable_of_equations
#print axioms Elementary.Decoder.simultaneous
#print axioms Elementary.Decoder.sound
#print axioms Elementary.Decoder.complete
#print axioms Elementary.Decoder.fair_search
#print axioms Elementary.Decoder.decode_from_equations
#print axioms Elementary.total_work
#print axioms Elementary.scan_allowance
#check Elementary.Decoder.decode_from_countable
#print axioms Elementary.Decoder.reliable_of_countable
#print axioms Elementary.Decoder.exists_use
#print axioms Elementary.Decoder.decode_from_countable

open OAI.TuringRigidity Elementary

example (A B : Oracle) :
    deg A ≤ deg B ↔ ∃ p : Prog, ∀ i, decide (p.eval B i = 1) = A i := by
  rw [deg_le]
  constructor
  · rintro ⟨f,⟨p,rfl⟩,rfl⟩
    exact ⟨p,fun _ => rfl⟩
  · rintro ⟨p,h⟩
    exact ⟨_,⟨p,rfl⟩,funext h⟩

example (e : EDegree ≃o EDegree) : e = OrderIso.refl _ := Elementary.rigidity e

#print Elementary.ERed
#print Elementary.EFun
#print Elementary.EDegree
#check Elementary.rigidity
#print axioms Elementary.Prog.word_bound
#print axioms Elementary.Prog.use_bound
#print axioms Elementary.borel_lift
#print axioms Elementary.regular_lift
#print axioms Elementary.array_red
#print axioms Elementary.code_red
#print axioms Elementary.search_red
#print axioms Elementary.Realize.aux_cancel
#print axioms Elementary.measure_cancel
#print axioms Elementary.Realize.Reductions.image_ge
#print axioms Elementary.reductions
#print axioms Elementary.rigidity
#print axioms Elementary.rigidity_apply
#print axioms Elementary.Stack.Machine.compile_correct

-- An independent expansion of the order, including the quantifier order
-- for the machine, the clock and the halting time on the given oracle.
example (A B : ℕ → Bool) : stackDeg A ≤ stackDeg B ↔
    ∃ (q : ℕ) (M : Stack.Machine q) (c : Clock), ∀ i,
      ∃ t ≤ c.val (Stack.input i).length, M.halt (M.run B i t).state = some (A i) :=
  Iff.rfl

example (e : StackDegree ≃o StackDegree) : e = OrderIso.refl _ :=
  stack_rigidity e

#print Elementary.Stack.Machine.step
#print Elementary.Stack.Machine.Decides
#print Elementary.StackRed
#print Elementary.StackDegree
#check Elementary.Stack.realize
#check Elementary.stackRed_iff
#check Elementary.stack_rigidity
#print axioms Elementary.Stack.index_input
#print axioms Elementary.Stack.input_index
#print axioms Elementary.Stack.realize
#print axioms Elementary.stackRed_iff
#print axioms Elementary.machineIso
#print axioms Elementary.stack_rigidity_apply
#print axioms Elementary.stack_rigidity

-- The same order with the clock language eliminated.
example (A B : ℕ → Bool) : stackDeg A ≤ stackDeg B ↔
    ∃ (q : ℕ) (M : Stack.Machine q) (k K : ℕ), 0 < K ∧ ∀ i,
      ∃ t ≤ K * ((fun n : ℕ => 2 ^ ((n + 2) ^ 2))^[k] (Stack.input i).length + 1),
        M.halt (M.run B i t).state = some (A i) :=
  stackDeg_le_iff A B

#print Elementary.Clock.g
#check Elementary.stackDeg_le_iff
#print axioms Elementary.Stack.Machine.decides_iff_iterate
#print axioms Elementary.stackDeg_le_iff

-- Distinct arbitrary bases. The conclusion compares the underlying
-- machine degrees without any identification of the two cones.
example {a b : StackDegree}
    (e : ({d : StackDegree | a ≤ d} : Set StackDegree) ≃o
         ({d : StackDegree | b ≤ d} : Set StackDegree))
    (x : {d : StackDegree // a ≤ d}) : (e x).val = x.val :=
  StackCone.iso_apply_val e x

example (a b : StackDegree) :
    Nonempty (({d : StackDegree | a ≤ d} : Set StackDegree) ≃o
              ({d : StackDegree | b ≤ d} : Set StackDegree)) ↔ a = b :=
  StackCone.orderIso_iff a b

#check Elementary.StackCone.iso_apply_val
#check Elementary.StackCone.orderIso_iff
#check Elementary.StackCone.orderIso_iff_mutual
#check Elementary.StackCone.rigidity
#print axioms Elementary.Cone.generic_meet
#print axioms Elementary.Cone.independent_columns
#print axioms Elementary.Cone.exists_cover
#print axioms Elementary.Cone.generic_list
#print axioms Elementary.Cone.borel_lift
#print axioms Elementary.Cone.regular_lift
#print axioms Elementary.Cone.base_at
#print axioms Elementary.Cone.shift_at
#print axioms Elementary.Cone.image_ge
#print axioms Elementary.Cone.iso_apply_val
#print axioms Elementary.StackCone.iso_apply_val
#print axioms Elementary.StackCone.bases_eq
#print axioms Elementary.StackCone.orderIso_iff
#print axioms Elementary.StackCone.orderIso_iff_mutual
#print axioms Elementary.StackCone.rigidity
