import Lean
import Separation

#check Robust.Classic.polynomial_not_isomorphic_elementary
#print axioms Sep.Iso.lift
#print axioms Sep.noMeasIso
#print axioms Sep.separation
#print axioms Sep.poly_iff
#print axioms Sep.elem_iff
#print axioms Robust.Low.EF.tape
#print axioms Sep.no_order_isomorphism
#print axioms Robust.Classic.polynomial_not_isomorphic_elementary

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let deps ← collectAxioms ``Robust.Classic.polynomial_not_isomorphic_elementary
  for decl in deps do
    unless allowed.contains decl do
      throwError "Unexpected dependency {decl}"
