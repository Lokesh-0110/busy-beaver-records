import Lean
import Separation.ClassicImage

#check Robust.Classic.countableImage
#print Robust.Classic.HasBorelLift
#print axioms Robust.Classic.countableImage

open Sep Sep.Image

#check countableImage
#check genericImage
#check representativeImage
#check countableImageSharp
#check elem_iff
#check poly_iff
#print HasBorelLift
#print PreservesJoins
#print Range
#print axioms greatest_of_generic
#print axioms attained
#print axioms imageTheorem
#print axioms countableImage
#print axioms genericImage
#print axioms representativeImage
#print axioms countableImageSharp
#print axioms elem_iff
#print axioms poly_iff

-- These example types independently check the quantifiers of the theorem.
example (h : Degree elem → Degree poly)
    (hj : ∀ x y, h (djoin x y) = djoin (h x) (h y))
    (hb : ∃ F : Real → Real, Meas F ∧ ∀ x, degree poly (F x) = h (degree elem x)) :
    ∃ a, (∀ b, h b ≤ h a) ∧ ∀ b, a ≤ b → h b = h a :=
  (countableImage h hj hb).1

example (h : Degree elem → Degree poly)
    (hj : ∀ x y, h (djoin x y) = djoin (h x) (h y))
    (hb : ∃ F : Real → Real, Meas F ∧ ∀ x, degree poly (F x) = h (degree elem x)) :
    ∃ e : Nat → {y : Degree poly // ∃ x, h x = y}, ∀ y, ∃ n, e n = y :=
  (countableImage h hj hb).2

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in [``Robust.Classic.countableImage, ``Sep.Image.countableImage,
      ``Sep.Image.genericImage, ``Sep.Image.representativeImage,
      ``Sep.Image.countableImageSharp, ``Sep.Image.imageTheorem] do
    let deps ← collectAxioms thm
    for decl in deps do
      unless allowed.contains decl do
        throwError "Unexpected dependency {decl} in {thm}"
