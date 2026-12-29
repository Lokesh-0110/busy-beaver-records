import Cocones

open OAI.TuringRigidity

-- Restate the domains independently of the local abbreviation.
example (a b : Degree) :
    Nonempty (({x : Degree | ¬a ≤ x} : Set Degree) ≃o
              ({x : Degree | ¬b ≤ x} : Set Degree)) ↔ a = b :=
  Cocones.cocones_orderIso_iff a b

example {a b : Degree}
    (e : ({x : Degree | ¬a ≤ x} : Set Degree) ≃o ({x : Degree | ¬b ≤ x} : Set Degree))
    (x : {x : Degree // ¬a ≤ x}) : (e x).val = x.val :=
  Cocones.iso_apply_val e x

#print OAI.TuringRigidity.Reduces
#print OAI.TuringRigidity.Degree
#print Cocones.cc
#check Cocones.schweber
#check Cocones.cocones_orderIso_iff
#check Cocones.iso_apply_val
#check Cocones.rigidity
#print axioms Cocones.borel_lift
#print axioms Cocones.image_ge
#print axioms Cocones.iso_apply_val
#print axioms Cocones.cocones_orderIso_iff
#print axioms Cocones.rigidity
#print axioms Cocones.schweber

-- No hidden assumptions on the countable deletions or on the isomorphism.
example {S T : Set Degree} (hs : S.Countable) (ht : T.Countable)
    (e : ({x : Degree | ∀ d ∈ S, ¬ d ≤ x} : Set Degree) ≃o
         ({x : Degree | ∀ d ∈ T, ¬ d ≤ x} : Set Degree))
    (x : {x : Degree // ∀ d ∈ S, ¬ d ≤ x}) : (e x).val = x.val :=
  Cocones.survivors_iso_apply_val hs ht e x

example {S T : Set Degree} (hs : S.Countable) (ht : T.Countable) :
    Nonempty (({x : Degree | ∀ d ∈ S, ¬ d ≤ x} : Set Degree) ≃o
              ({x : Degree | ∀ d ∈ T, ¬ d ≤ x} : Set Degree)) ↔
      (∀ s ∈ S, ∃ t ∈ T, t ≤ s) ∧ (∀ t ∈ T, ∃ s ∈ S, s ≤ t) :=
  Cocones.survivors_orderIso_iff_coinitial hs ht

#print Cocones.survivors
#print axioms Cocones.survivors_iso_apply_val
#print axioms Cocones.survivors_orderIso_iff
#print axioms Cocones.survivors_orderIso_iff_coinitial
#print axioms Cocones.survivors_rigidity
#print axioms Cocones.Muchnik.intervals_orderIso_iff
#print axioms Cocones.Muchnik.iso_apply_val
#print axioms Cocones.Muchnik.massIntervals_orderIso_iff
#print axioms Cocones.Muchnik.mass_iso_apply_val
#print axioms Cocones.Muchnik.mass_rigidity

open Cocones.Muchnik

-- The intervals are taken in the full order of Muchnik degrees.
example {P Q : Set Oracle} (hp : P.Countable) (hq : Q.Countable) :
    Nonempty (Set.Iic (massDegree P) ≃o Set.Iic (massDegree Q)) ↔
      ((∀ Y ∈ Q, ∃ X ∈ P, Reduces X Y) ∧ (∀ X ∈ P, ∃ Y ∈ Q, Reduces Y X)) := by
  rw [countableIntervals_orderIso_iff hp hq, le_antisymm_iff]
  exact Iff.rfl

example {P Q : Set Oracle} (hp : P.Countable) (hq : Q.Countable)
    (e : Set.Iic (massDegree P) ≃o Set.Iic (massDegree Q)) (d : Set.Iic (massDegree P)) :
    (e d).val = d.val :=
  countable_iso_apply_val hp hq e d

#print axioms Cocones.Muchnik.Upsets.intervals_orderIso_iff
#print axioms Cocones.Muchnik.Upsets.iso_apply_val
#print axioms Cocones.Muchnik.countableIntervals_orderIso_iff
#print axioms Cocones.Muchnik.countable_iso_apply_val
#print axioms Cocones.Muchnik.countable_rigidity
#print axioms Cocones.Muchnik.full_rigidity
