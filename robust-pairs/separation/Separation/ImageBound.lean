import Separation.ImageContradiction
import Separation.ImageDegree
import Separation.Transport

/-!
# Borel join homomorphisms from elementary to polynomial time

The range has a greatest degree. In particular, it is countable and the
map is constant on a cone. Neither surjectivity, injectivity, nor any
restriction on the size of a fibre is needed.
-/

namespace Sep.Image

variable {E P : Model}

/-- The statement on representatives. Either a constant fibre is comeager
in a cylinder and gives the maximum, or a single test bit can be exposed
in every cylinder and the address-space bound is violated. -/
theorem attained {F : Real → Real} (he : Rich E) (hp : Fast P)
    (mf : Meas F) (h : Transport E P F) :
    ∃ x, ∀ y, P.le (F y) (F x) := by
  apply Classical.byContradiction
  intro none
  obtain ⟨i,l,g,k,first,second⟩ := programs he mf h
  obtain ⟨j,r,u,v,le,hu,hv,hu',hv'⟩ := split_bit mf h none g.1 (k+3)
  have pos : 0 < r := by omega
  have all := Gen.all fun m => workGeneric first second le hu hv hu' hv'
    ((cont_tail m).comp cont_query)
  obtain ⟨b,w,t,hw,ht,ha⟩ := initReduction he mf h pos (delta r u v) ((u,g.2),zero,zero)
  exact impossible (F := F) (j := j) (i := i) (l := l) (b := b)
    (δ := delta r u v) hp pos (fun s hs => if_neg (Nat.not_lt.mpr hs))
    (ha.and (all.sub hw ht))

/-- General form. Source and target need only the indicated operations and
moduli, in addition to the ordinary laws of an oracle model. -/
theorem imageTheorem (he : Rich E) (hp : Fast P) (h : Degree E → Degree P)
    (hj : PreservesJoins h) (hb : HasBorelLift h) : Conclusion h := by
  obtain ⟨F,mf,hl⟩ := hb
  apply of_greatest hj hl
  apply attained he hp mf
  intro x y z e
  exact P.trans (lift_mono hj hl e) (lift_join hj hl y z)

end Sep.Image
