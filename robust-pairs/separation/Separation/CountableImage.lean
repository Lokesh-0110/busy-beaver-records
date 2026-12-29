import Separation.ImageGeneric
import Separation.ImageSharp
import Separation.Standard

/-!
# Countable images from elementary to polynomial time

Both degree orders use deterministic multitape oracle Turing machines.
See `Sep.elem_iff` and `Sep.poly_iff` for the statements on binary words.
-/

namespace Sep.Image

/-- The full degree theorem. Only the map, its join law and the existence
of a Borel lift are arguments. In particular the lift need not be one-to-one. -/
theorem countableImage (h : Degree elem → Degree poly)
    (hj : PreservesJoins h) (hb : HasBorelLift h) :
    (∃ a, (∀ b, h b ≤ h a) ∧ ∀ b, a ≤ b → h b = h a) ∧
    ∃ e : Nat → Range h, ∀ y, ∃ n, e n = y :=
  imageTheorem elem_rich poly_fast h hj hb

/-- The same greatest value occurs both on a cone of degrees and on a
comeager set of representatives. -/
theorem genericImage (h : Degree elem → Degree poly)
    (hj : PreservesJoins h) (hb : HasBorelLift h) :
    ∃ a, (∀ b, h b ≤ h a) ∧ (∀ b, a ≤ b → h b = h a) ∧
      Generic (fun X => h (degree elem X) = h a) := by
  obtain ⟨a,ha,hc⟩ := (countableImage h hj hb).1
  exact ⟨a, ha, hc, comeagerMaximum h hj hb ha⟩

/-- At the level of actual languages, a single output suffices as oracle
for an enumeration covering the range. No quotient or choice of lift is needed. -/
theorem representativeImage (F : Real → Real) (mf : Meas F)
    (h : ∀ x y z, elem.le x (join y z) → poly.le (F x) (join (F y) (F z))) :
    ∃ a, (∀ y, ∃ i, poly.run i (F a) = F y) ∧ Generic (fun y => poly.Equiv (F y) (F a)) := by
  obtain ⟨a,ha⟩ := attained elem_rich poly_fast mf h
  exact ⟨a,ha,genericMaximum mf h ha⟩

/-- A matching example, with both a surjection from the naturals onto
the range and an injection of the naturals into it. -/
theorem countableImageSharp :
    ∃ h : Degree elem → Degree poly, PreservesJoins h ∧ HasBorelLift h ∧
      h (degree elem zero) = degree poly zero ∧
      (∃ e : Nat → Range h, ∀ y, ∃ n, e n = y) ∧
      (∃ i : Nat → Range h, ∀ m n, i m = i n → m = n) := by
  obtain ⟨h,hj,hb,hz,hi⟩ := Sharp.sharp elem poly_arrays
  exact ⟨h,hj,hb,hz,(countableImage h hj hb).2,hi⟩

end Sep.Image
