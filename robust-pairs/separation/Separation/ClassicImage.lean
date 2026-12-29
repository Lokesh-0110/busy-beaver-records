import Separation
import Separation.CountableImage

/-!
# The countable-image theorem for quotient orders of binary languages

The polynomial degrees here are exactly the ones used by the formal
definability theorem. The two binary join implementations agree in degree
by the least-upper-bound property.
-/

namespace Robust.Classic

open Sep Sep.Bin

private theorem output_le (X Y : Real) :
    degrees.le (degrees.deg (lang X)) (degrees.deg (lang Y)) ↔ poly.le X Y := by
  rw [degrees.le_deg, ← poly_iff, to_real, to_real]

private theorem output_join (X Y : Real) :
    degrees.deg (lang (Sep.join X Y)) =
      degrees.sup (degrees.deg (lang X)) (degrees.deg (lang Y)) := by
  apply degrees.le_antisymm
  · obtain ⟨Z,hZ⟩ := degrees.exists_deg (degrees.sup (degrees.deg (lang X)) (degrees.deg (lang Y)))
    have both := (degrees.sup_le _ _ _).mp (degrees.le_refl
      (degrees.sup (degrees.deg (lang X)) (degrees.deg (lang Y))))
    rw [← hZ] at both ⊢
    rw [← to_lang Z,output_le] at both ⊢
    exact poly.lub both.1 ((output_le _ _).mp both.2)
  · exact (degrees.sup_le _ _ _).mpr
      ⟨(output_le _ _).mpr (poly.left X Y), (output_le _ _).mpr (poly.right X Y)⟩

/-- A Borel lift, using the bijection between words and natural numbers. -/
def HasBorelLift (h : ElementaryDegree → Classic.Degree) : Prop :=
  ∃ F : Real → Real, Meas F ∧
    ∀ X, degrees.deg (lang (F X)) = h (elementaryDegrees.deg (lang X))

/-- A binary join homomorphism with a Borel lift attains a greatest value,
is constant above a preimage of that value, and has countable range. -/
theorem countableImage (h : ElementaryDegree → Classic.Degree)
    (hj : ∀ x y, h (elementaryDegrees.sup x y) = degrees.sup (h x) (h y))
    (hb : HasBorelLift h) :
    (∃ a, (∀ b, degrees.le (h b) (h a)) ∧ ∀ b, elementaryDegrees.le a b → h b = h a) ∧
      ∃ e : Nat → {y : Classic.Degree // ∃ x, h x = y}, ∀ y, ∃ n, e n = y := by
  obtain ⟨F,mf,hl⟩ := hb
  have mono {x y} (le : elementaryDegrees.le x y) : degrees.le (h x) (h y) := by
    have eq : elementaryDegrees.sup x y = y :=
      elementaryDegrees.le_antisymm
        ((elementaryDegrees.sup_le _ _ _).mpr ⟨le,elementaryDegrees.le_refl _⟩)
        ((elementaryDegrees.sup_le _ _ _).mp (elementaryDegrees.le_refl _)).2
    have ht := (degrees.sup_le _ _ _).mp (degrees.le_refl (degrees.sup (h x) (h y)))
    rw [← hj, eq] at ht
    exact ht.1
  have transport : Sep.Image.Transport elem poly F := by
    intro X Y Z red
    rw [← output_le, output_join, hl, hl, hl, ← hj]
    apply mono
    rw [elementaryDegrees.sup_deg, elementaryDegrees.le_deg, ← elem_iff, interleave,
      to_real, to_real, to_real, to_real]
    exact red
  obtain ⟨A,ha,_⟩ := Sep.Image.representativeImage F mf transport
  let a := elementaryDegrees.deg (lang A)
  have covers (b : ElementaryDegree) :
      ∃ i, degrees.deg (lang (poly.run i (F A))) = h b := by
    obtain ⟨X,rfl⟩ := elementaryDegrees.exists_deg b
    obtain ⟨i,hi⟩ := ha (real X)
    exact ⟨i, by rw [hi,hl,to_lang]⟩
  have top (b : ElementaryDegree) : degrees.le (h b) (h a) := by
    obtain ⟨i,hi⟩ := covers b
    rw [← hi, show h a = _ from (hl A).symm, output_le]
    exact ⟨i,rfl⟩
  exact ⟨⟨a,top,fun b le => degrees.le_antisymm (top b) (mono le)⟩,
    Sep.Image.surjectionOfCover h a (fun i => degrees.deg (lang (poly.run i (F A)))) covers⟩

end Robust.Classic
