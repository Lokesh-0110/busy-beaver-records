import Separation.Degree
import Separation.Standard
import Separation.Lift
import Separation.Contradiction

/-!
# The polynomial-time and elementary-time Turing degrees are not isomorphic

The main statements quantify over all maps of quotient orders. There are
no regularity or effectiveness assumptions on the proposed isomorphism.
-/
namespace Sep

/-- An order isomorphism, expressed as an onto order embedding.
Injectivity follows from antisymmetry. -/
def Isomorphic (E P : Model) :=
  ∃ f : Degree E → Degree P, (∀ y, ∃ x, f x = y) ∧ ∀ x y, f x ≤ f y ↔ x ≤ y

theorem Isomorphic.symm {E P : Model} (h : Isomorphic E P) : Isomorphic P E := by
  obtain ⟨f,onto,ord⟩ := h
  obtain ⟨g,inv⟩ := Classical.axiomOfChoice onto
  refine ⟨g, fun x => ⟨f x, ?_⟩, fun x y => ?_⟩
  · apply Degree.le_antisymm
    · exact (ord _ _).mp (by rw [inv]; exact Degree.le_refl _)
    · exact (ord _ _).mp (by rw [inv]; exact Degree.le_refl _)
  · rw [← ord,inv,inv]

/-- The model-independent separation theorem. -/
theorem separation {E P : Model} {a : Codec} (ea : ArrayOps E a) (pa : ArrayOps P a)
    (e : Rich E) (p : Fast P) : ¬ Isomorphic E P := by
  rintro ⟨f,onto,ord⟩
  obtain ⟨iso⟩ := reprIso f onto ord
  obtain ⟨F,hF,h⟩ := iso.lift ea pa
  have law {x y} : P.le (F x) (F y) ↔ E.le x y :=
    ⟨fun v => iso.iff.mp (P.trans (h x).2 (P.trans v (h y).1)),
     fun v => P.trans (h x).1 (P.trans (iso.iff.mpr v) (h y).2)⟩
  have surj : ∀ y, ∃ x, P.le (F x) y ∧ P.le y (F x) := by
    intro y
    obtain ⟨x,l,r⟩ := iso.onto y
    exact ⟨x,P.trans (h x).1 l,P.trans r (h x).2⟩
  exact noMeasIso e p ⟨F,law,surj⟩ hF

theorem elementary_not_isomorphic_polynomial : ¬ Isomorphic elem poly :=
  separation elem_arrays poly_arrays elem_rich poly_fast

theorem polynomial_not_isomorphic_elementary : ¬ Isomorphic poly elem :=
  fun h => elementary_not_isomorphic_polynomial h.symm

theorem no_order_isomorphism :
    ¬ ∃ f : Degree poly → Degree elem,
      (∀ y, ∃ x, f x = y) ∧ ∀ x y, f x ≤ f y ↔ x ≤ y :=
  polynomial_not_isomorphic_elementary

end Sep

namespace Robust.Classic
open Sep Sep.Bin

/-- Tagged union in the numerical presentation, transported to binary words. -/
def interleave (X Y : Lang) : Lang := lang (Sep.join (real X) (real Y))

def elementaryDegrees : DegreeOrder Elementary interleave where
  refl X := (elem_iff _ _).mp (elem.refl (real X))
  trans a b := (elem_iff _ _).mp (elem.trans ((elem_iff _ _).mpr a) ((elem_iff _ _).mpr b))
  lub X Y Z := by
    rw [← elem_iff, ← elem_iff, ← elem_iff, interleave,to_real]
    exact ⟨fun h => ⟨elem.trans (elem.left _ _) h,elem.trans (elem.right _ _) h⟩,
      fun h => elem.lub h.1 h.2⟩

abbrev ElementaryDegree := elementaryDegrees.Degree

private noncomputable def source (x : Sep.Degree poly) : Classic.Degree :=
  degrees.deg (lang x.out)
private noncomputable def rep (x : ElementaryDegree) : Lang :=
  Classical.choose (elementaryDegrees.exists_deg x)
private noncomputable def target (x : ElementaryDegree) : Sep.Degree elem :=
  Sep.degree elem (real (rep x))

private theorem source_le (x y : Sep.Degree poly) :
    degrees.le (source x) (source y) ↔ x ≤ y := by
  rw [source,source,degrees.le_deg,← poly_iff,to_real,to_real,← degree_le,
    Sep.Degree.out_eq,Sep.Degree.out_eq]

private theorem target_le (x y : ElementaryDegree) :
    target x ≤ target y ↔ elementaryDegrees.le x y := by
  have hx : elementaryDegrees.deg (rep x) = x :=
    Classical.choose_spec (elementaryDegrees.exists_deg x)
  have hy : elementaryDegrees.deg (rep y) = y :=
    Classical.choose_spec (elementaryDegrees.exists_deg y)
  rw [target,target,degree_le,elem_iff,← elementaryDegrees.le_deg,hx,hy]

private theorem source_onto (x : Classic.Degree) : ∃ y, source y = x := by
  obtain ⟨X,rfl⟩ := degrees.exists_deg x
  refine ⟨Sep.degree poly (real X), (degrees.deg_eq _ _).mpr ?_⟩
  rw [← poly_iff,← poly_iff,to_real]
  exact degree_eq.mp (Sep.Degree.out_eq _)

private theorem target_onto (x : Sep.Degree elem) : ∃ y, target y = x := by
  let a := elementaryDegrees.deg (lang x.out)
  have eq : elementaryDegrees.deg (rep a) = elementaryDegrees.deg (lang x.out) :=
    Classical.choose_spec (elementaryDegrees.exists_deg a)
  have h := (elementaryDegrees.deg_eq _ _).mp eq
  rw [← elem_iff,← elem_iff,to_real] at h
  exact ⟨a,(degree_eq.mpr h).trans x.out_eq⟩

/-- No order isomorphism between the two quotient orders of languages
defined by halting multitape oracle computations. -/
theorem polynomial_not_isomorphic_elementary :
    ¬ ∃ f : Classic.Degree → ElementaryDegree,
      (∀ y, ∃ x, f x = y) ∧
      ∀ x y, elementaryDegrees.le (f x) (f y) ↔ degrees.le x y := by
  rintro ⟨f,surj,ord⟩
  apply Sep.no_order_isomorphism
  refine ⟨fun x => target (f (source x)), ?_, fun x y =>
    (target_le _ _).trans ((ord _ _).trans (source_le x y))⟩
  intro y
  obtain ⟨b,rfl⟩ := target_onto y
  obtain ⟨a,rfl⟩ := surj b
  obtain ⟨x,rfl⟩ := source_onto a
  exact ⟨x,rfl⟩

end Robust.Classic
