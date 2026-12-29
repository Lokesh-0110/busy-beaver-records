import Robust.Oracle

/-!
# Parameter-free definability of Turing reducibility

For the concrete programs of Robust.Oracle the entire proof, including
the numbering theorem, has no extra hypotheses. The first theorem is the
language-level criterion. The next two give the pure order definition,
on arbitrary representatives and on the quotient.
-/

namespace Robust.VM

def degrees : DegreeOrder Poly sumL := poly_eq ▸ polyOrder library
abbrev Degree := degrees.Degree

theorem criterion (X D : Lang) : Turing X D ↔ RepSpec Poly sumL X D := by
  rw [poly_eq, turing_eq]
  exact Robust.criterion adequate X D

theorem onRepresentatives (X D : Lang) :
    parameterFree.Holds degrees.le (bindTwo (degrees.deg X) (degrees.deg D)) ↔ Turing X D :=
  (degrees.rep X D).trans (criterion X D).symm

theorem parameterFreeDefinability (x d : Degree) :
    parameterFree.Holds degrees.le (bindTwo x d) ↔ degrees.descend Turing x d :=
  degrees.definable criterion x d

theorem representatives (X D : Lang) :
    degrees.descend Turing (degrees.deg X) (degrees.deg D) ↔ Turing X D :=
  degrees.descend_deg criterion X D

theorem withJoin (x d : Degree) :
    joinFormula.EA degrees.le degrees.sup x d ↔ degrees.descend Turing x d :=
  degrees.definable_join criterion x d

theorem recursive (X : Lang) :
    recursiveFormula.Holds degrees.le (fun _ => degrees.deg X) ↔ Turing X nilLang :=
  degrees.recursive_rep criterion X nilLang (fun _ => poly_iff.mpr (Fast.const false))

/-- Even the formula can be existentially quantified outside the structure.
It is a single expression for all choices of both languages. -/
theorem exists_definition :
    ∃ φ : Formula (Fin 2), ∀ X D : Lang,
      φ.Holds degrees.le (bindTwo (degrees.deg X) (degrees.deg D)) ↔ Turing X D :=
  ⟨parameterFree, onRepresentatives⟩

end Robust.VM
