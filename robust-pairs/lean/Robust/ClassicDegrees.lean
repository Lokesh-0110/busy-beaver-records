import Robust.Equivalence
import Robust.ClassicRun
import Robust.ClassicBack

/-!
# The order definition on ordinary multitape oracle degrees

Both predicates quantify over finite programs on two-way infinite
three-symbol tapes. The same machine must halt on all inputs, with an
explicit polynomial clock in the bounded case. Neither relation refers
to the auxiliary VM, the word compiler or the degree formula.
-/

namespace Robust.Classic

theorem poly_iff_stacks (X D : Lang) : Poly X D ↔ Stack.HaltsPoly X D :=
  ⟨poly_to_stacks, of_stack_poly⟩

theorem turing_iff_stacks (X D : Lang) : Turing X D ↔ Stack.Turing X D :=
  ⟨turing_to_stacks, of_stack_turing⟩

theorem poly_iff_vm (X D : Lang) : Poly X D ↔ VM.Poly X D :=
  (poly_iff_stacks X D).trans (VM.poly_iff_halts X D).symm

theorem turing_iff_vm (X D : Lang) : Turing X D ↔ VM.Turing X D :=
  (turing_iff_stacks X D).trans (VM.turing_iff_stack X D).symm

theorem poly_iff_tapes (X D : Lang) : Poly X D ↔ TM.Poly X D :=
  (poly_iff_vm X D).trans (TM.poly_iff_vm X D).symm

theorem turing_iff_tapes (X D : Lang) : Turing X D ↔ TM.Turing X D :=
  (turing_iff_vm X D).trans (TM.turing_iff_vm X D).symm

theorem poly_eq : Poly = VM.Poly :=
  funext fun X => funext fun D => propext (poly_iff_vm X D)

theorem turing_eq : Turing = VM.Turing :=
  funext fun X => funext fun D => propext (turing_iff_vm X D)

def degrees : DegreeOrder Poly sumL := poly_eq.symm ▸ VM.degrees
abbrev Degree := degrees.Degree

theorem criterion (X D : Lang) : Turing X D ↔ RepSpec Poly sumL X D := by
  rw [poly_eq, turing_eq]
  exact VM.criterion X D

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
  degrees.recursive_rep criterion X nilLang (fun D => (poly_iff_vm _ D).mpr (VM.poly_iff.mpr (Fast.const false)))

/-- Even the formula can be existentially quantified outside the structure.
It is a single expression for all choices of both languages. -/
theorem exists_definition :
    ∃ φ : Formula (Fin 2), ∀ X D : Lang,
      φ.Holds degrees.le (bindTwo (degrees.deg X) (degrees.deg D)) ↔ Turing X D :=
  ⟨parameterFree, onRepresentatives⟩

end Robust.Classic
