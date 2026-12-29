import Robust.SimOracle
import Robust.SimBasic
import Robust.SimLoop
import Robust.FeedFP
import Robust.FinishFP
import Robust.Tapes
import Robust.StackBack
import Robust.Definability

/-!
# Equivalence of the three concrete machine presentations

The two implications out of the VM use an interpreter compiled down to
finite binary-stack code. In particular a default answer on VM timeout
becomes an actual halting answer on the target machine. All statements
below are about a fixed arbitrary oracle D, with no effectiveness
hypothesis on D.
-/

namespace Robust.Low.Sim
open VM

theorem handles (m r tag : Nat) : Handles m r tag := by
  by_cases e : tag = 8
  · subst tag
    exact handles_stack m r
  by_cases t : tag = 10
  · subst tag
    exact handles_trial m r
  by_cases lt : tag < 10
  · exact handles_basic m r tag lt e
  · exact handles_loop m r tag (by omega)

theorem fp_feed {D : Lang} :
    FP D (fun p : Nat × Nat × Value × Word =>
      (eval p.1 p.2.1 p.2.2.1).feed p.2.2.2) :=
  fp_feed_of_handles handles

end Robust.Low.Sim

namespace Robust.VM

theorem poly_iff_halts (X D : Lang) : Poly X D ↔ Stack.HaltsPoly X D :=
  ⟨Low.toStackPoly Low.Sim.fp_feed, fun h => raw_poly h.toPoly⟩

theorem poly_iff_stack (X D : Lang) : Poly X D ↔ Stack.Poly X D :=
  ⟨fun h => ((poly_iff_halts X D).mp h).toPoly, raw_poly⟩

theorem turing_iff_stack (X D : Lang) : Turing X D ↔ Stack.Turing X D :=
  ⟨Low.toStackTuring Low.Sim.fp_feed, raw_turing⟩

end Robust.VM

namespace Robust.TM

theorem poly_iff_vm (X D : Lang) : Poly X D ↔ VM.Poly X D :=
  ⟨poly_to_vm, fun h => of_stack_poly ((VM.poly_iff_halts X D).mp h)⟩

theorem turing_iff_vm (X D : Lang) : Turing X D ↔ VM.Turing X D :=
  ⟨turing_to_vm, fun h => of_stack_turing ((VM.turing_iff_stack X D).mp h)⟩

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

end Robust.TM
