import Robust.Restart

/-!
# Definability for one clocked and unclocked interpreter

The interpreter has both a raw stack mode and a unary restart mode.
The only hypothesis is the translation of boolean programs in the
combinator language to polynomially clocked raw stack programs.
-/

namespace Robust.Stack

/-- The order on equivalence classes for the clocked interpreter. -/
def degrees (compile : Compilation) : DegreeOrder Bounded sumL :=
  bounded_eq compile ▸ polyOrder machines

theorem machine_criterion (compile : Compilation) (X D : Lang) :
    Restart X D ↔ RepSpec Bounded sumL X D := by
  rw [restart_eq compile, bounded_eq compile]
  exact criterion (adequate compile) X D

/-- For arbitrary binary languages, the pure order formula evaluated on
their polynomial-time degrees expresses unbounded relative computability. -/
theorem onRepresentatives (compile : Compilation) (X D : Lang) :
    parameterFree.Holds (degrees compile).le
      (bindTwo ((degrees compile).deg X) ((degrees compile).deg D)) ↔ Restart X D :=
  ((degrees compile).rep X D).trans (machine_criterion compile X D).symm

/-- The parameter-free definition on the quotient itself. -/
theorem parameterFreeDefinability (compile : Compilation) (x d : (degrees compile).Degree) :
    parameterFree.Holds (degrees compile).le (bindTwo x d) ↔
      (degrees compile).descend Restart x d :=
  (degrees compile).definable (machine_criterion compile) x d

/-- In the language with join, the prefix is ∃∃∃∃∀∀. -/
theorem withJoin (compile : Compilation) (x d : (degrees compile).Degree) :
    joinFormula.EA (degrees compile).le (degrees compile).sup x d ↔
      (degrees compile).descend Restart x d :=
  (degrees compile).definable_join (machine_criterion compile) x d

/-- The same semantics results from any choice of representatives. -/
theorem representatives (compile : Compilation) (X D : Lang) :
    (degrees compile).descend Restart ((degrees compile).deg X) ((degrees compile).deg D) ↔
      Restart X D :=
  (degrees compile).descend_deg (machine_criterion compile) X D

/-- Recursiveness is also definable with no degree named in the syntax. -/
theorem recursive (compile : Compilation) (X : Lang) :
    recursiveFormula.Holds (degrees compile).le (fun _ => (degrees compile).deg X) ↔
      Restart X nilLang := by
  apply (degrees compile).recursive_rep (machine_criterion compile)
  intro D
  rw [bounded_eq compile]
  exact Fast.const false

/-- Raw unclocked stack programs always give positive instances. The
restart controller is used for the other implication of the main result. -/
theorem of_raw (compile : Compilation) {X D : Lang} (h : Turing X D) :
    parameterFree.Holds (degrees compile).le
      (bindTwo ((degrees compile).deg X) ((degrees compile).deg D)) :=
  (onRepresentatives compile X D).mpr (of_turing h)

end Robust.Stack
