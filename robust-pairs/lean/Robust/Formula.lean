import Std

/-!
# The parameter-free formula

The degree-theoretic criterion is `Spec`. The expression `parameterFree` is
a formula with two free variables in the pure order language. Its only
atoms compare variables. No particular degree, machine or oracle can
appear in the syntax.

In an upper semilattice, a point is below a join iff it lies below every
common upper bound. Two finite joins coincide iff they have the same
upper bounds. These two observations eliminate all occurrences of join.
-/

namespace Robust

/-- The robust common lower bound condition above `d`. -/
def K {α : Type} (r : α → α → Prop) (join : α → α → α) (d a b : α) : Prop :=
  ∀ z w, r d z → r w (join a z) → r w (join b z) → r w z

/-- The semantic criterion, with `a,c` and `b,e` as opposite pairs. -/
def Spec {α : Type} (r : α → α → Prop) (join : α → α → α) (x d : α) : Prop :=
  r x d ∨ ∃ a b c e, (r d a ∧ ¬ r a d) ∧ (r d b ∧ ¬ r b d) ∧
    (r d c ∧ ¬ r c d) ∧ (r d e ∧ ¬ r e d) ∧ join x d = join (join a b) (join c e) ∧
    K r join d a c ∧ K r join d b e

/-- The type index lists exactly the available variables. Under a binder,
`none` denotes the bound variable and `some v` denotes the old variable `v`. -/
inductive Formula : Type → Type 1 where
  | le {ι} : ι → ι → Formula ι
  | neg {ι} : Formula ι → Formula ι
  | conj {ι} : Formula ι → Formula ι → Formula ι
  | disj {ι} : Formula ι → Formula ι → Formula ι
  | imp {ι} : Formula ι → Formula ι → Formula ι
  | iff {ι} : Formula ι → Formula ι → Formula ι
  | all {ι} : Formula (Option ι) → Formula ι
  | ex {ι} : Formula (Option ι) → Formula ι

variable {ι α : Type}

private def pushVar (v : ι → α) (a : α) : Option ι → α
  | none => a
  | some i => v i

/-- First-order semantics with an interpretation of the sole relation. -/
def Formula.Holds {ι : Type} (f : Formula ι) (r : α → α → Prop) (v : ι → α) : Prop :=
  match f with
  | .le i j => r (v i) (v j)
  | .neg p => ¬ p.Holds r v
  | .conj p q => p.Holds r v ∧ q.Holds r v
  | .disj p q => p.Holds r v ∨ q.Holds r v
  | .imp p q => p.Holds r v → q.Holds r v
  | .iff p q => p.Holds r v ↔ q.Holds r v
  | .all p => ∀ a, p.Holds r (pushVar v a)
  | .ex p => ∃ a, p.Holds r (pushVar v a)

private def strictF (i j : ι) : Formula ι :=
  .conj (.le i j) (.neg (.le j i))

private def belowF (w a b : ι) : Formula ι :=
  .all (.imp (.le (some a) none)
    (.imp (.le (some b) none) (.le (some w) none)))

private def robustF (d a b : ι) : Formula ι :=
  -- Introduce z, then w.
  .all (.all (.imp (.le (some (some d)) (some none))
    (.imp (belowF none (some (some a)) (some none))
      (.imp (belowF none (some (some b)) (some none)) (.le none (some none))))))

private def sameF (x d a b c e : ι) : Formula ι :=
  .all (.iff
    (.conj (.le (some x) none) (.le (some d) none))
    (.conj (.conj (.le (some a) none) (.le (some b) none))
           (.conj (.le (some c) none) (.le (some e) none))))

private def matrixF (x d a b c e : ι) : Formula ι :=
  .conj (strictF d a) (.conj (strictF d b)
    (.conj (strictF d c) (.conj (strictF d e)
      (.conj (sameF x d a b c e) (.conj (robustF d a c) (robustF d b e))))))

private def binaryF (x d : ι) : Formula ι :=
  .disj (.le x d) (.ex (.ex (.ex (.ex (matrixF
    (some (some (some (some x)))) (some (some (some (some d))))
    (some (some (some none))) (some (some none)) (some none) none)))))

/-- The free variables are 0 for x and 1 for d. The four witnesses are
bound in the order a, b, c, e. -/
def parameterFree : Formula (Fin 2) := binaryF 0 1

/-- Bind d to a least element, expressed in the same order language. -/
def recursiveFormula : Formula (Fin 1) :=
  .ex (.conj (.all (.le (some none) none)) (binaryF (some 0) none))

/-- Interpret the two free variables of a binary formula. -/
def bindTwo (x d : α) (i : Fin 2) : α := if i = 0 then x else d

section
variable (r : α → α → Prop) (join : α → α → α)
  (refl : ∀ a, r a a)
  (antisymm : ∀ {a b}, r a b → r b a → a = b)
  (trans : ∀ {a b c}, r a b → r b c → r a c)
  (lub : ∀ a b z, r (join a b) z ↔ r a z ∧ r b z)

include refl trans lub in
private theorem below_sem (v : ι → α) (w a b : ι) :
    (belowF w a b).Holds r v ↔ r (v w) (join (v a) (v b)) := by
  simp only [belowF, Formula.Holds, pushVar]
  constructor
  · intro h
    have h' := (lub (v a) (v b) _).mp (refl _)
    exact h _ h'.1 h'.2
  · exact fun h z ha hb => trans h ((lub _ _ z).mpr ⟨ha, hb⟩)

include refl trans lub in
private theorem robust_sem (v : ι → α) (d a b : ι) :
    (robustF d a b).Holds r v ↔ K r join (v d) (v a) (v b) := by
  simp only [robustF, Formula.Holds, below_sem r join refl trans lub, pushVar, K]

include refl antisymm lub in
private theorem same_sem (v : ι → α) (x d a b c e : ι) :
    (sameF x d a b c e).Holds r v ↔
      join (v x) (v d) = join (join (v a) (v b)) (join (v c) (v e)) := by
  simp only [sameF, Formula.Holds, pushVar, ← lub]
  constructor
  · intro h
    exact antisymm ((h _).mpr (refl _)) ((h _).mp (refl _))
  · intro h z
    rw [h]

include refl antisymm trans lub in
private theorem binary_spec (v : ι → α) (x d : ι) :
    (binaryF x d).Holds r v ↔ Spec r join (v x) (v d) := by
  simp only [binaryF, matrixF, strictF, Formula.Holds,
    same_sem r join refl antisymm lub, robust_sem r join refl trans lub, pushVar, Spec]

include refl antisymm trans lub in
/-- Correctness on any partially ordered set with binary least upper bounds. -/
theorem formula_spec (x d : α) :
    parameterFree.Holds r (bindTwo x d) ↔ Spec r join x d :=
  binary_spec r join refl antisymm trans lub (bindTwo x d) 0 1

include refl antisymm trans lub in
theorem recursive_formula_spec (x d : α) (least : ∀ a, r d a) :
    recursiveFormula.Holds r (fun _ => x) ↔ Spec r join x d := by
  simp only [recursiveFormula, Formula.Holds,
    binary_spec r join refl antisymm trans lub, pushVar]
  constructor
  · rintro ⟨y, hy, hp⟩
    rw [← antisymm (hy d) (least y)]
    exact hp
  · exact fun hp => ⟨d, least, hp⟩

end

/-! ## The quantifier bound with join

The syntax below fixes the prefix. Every matrix has two free variables
`x,d`, four witness slots `a,b,c,e`, and two universal slots `z,w`. The
same universally quantified pair of variables tests both robust pairs.
-/

namespace JoinLanguage

/-- Terms have eight variable symbols and one binary operation. -/
inductive Term where
  | x | d | a | b | c | e | z | w
  | sup (s t : Term)

structure Assignment (α : Type) where
  x : α
  d : α
  a : α
  b : α
  c : α
  e : α
  z : α
  w : α

def Term.eval (j : α → α → α) (v : Assignment α) : Term → α
  | .x => v.x
  | .d => v.d
  | .a => v.a
  | .b => v.b
  | .c => v.c
  | .e => v.e
  | .z => v.z
  | .w => v.w
  | .sup s t => j (s.eval j v) (t.eval j v)

/-- Quantifier-free formulas in the language with join and equality. -/
inductive Matrix where
  | le (s t : Term)
  | eq (s t : Term)
  | neg (p : Matrix)
  | conj (p q : Matrix)
  | disj (p q : Matrix)
  | imp (p q : Matrix)

def Matrix.eval (r : α → α → Prop) (j : α → α → α) (v : Assignment α) : Matrix → Prop
  | .le s t => r (s.eval j v) (t.eval j v)
  | .eq s t => s.eval j v = t.eval j v
  | .neg p => ¬ p.eval r j v
  | .conj p q => p.eval r j v ∧ q.eval r j v
  | .disj p q => p.eval r j v ∨ q.eval r j v
  | .imp p q => p.eval r j v → q.eval r j v

/-- Interpret the formula with prefix ∃a b c e ∀z w. -/
def Matrix.EA (m : Matrix) (r : α → α → Prop) (j : α → α → α) (x d : α) : Prop :=
  ∃ a b c e, ∀ z w, m.eval r j ⟨x,d,a,b,c,e,z,w⟩

end JoinLanguage

open JoinLanguage

private def aboveBase (t : Term) : Matrix :=
  .conj (.le .d t) (.neg (.le t .d))

private def checkPair (s t : Term) : Matrix :=
  .imp (.le .d .z) (.imp (.le .w (.sup s .z))
    (.imp (.le .w (.sup t .z)) (.le .w .z)))

/-- The matrix of the short formula. -/
def joinFormula : Matrix :=
  .disj (.le .x .d)
    (.conj (aboveBase .a) (.conj (aboveBase .b) (.conj (aboveBase .c)
      (.conj (aboveBase .e)
        (.conj (.eq (.sup .x .d) (.sup (.sup .a .b) (.sup .c .e)))
          (.conj (checkPair .a .c) (checkPair .b .e)))))))

/-- The explicit ∃⁴∀² formula with join expresses the same criterion. -/
theorem join_formula_spec (r : α → α → Prop) (join : α → α → α) (x d : α) :
    joinFormula.EA r join x d ↔ Spec r join x d := by
  simp only [Matrix.EA, joinFormula, aboveBase, checkPair, Matrix.eval, Term.eval]
  constructor
  · rintro ⟨a, b, c, e, h⟩
    by_cases hx : r x d
    · exact Or.inl hx
    · have aux := fun z w => (h z w).resolve_left hx
      obtain ⟨ha, hb, hc, he, hj, _⟩ := aux x d
      refine Or.inr ⟨a, b, c, e, ha, hb, hc, he, hj, ?_, ?_⟩
      · exact fun z w => (aux z w).2.2.2.2.2.1
      · exact fun z w => (aux z w).2.2.2.2.2.2
  · rintro (hx | ⟨a, b, c, e, ha, hb, hc, he, hj, h₀, h₁⟩)
    · exact ⟨x, x, x, x, fun _ _ => Or.inl hx⟩
    · exact ⟨a, b, c, e, fun z w => Or.inr ⟨ha, hb, hc, he, hj, h₀ z w, h₁ z w⟩⟩

end Robust
