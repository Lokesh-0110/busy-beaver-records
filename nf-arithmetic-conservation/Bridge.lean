import ConNF.NF.Hailperin
import ConNF.NF.NFUArith

/-!
# Reading a Hailperin model as an NFU structure

The NFU language uses named variables. Hailperin's comprehension theorem
uses de Bruijn indices and type annotations on quantifiers. A map from
names to indices keeps these descriptions in step, including when a
quantifier shadows a previous use of a name.
-/
set_option autoImplicit false

namespace ConNF.NF.NFModel

open NFUCut (Fml)

variable {V : Type}

/-- An upper bound, exclusive, for every name used in the atoms. -/
private def width : Fml → ℕ
  | .mem i j | .eq i j => max i j + 1
  | .set i => i + 1
  | .neg φ | .all _ φ => width φ
  | .and φ ψ => max (width φ) (width ψ)

/-- The new binder has index zero. All other names address the old tail. -/
private def enter (ν : ℕ → ℕ) (x : ℕ) : ℕ → ℕ :=
  Function.update (fun i => ν i + 1) x 0

private theorem enter_lookup {α : Type} {ρ : ℕ → α} {env : List α} {ν : ℕ → ℕ}
    {n : ℕ} (h : ∀ i < n, env[ν i]? = some (ρ i)) (x : ℕ) (a : α) :
    ∀ i < n, (a :: env)[enter ν x i]? = some (Function.update ρ x a i) := by
  intro i hi
  by_cases hx : i = x
  · subst i
    simp [enter]
  · simp [enter, hx, h i hi]

private theorem initial_lookup {α : Type} (ρ : ℕ → α) (n : ℕ) :
    ∀ i < n, ((List.range n).map ρ)[id i]? = some (ρ i) := by
  intro i hi
  simp [hi]

/-- In a pure model a sethood test is always true. -/
private def translate (σ : ℕ → ℕ) : (ℕ → ℕ) → Fml → Fm
  | ν, .mem i j => .mem (ν i) (ν j)
  | ν, .eq i j => .eq (ν i) (ν j)
  | ν, .set i => .eq (ν i) (ν i)
  | ν, .neg φ => .neg (translate σ ν φ)
  | ν, .and φ ψ => .and (translate σ ν φ) (translate σ ν ψ)
  | ν, .all i φ => .all (σ i) (translate σ (enter ν i) φ)

private theorem translate_strat {σ ν : ℕ → ℕ} {φ : Fml} {Γ : List ℕ}
    (hφ : φ.strat σ = true) (h : ∀ i < width φ, Γ[ν i]? = some (σ i)) :
    Strat Γ (translate σ ν φ) := by
  induction φ generalizing ν Γ with
  | mem i j =>
    simp only [Fml.strat, beq_iff_eq] at hφ
    simp only [width] at h
    exact ⟨σ i, h i (by omega), (h j (by omega)).trans (congrArg some hφ)⟩
  | eq i j =>
    simp only [Fml.strat, beq_iff_eq] at hφ
    simp only [width] at h
    exact ⟨σ i, h i (by omega), (h j (by omega)).trans (congrArg some hφ.symm)⟩
  | set i => exact ⟨σ i, h i (Nat.lt_succ_self i), h i (Nat.lt_succ_self i)⟩
  | neg φ ih => exact ih hφ h
  | and φ ψ ihφ ihψ =>
    simp only [Fml.strat, Bool.and_eq_true] at hφ
    exact ⟨ihφ hφ.1 fun i hi => h i (lt_of_lt_of_le hi (le_max_left _ _)),
      ihψ hφ.2 fun i hi => h i (lt_of_lt_of_le hi (le_max_right _ _))⟩
  | all i φ ih =>
    have h' : ∀ j < width φ, Γ[ν j]? = some (σ j) := h
    have hi := enter_lookup h' i (σ i)
    rw [Function.update_eq_self] at hi
    exact ih hφ hi

private theorem translate_sat (mem : V → V → Prop) (σ : ℕ → ℕ)
    (φ : Fml) {ν : ℕ → ℕ} {ρ : ℕ → V} {env : List V}
    (h : ∀ i < width φ, env[ν i]? = some (ρ i)) :
    Sat mem (translate σ ν φ) env ↔ NFUCut.Sat mem (fun _ => True) φ ρ := by
  induction φ generalizing ν ρ env with
  | mem i j =>
    simp only [width] at h
    simp [translate, Sat, NFUCut.Sat, h i (by omega), h j (by omega)]
  | eq i j =>
    simp only [width] at h
    simp [translate, Sat, NFUCut.Sat, h i (by omega), h j (by omega)]
    exact eq_comm
  | set i => simp [translate, Sat, NFUCut.Sat, h i (Nat.lt_succ_self i)]
  | neg φ ih => exact not_congr (ih h)
  | and φ ψ ihφ ihψ =>
    exact and_congr (ihφ fun i hi => h i (lt_of_lt_of_le hi (le_max_left _ _)))
      (ihψ fun i hi => h i (lt_of_lt_of_le hi (le_max_right _ _)))
  | all i φ ih => exact forall_congr' fun a => ih (enter_lookup h i a)

/-- A pure NF structure satisfies the named-variable NFU comprehension scheme,
with every object interpreted as a set. -/
noncomputable def asU (M : NFModel V) : NFUCut.Model V where
  mem := M.mem
  isSet := fun _ => True
  isSet_of_mem := fun _ => trivial
  ext := fun _ _ h => M.isNF.ext _ _ h
  comp := by
    intro σ φ x hφ ρ
    have ht := enter_lookup (initial_lookup σ (width φ)) x (σ x)
    rw [Function.update_eq_self] at ht
    obtain ⟨y, hy⟩ := M.isNF.comprehension _ _ _ (translate_strat hφ ht)
      ((List.range (width φ)).map ρ) (by simp)
    exact ⟨y, trivial, fun a => (hy a).trans
      (translate_sat M.mem σ φ (enter_lookup (initial_lookup ρ (width φ)) x a))⟩

end ConNF.NF.NFModel
