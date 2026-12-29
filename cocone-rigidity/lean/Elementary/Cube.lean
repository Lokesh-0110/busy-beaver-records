module

public import RequestProject.TT.Cantor
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Cocones.Sections

/-!
# Four independent shifts

The mixed difference is defined by four successive binary differences.
Four-linear functions reduce this expression to a single value at the
four displacements. Each elementary difference contributes two corners,
so expanding all four uses precisely sixteen evaluations.
-/

@[expose] public section

open OAI.TuringRigidity Topology Filter

namespace Elementary

abbrev Quad := Fin 4 → Oracle
abbrev Aux := Oracle × Quad

def ox (X Y : Oracle) : Oracle := fun n => X n ^^ Y n

theorem ox_cancel (X Y : Oracle) : ox (ox X Y) Y = X := by
  funext n
  simp [ox]

theorem ox_left (X Y : Oracle) : ox X (ox X Y) = Y := by
  funext n
  simp only [ox, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

theorem ox_assoc (X Y Z : Oracle) : ox (ox X Y) Z = ox X (ox Y Z) := by
  funext n
  exact Bool.xor_assoc _ _ _

theorem continuous_ox {T : Type} [TopologicalSpace T] {X Y : T → Oracle}
    (hx : Continuous X) (hy : Continuous Y) : Continuous fun t => ox (X t) (Y t) := by
  refine continuous_pi fun n => ?_
  have ht : Continuous fun b : Bool × Bool => b.1 ^^ b.2 := continuous_of_discreteTopology
  exact ht.comp (((continuous_apply n).comp hx).prodMk ((continuous_apply n).comp hy))

namespace Switch

def addAll (D e : Quad) : Quad := fun i => ox (D i) (e i)

def toggle (i : Fin 4) (D Y : Quad) : Quad := Function.update D i (Y i)

def flip (i : Fin 4) (e D : Quad) : Quad := toggle i D (addAll D e)

theorem continuous_flip (i : Fin 4) (e : Quad) : Continuous (flip i e) :=
  continuous_id.update i (continuous_ox (continuous_apply i) continuous_const)

theorem flip_twice (i : Fin 4) (e D : Quad) : flip i e (flip i e D) = D := by
  simp [flip, toggle, addAll, ox_cancel]

theorem addAll_flip (i : Fin 4) (e D : Quad) :
    addAll (flip i e D) e = toggle i (addAll D e) D := by
  funext j
  by_cases h : j = i <;> simp [flip, toggle, addAll, h, ox_cancel]

theorem map_toggle (i : Fin 4) (D Y : Quad) (F : Oracle → Oracle) :
    F ∘ toggle i D Y = toggle i (F ∘ D) (F ∘ Y) := by
  funext j
  by_cases h : j = i <;> simp [toggle, h]

def delta (M : Quad → Oracle) (i : Fin 4) (e D : Quad) : Oracle :=
  ox (M D) (M (flip i e D))

def mixed (M : Quad → Oracle) (e : Quad) : List (Fin 4) → Quad → Oracle
  | [] => M
  | i :: l => delta (mixed M e l) i e

def slots : List (Fin 4) := [0,1,2,3]

/-- Additivity in one argument at a time, with all others fixed. -/
def FourLinear (M : Quad → Oracle) : Prop :=
  ∀ (D : Quad) (i : Fin 4) (X Y : Oracle),
    M (Function.update D i (ox X Y)) =
      ox (M (Function.update D i X)) (M (Function.update D i Y))

theorem FourLinear.single {M : Quad → Oracle} (hm : FourLinear M)
    (i : Fin 4) (e D : Quad) : delta M i e D = M (Function.update D i (e i)) := by
  unfold delta flip toggle addAll
  rw [hm D i (D i) (e i), Function.update_eq_self, ox_left]

def replace (l : List (Fin 4)) (e D : Quad) : Quad := fun j => if j ∈ l then e j else D j

theorem FourLinear.mixed_eq {M : Quad → Oracle} (hm : FourLinear M)
    (l : List (Fin 4)) (hl : l.Nodup) (e D : Quad) :
    mixed M e l D = M (replace l e D) := by
  induction l generalizing D with
  | nil =>
    have h : replace [] e D = D := by funext j; simp [replace]
    rw [mixed, h]
  | cons i l ih =>
    obtain ⟨hi, hl'⟩ := List.nodup_cons.mp hl
    have h1 : replace l e (flip i e D) = flip i e (replace l e D) := by
      funext j
      by_cases h : j = i <;> simp [replace, flip, toggle, addAll, h, hi]
    have h2 : replace (i :: l) e D = Function.update (replace l e D) i (e i) := by
      funext j
      by_cases h : j = i <;> simp [replace, h]
    rw [mixed, delta, ih hl', ih hl', h1, h2]
    exact hm.single i e (replace l e D)

theorem FourLinear.cancel {M : Quad → Oracle} (hm : FourLinear M) (e D : Quad) :
    mixed M e slots D = M e := by
  rw [hm.mixed_eq slots (by decide)]
  have ha : ∀ i : Fin 4, i ∈ slots := by decide
  have h : replace slots e D = e := by funext i; simp [replace, ha]
  rw [h]

end Switch
end Elementary
