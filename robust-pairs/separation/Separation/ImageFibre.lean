import Separation.Meas
import Separation.Dense

/-! Generic constancy on a cylinder forces a greatest degree in the image.
Otherwise a single output bit distinguishes subcylinders of every cylinder. -/

namespace Sep.Image

variable {E P : Model} {F : Real → Real}

/-- The only algebraic condition on the lift. -/
def Transport (E P : Model) (F : Real → Real) : Prop :=
  ∀ x y z, E.le x (join y z) → P.le (F x) (join (F y) (F z))

private theorem cancel (z t : Real) : add (add z t) t = z := by
  funext i
  simp only [add]
  cases z i <;> cases t i <;> rfl

private theorem translate (t : Real) : Spreads (fun z => add z t) := by
  intro z n
  refine ⟨n, fun y hy => ⟨add y t, ?_, cancel y t⟩⟩
  have h := ag_add hy (ag_refl t)
  rw [cancel] at h
  exact h

/-- On a comeager constant fibre, one can simultaneously choose a point and
its translate by the tail of any given real. Their join computes that real,
since restoring its finite prefix is free in the source model. -/
theorem greatest_of_generic
    (hb : Transport E P F)
    {x c : Real} {n : Nat} (hc : Gen x n (fun y => F y = c)) :
    ∀ y, P.le (F y) c := by
  intro y
  let t : Real := fun i => if i < n then false else y i
  have hg : Gen x n (fun z => F (add z t) = c) := by
    have h := Generic.pull hc (cont_id.add (cont_const t)) (translate t)
    apply Generic.mono h
    intro z hz hx
    apply hz
    intro i hi
    change x i = (z i ^^ t i)
    simpa [t,hi] using (show x i = z i from hx i hi)
  obtain ⟨z, _, hz, ht⟩ := (hc.and hg).exists
  have tail : E.le t (join z (add z t)) := by
    have e : add z (add z t) = t := by
      funext i
      simp only [add]
      cases z i <;> cases t i <;> rfl
    have h := E.add z (add z t)
    rw [e] at h
    exact h
  have fin : E.le (add y t) (join z (add z t)) := by
    refine E.finite ⟨n, fun i hi => ?_⟩ _
    simp [add,t,Nat.not_lt.mpr hi]
  have red := E.trans (E.add (add y t) t) (E.lub fin tail)
  rw [cancel] at red
  have out := hb y z (add z t) red
  rw [hz, ht] at out
  exact P.trans out (P.lub (P.refl c) (P.refl c))

/-- A map whose image has no greatest degree has a bit that generically
takes opposite values on two equal-depth refinements of any given ball. -/
theorem split_bit (hm : Meas F)
    (hb : Transport E P F)
    (hn : ¬ ∃ x, ∀ y, P.le (F y) (F x)) (x : Real) (n : Nat) :
    ∃ j r : Nat, ∃ u v : Real, n ≤ r ∧ ag n x u ∧ ag n x v ∧
      Gen u r (fun y => F y j = false) ∧ Gen v r (fun y => F y j = true) := by
  have varied : ∃ j, ¬ ∃ b, Gen x n (fun y => F y j = b) := by
    apply Classical.byContradiction
    intro none
    have each (j : Nat) : ∃ b, Gen x n (fun y => F y j = b) :=
      Classical.byContradiction (fun h => none ⟨j,h⟩)
    obtain ⟨c, hc⟩ := Classical.axiomOfChoice each
    have fibre : Gen x n (fun y => F y = c) := (Gen.all hc).mono fun _ h => funext h
    obtain ⟨w, _, hw⟩ := fibre.exists
    apply hn
    exact ⟨w, by rw [hw]; exact greatest_of_generic hb fibre⟩
  obtain ⟨j, hj⟩ := varied
  have bit : Borel (fun y => F y j = true) :=
    hm (Borel.eq (cont_eval j) (cont_const true))
  obtain ⟨u, a, hu, ha, gu⟩ := bit.failure (fun h => hj ⟨true,h⟩)
  have gfalse := gu.mono (fun y h => Bool.eq_false_iff.mpr h)
  obtain ⟨v, b, hv, _, gv⟩ := bit.regular (x := x) (n := n)
    (fun h => hj ⟨false,h.mono fun _ hy => Bool.eq_false_iff.mpr hy⟩)
  exact ⟨j, max a b, u, v, Nat.le_trans ha (Nat.le_max_left _ _), hu, hv,
    gfalse.sub (ag_refl _) (Nat.le_max_left _ _), gv.sub (ag_refl _) (Nat.le_max_right _ _)⟩

end Sep.Image
