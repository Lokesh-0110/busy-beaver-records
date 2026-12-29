import Separation.Degree
import Separation.Meas

/-!
# The image of a map on degrees

A lift of a join homomorphism preserves reducibility. Its values on joins
agree with the corresponding joins up to mutual reducibility. If some
value of the lift bounds every value, the quotient map is constant on a
cone and its image admits an enumeration.
-/

namespace Sep.Image

variable {M E P : Model}

/-- Interleaving representatives descends to the quotient. -/
def djoin (x y : Degree M) : Degree M :=
  Quotient.liftOn₂ (s₁ := M.setoid) (s₂ := M.setoid) x y
    (fun a b => degree M (join a b)) (by
      intro a b c d ha hb
      exact degree_eq.mpr
        ⟨M.lub (M.trans ha.1 (M.left c d)) (M.trans hb.1 (M.right c d)),
         M.lub (M.trans ha.2 (M.left a b)) (M.trans hb.2 (M.right a b))⟩)

theorem djoin_degree (x y : Real) :
    djoin (degree M x) (degree M y) = degree M (join x y) := rfl

theorem le_djoin_left (x y : Degree M) : x ≤ djoin x y := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep (s := M.setoid) x
  obtain ⟨b, rfl⟩ := Quotient.exists_rep (s := M.setoid) y
  exact M.left a b

theorem le_djoin_right (x y : Degree M) : y ≤ djoin x y := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep (s := M.setoid) x
  obtain ⟨b, rfl⟩ := Quotient.exists_rep (s := M.setoid) y
  exact M.right a b

theorem djoin_le {x y z : Degree M} (hx : x ≤ z) (hy : y ≤ z) :
    djoin x y ≤ z := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep (s := M.setoid) x
  obtain ⟨b, rfl⟩ := Quotient.exists_rep (s := M.setoid) y
  obtain ⟨c, rfl⟩ := Quotient.exists_rep (s := M.setoid) z
  exact M.lub (degree_le.mp hx) (degree_le.mp hy)

theorem le_iff_djoin {x y : Degree M} : x ≤ y ↔ djoin x y = y :=
  ⟨fun xy => Degree.le_antisymm (djoin_le xy (Degree.le_refl y)) (le_djoin_right x y),
   fun e => e ▸ le_djoin_left x y⟩

def PreservesJoins (h : Degree E → Degree P) : Prop :=
  ∀ x y, h (djoin x y) = djoin (h x) (h y)

def HasBorelLift (h : Degree E → Degree P) : Prop :=
  ∃ F : Real → Real, Meas F ∧ ∀ x, degree P (F x) = h (degree E x)

variable {h : Degree E → Degree P} {F : Real → Real}

theorem PreservesJoins.mono (hj : PreservesJoins h) {x y : Degree E} (hxy : x ≤ y) :
    h x ≤ h y := by
  rw [le_iff_djoin, ← hj, le_iff_djoin.mp hxy]

theorem lift_mono (hj : PreservesJoins h) (hl : ∀ x, degree P (F x) = h (degree E x)) :
    ∀ {a b}, E.le a b → P.le (F a) (F b) := by
  intro a b ab
  rw [← degree_le, hl, hl]
  exact hj.mono (degree_le.mpr ab)

theorem lift_join_equiv (hj : PreservesJoins h)
    (hl : ∀ x, degree P (F x) = h (degree E x)) (a b : Real) :
    P.Equiv (F (join a b)) (join (F a) (F b)) := by
  rw [← degree_eq, hl, ← djoin_degree, ← djoin_degree, hj, hl, hl]

theorem lift_join (hj : PreservesJoins h) (hl : ∀ x, degree P (F x) = h (degree E x)) :
    ∀ a b, P.le (F (join a b)) (join (F a) (F b)) :=
  fun a b => (lift_join_equiv hj hl a b).1

/-- The image as a subtype of the target order. -/
def Range (h : Degree E → Degree P) := { y : Degree P // ∃ x, h x = y }

/-- A greatest attained value, constancy on the cone above a preimage,
and a surjective enumeration of the image, allowing repetitions. -/
def Conclusion (h : Degree E → Degree P) : Prop :=
  (∃ a, (∀ b, h b ≤ h a) ∧ ∀ b, a ≤ b → h b = h a) ∧
  ∃ e : Nat → Range h, ∀ y, ∃ n, e n = y

/-- Turn a countable cover into a surjection by using a fixed value of
the map for any index that misses its range. This is a set-theoretic
enumeration with no effectiveness assertion. -/
theorem surjectionOfCover {α β : Type} (f : α → β) (a : α) (v : Nat → β)
    (covers : ∀ b, ∃ i, v i = f b) :
    ∃ e : Nat → {y : β // ∃ x, f x = y}, ∀ y, ∃ n, e n = y := by
  classical
  let e : Nat → {y : β // ∃ x, f x = y} := fun i =>
    if hit : ∃ x, f x = v i then ⟨v i,hit⟩ else ⟨f a,a,rfl⟩
  refine ⟨e,?_⟩
  rintro ⟨_,b,rfl⟩
  obtain ⟨i,hi⟩ := covers b
  refine ⟨i, ?_⟩
  unfold e
  rw [dif_pos (show ∃ x, f x = v i from ⟨b,hi.symm⟩)]
  exact Subtype.ext hi

/-- List outputs relative to a representative of the maximum. -/
theorem enumerate (a : Degree E) (hmax : ∀ b, h b ≤ h a) :
    ∃ e : Nat → Range h, ∀ y, ∃ n, e n = y := by
  apply surjectionOfCover h a (fun n => degree P (P.run n (h a).out))
  intro b
  have le : degree P (h b).out ≤ degree P (h a).out := by
    rw [Degree.out_eq, Degree.out_eq]
    exact hmax b
  obtain ⟨n, hn⟩ := degree_le.mp le
  exact ⟨n, by rw [hn, Degree.out_eq]⟩

theorem of_greatest (hj : PreservesJoins h)
    (hl : ∀ x, degree P (F x) = h (degree E x))
    (ht : ∃ x, ∀ y, P.le (F y) (F x)) : Conclusion h := by
  obtain ⟨x, hx⟩ := ht
  have hmax : ∀ b, h b ≤ h (degree E x) := by
    intro b
    obtain ⟨y, rfl⟩ := Quotient.exists_rep (s := E.setoid) b
    exact (hl y) ▸ (hl x) ▸ degree_le.mpr (hx y)
  exact ⟨⟨degree E x, hmax, fun b hab =>
    Degree.le_antisymm (hmax b) (hj.mono hab)⟩, enumerate _ hmax⟩

end Sep.Image
