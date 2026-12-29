import Separation.Base

/-! Pass from the quotient orders of degrees to real representatives. -/

namespace Sep

def Model.setoid (M : Model) : Setoid Real where
  r := M.Equiv
  iseqv := {
    refl := fun x => ⟨M.refl x, M.refl x⟩
    symm := fun h => ⟨h.2, h.1⟩
    trans := fun h k => ⟨M.trans h.1 k.1, M.trans k.2 h.2⟩
  }

/-- Degrees are equivalence classes under mutual reducibility. -/
def Degree (M : Model) := Quotient M.setoid

def degree (M : Model) (x : Real) : Degree M := Quotient.mk M.setoid x

instance (M : Model) : LE (Degree M) where
  le a b := Quotient.liftOn₂ (s₁ := M.setoid) (s₂ := M.setoid) a b M.le (by
    intro x y x' y' hx hy
    exact propext ⟨fun h => M.trans hx.2 (M.trans h hy.1),
      fun h => M.trans hx.1 (M.trans h hy.2)⟩)

variable {M E P : Model}

theorem degree_le {x y : Real} : degree M x ≤ degree M y ↔ M.le x y := Iff.rfl

theorem degree_eq {x y : Real} : degree M x = degree M y ↔ M.Equiv x y :=
  ⟨Quotient.exact (s := M.setoid), Quotient.sound (s := M.setoid)⟩

theorem Degree.le_refl (a : Degree M) : a ≤ a :=
  Quotient.inductionOn (s := M.setoid) (motive := fun a : Degree M => a ≤ a)
    a (fun x => M.refl x)

theorem Degree.le_trans {a b c : Degree M} (h : a ≤ b) (k : b ≤ c) : a ≤ c := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep (s := M.setoid) a
  obtain ⟨y, rfl⟩ := Quotient.exists_rep (s := M.setoid) b
  obtain ⟨z, rfl⟩ := Quotient.exists_rep (s := M.setoid) c
  exact M.trans (degree_le.mp h) (degree_le.mp k)

theorem Degree.le_antisymm {a b : Degree M} (h : a ≤ b) (k : b ≤ a) : a = b := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep (s := M.setoid) a
  obtain ⟨y, rfl⟩ := Quotient.exists_rep (s := M.setoid) b
  exact degree_eq.mpr ⟨degree_le.mp h, degree_le.mp k⟩

/-- Choose a representative for each degree. -/
noncomputable def Degree.out (a : Degree M) : Real :=
  Classical.choose (Quotient.exists_rep (s := M.setoid) a)

theorem Degree.out_eq (a : Degree M) : degree M a.out = a :=
  Classical.choose_spec (Quotient.exists_rep (s := M.setoid) a)

/-- Any isomorphism between the quotient orders induces a real map which
preserves and reflects reducibility and is onto up to mutual reducibility.
There is no regularity hypothesis on this map. -/
theorem reprIso (f : Degree E → Degree P) (onto : ∀ y, ∃ x, f x = y)
    (iff : ∀ x y, f x ≤ f y ↔ x ≤ y) : Nonempty (Iso E P) := by
  refine ⟨⟨fun x => (f (degree E x)).out, ?_, ?_⟩⟩
  · intro x y
    rw [← degree_le, Degree.out_eq, Degree.out_eq]
    exact iff _ _
  · intro y
    obtain ⟨a, ha⟩ := onto (degree P y)
    refine ⟨a.out, degree_eq.mp ?_⟩
    rw [Degree.out_eq, Degree.out_eq, ha]

end Sep
