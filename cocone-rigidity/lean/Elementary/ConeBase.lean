module
public import Elementary.Lift

/-! # Moving a computation between principal upper cones

An arbitrary oracle can be used as an input by first adjoining the
source base. Pulling its image back recovers precisely that join.
For a generic meet we must adjoin the base *before* taking the meet.
-/
@[expose] public section
open Filter Topology OAI.TuringRigidity
open TT (ojoin continuous_ojoin)

namespace Elementary.Cone
variable {a b : EDegree}

/-- Apply the isomorphism to the least degree in its domain above x. -/
noncomputable def up (e : Set.Ici a ≃o Set.Ici b) (x : EDegree) : EDegree :=
  (e ⟨a ⊔ x, Set.mem_Ici.mpr le_sup_left⟩).val

theorem base_le (e : Set.Ici a ≃o Set.Ici b) (x : EDegree) : b ≤ up e x :=
  (e ⟨a ⊔ x, Set.mem_Ici.mpr le_sup_left⟩).property

theorem up_of_le (e : Set.Ici a ≃o Set.Ici b) {x : EDegree} (h : a ≤ x) :
    up e x = (e ⟨x,h⟩).val := by
  have he : (⟨a ⊔ x, Set.mem_Ici.mpr le_sup_left⟩ : Set.Ici a) = ⟨x,h⟩ := Subtype.ext (sup_eq_right.mpr h)
  unfold up
  rw [he]

theorem up_symm (e : Set.Ici a ≃o Set.Ici b) (x : EDegree) :
    up e.symm (up e x) = a ⊔ x := by
  rw [up_of_le _ (base_le e x)]
  exact congrArg Subtype.val (e.symm_apply_apply ⟨a ⊔ x, Set.mem_Ici.mpr le_sup_left⟩)

theorem up_le_iff (e : Set.Ici a ≃o Set.Ici b) {x y : EDegree} :
    up e x ≤ up e y ↔ x ≤ a ⊔ y := by
  change e ⟨a ⊔ x, Set.mem_Ici.mpr le_sup_left⟩ ≤ e ⟨a ⊔ y, Set.mem_Ici.mpr le_sup_left⟩ ↔ _
  rw [e.le_iff_le]
  change a ⊔ x ≤ a ⊔ y ↔ _
  exact ⟨le_sup_right.trans, sup_le le_sup_left⟩

theorem up_mono (e : Set.Ici a ≃o Set.Ici b) : Monotone (up e) :=
  fun _ _ h => (up_le_iff e).mpr (h.trans le_sup_right)

theorem adjoint (e : Set.Ici a ≃o Set.Ici b) {x y : EDegree} :
    x ≤ up e y ↔ up e.symm x ≤ a ⊔ y := by
  rw [← up_symm e y, up_le_iff e.symm, sup_eq_right.mpr (base_le e y)]

theorem up_sup (e : Set.Ici a ≃o Set.Ici b) (x y : EDegree) :
    up e (x ⊔ y) = up e x ⊔ up e y := by
  apply le_antisymm _ (sup_le (up_mono e le_sup_left) (up_mono e le_sup_right))
  have h : b ≤ up e x ⊔ up e y := (base_le e x).trans le_sup_left
  have hx : x ≤ up e.symm (up e x ⊔ up e y) :=
    le_sup_right.trans ((up_symm e x).ge.trans (up_mono e.symm le_sup_left))
  have hy : y ≤ up e.symm (up e x ⊔ up e y) :=
    le_sup_right.trans ((up_symm e y).ge.trans (up_mono e.symm le_sup_right))
  have hw := up_mono e (sup_le hx hy)
  have hh : up e (up e.symm (up e x ⊔ up e y)) = up e x ⊔ up e y :=
    (up_symm e.symm _).trans (sup_eq_right.mpr h)
  rw [hh] at hw
  exact hw

theorem map_join {e : Set.Ici a ≃o Set.Ici b} {A B A' B' : Oracle}
    (h : deg A' = up e (deg A)) (k : deg B' = up e (deg B)) :
    deg (ojoin A' B') = up e (deg (ojoin A B)) := by
  rw [deg_join,deg_join,h,k,up_sup]

theorem map_meet (e : Set.Ici a ≃o Set.Ici b) {x y z : EDegree}
    (h : Lifting.Meet (a ⊔ x) (a ⊔ y) (a ⊔ z)) :
    Lifting.Meet (up e x) (up e y) (up e z) := by
  intro d
  rw [adjoint e, adjoint e (y := x), adjoint e (y := y)]
  exact h _

theorem generic_meet (e : Set.Ici a ≃o Set.Ici b) {Ω : Type} [TopologicalSpace Ω]
    {A B C : Ω → Oracle} (ha : Continuous A) (hb : Continuous B)
    (low : ∀ x, ERed (C x) (A x) ∧ ERed (C x) (B x))
    (vary : ∀ x, ∀ U : Set Ω, IsOpen U → x ∈ U →
      ∃ y ∈ U, B y = B x ∧ ERed (A y) (C x)) :
    ∀ᶠ x in residual Ω, Lifting.Meet (up e (deg (A x))) (up e (deg (B x)))
      (up e (deg (C x))) := by
  obtain ⟨D,hD⟩ := deg_surjective a
  have extend {X Y : Oracle} (h : ERed X Y) : ERed (ojoin D X) (ojoin D Y) := by
    apply deg_le.mp
    rw [deg_join,deg_join]
    exact sup_le_sup_left (deg_le.mpr h) _
  have hm : ∀ᶠ x in residual Ω, Lifting.Meet (deg (ojoin D (A x)))
      (deg (ojoin D (B x))) (deg (ojoin D (C x))) := by
    refine Lifting.generic_meet (continuous_ojoin.comp (continuous_const.prodMk ha))
      (continuous_ojoin.comp (continuous_const.prodMk hb))
      (fun x => ⟨extend (low x).1,extend (low x).2⟩) ?_
    intro x U ho hx
    obtain ⟨y,hy,hb',ha'⟩ := vary x U ho hx
    exact ⟨y,hy,congrArg (ojoin D) hb',extend ha'⟩
  filter_upwards [hm] with x hx
  apply map_meet e
  simpa only [deg_join,hD] using hx

end Elementary.Cone
