module

public import Cocones.Main
public import Mathlib.Order.UpperLower.Principal

/-!
# Muchnik intervals with countably generated upper endpoints

`UpperSet Degree` has reverse inclusion as its order. Below an upset a,
the underlying Turing degrees outside a are first-order interpretable.
When both upsets are countably generated, rigidity on those complements
determines the action of the isomorphism on every element.
-/

@[expose] public section

open OAI.TuringRigidity

namespace Cocones.Muchnik

namespace Upsets

abbrev Interval (a : UpperSet Degree) := Set.Iic a

def outside (a : UpperSet Degree) : Set Degree := {x | x ∉ a}

/-- The upset is a union of countably many principal upper cones. -/
def Generated (a : UpperSet Degree) : Prop :=
  ∃ S : Set Degree, S.Countable ∧ outside a = survivors S

variable {a b : UpperSet Degree}

/-- Adjoin the upper cone of x to a. -/
def point (x : outside a) : Interval a :=
  ⟨a ⊓ UpperSet.Ici x.val,
   show a ⊓ UpperSet.Ici x.val ≤ a from inf_le_left⟩

theorem le_point_iff (U : Interval a) (x : outside a) :
    U ≤ point x ↔ x.val ∈ U.val := by
  change U.val ≤ a ⊓ UpperSet.Ici x.val ↔ _
  rw [le_inf_iff, UpperSet.le_Ici (a := x.val)]
  exact ⟨And.right, fun h => ⟨U.property, h⟩⟩

theorem point_le_iff (x y : outside a) : point x ≤ point y ↔ x ≤ y := by
  rw [le_point_iff]
  change y.val ∈ a ⊓ UpperSet.Ici x.val ↔ _
  rw [UpperSet.mem_inf_iff, UpperSet.mem_Ici_iff]
  exact ⟨fun h => h.resolve_left y.property, Or.inr⟩

theorem point_injective : Function.Injective (point (a := a)) := fun x y h =>
  le_antisymm ((point_le_iff x y).mp h.le) ((point_le_iff y x).mp h.ge)

/-- A first-order characterisation of the points. The witness for x
is the complement of the principal lower set of x. -/
def IsPoint (U : Interval a) : Prop := ∃ V : Interval a, ∀ W, W ≤ U ↔ ¬ V ≤ W

theorem isPoint_point (x : outside a) : IsPoint (point x) := by
  let V : UpperSet Degree := ⟨{y | ¬ y ≤ x.val}, fun _ _ hij h h' => h (hij.trans h')⟩
  have hV : V ≤ a := fun _ hy hyx => x.property (a.upper hyx hy)
  refine ⟨⟨V, hV⟩, fun W => ?_⟩
  rw [le_point_iff]
  change x.val ∈ W.val ↔ ¬ ((W.val : Set Degree) ⊆ V)
  constructor
  · exact fun h hs => hs h le_rfl
  · intro hn
    by_contra h
    exact hn (fun _ hy hyx => h (W.val.upper hyx hy))

theorem isPoint_iff (U : Interval a) : IsPoint U ↔ ∃ x : outside a, point x = U := by
  constructor
  · rintro ⟨V, h⟩
    have hn := (h U).mp le_rfl
    obtain ⟨x, hx, hx'⟩ :=
      Set.not_subset.mp (show ¬ ((U.val : Set Degree) ⊆ V.val) from hn)
    have ha : x ∈ outside a := fun hax => hx' (V.property hax)
    let z : outside a := ⟨x, ha⟩
    exact ⟨z, le_antisymm ((h _).mpr fun hv => hx' ((le_point_iff V z).mp hv))
      ((le_point_iff U z).mpr hx)⟩
  · rintro ⟨x, rfl⟩
    exact isPoint_point x

theorem map_point (e : Interval a ≃o Interval b) (x : outside a) :
    ∃ y : outside b, point y = e (point x) := by
  apply (isPoint_iff _).mp
  obtain ⟨V, h⟩ := isPoint_point x
  refine ⟨e V, fun W => ?_⟩
  obtain ⟨U, rfl⟩ := e.surjective W
  rw [e.le_iff_le, e.le_iff_le, h]

/-- An interval isomorphism restricts to an isomorphism of the complementary
sets of Turing degrees. -/
theorem restrict (e : Interval a ≃o Interval b) :
    ∃ f : outside a ≃o outside b, ∀ x, point (f x) = e (point x) := by
  choose g hg using map_point e
  have ho : ∀ x y, g x ≤ g y ↔ x ≤ y := by
    intro x y
    rw [← point_le_iff, hg, hg, e.le_iff_le, point_le_iff]
  have hs : Function.Surjective g := by
    intro y
    obtain ⟨x, hx⟩ := map_point e.symm y
    exact ⟨x, point_injective (by rw [hg, hx, e.apply_symm_apply])⟩
  exact ⟨OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff g ho) hs, hg⟩

private theorem fixed (ha : Generated a) (hb : Generated b)
    (f : outside a ≃o outside b) (x : outside a) : (f x).val = x.val := by
  obtain ⟨S,hs,hS⟩ := ha
  obtain ⟨T,ht,hT⟩ := hb
  have h {U V : Set Degree} (hu : U = survivors S) (hv : V = survivors T) :
      ∀ (g : U ≃o V) (y : U), (g y).val = y.val := by
    subst U V
    exact survivors_iso_apply_val hs ht
  exact h hS hT f x

theorem base_eq (ha : Generated a) (hb : Generated b) (e : Interval a ≃o Interval b) :
    a = b := by
  obtain ⟨f, _⟩ := restrict e
  apply SetLike.ext
  intro x
  constructor
  · intro hx
    by_contra hn
    have he : (f.symm ⟨x,hn⟩).val = x := fixed hb ha f.symm _
    exact (f.symm ⟨x,hn⟩).property (he.symm ▸ hx)
  · intro hx
    by_contra hn
    have he : (f ⟨x,hn⟩).val = x := fixed ha hb f _
    exact (f ⟨x,hn⟩).property (he.symm ▸ hx)

theorem intervals_orderIso_iff (ha : Generated a) (hb : Generated b) :
    Nonempty (Interval a ≃o Interval b) ↔ a = b := by
  constructor
  · rintro ⟨e⟩
    exact base_eq ha hb e
  · rintro rfl
    exact ⟨OrderIso.refl _⟩

/-- Every interval isomorphism fixes each underlying upset. -/
theorem iso_apply_val (ha : Generated a) (hb : Generated b)
    (e : Interval a ≃o Interval b) (U : Interval a) : (e U).val = U.val := by
  obtain rfl := base_eq ha hb e
  obtain ⟨f, hf⟩ := restrict e
  have hf' : f = OrderIso.refl _ := OrderIso.ext (funext fun x => Subtype.ext (fixed ha ha f x))
  rw [hf'] at hf
  apply SetLike.ext
  intro x
  by_cases hx : x ∈ a
  · exact ⟨fun _ => U.property hx, fun _ => (e U).property hx⟩
  · let z : outside a := ⟨x, hx⟩
    have h : point z = e (point z) := hf z
    exact (le_point_iff (e U) z).symm.trans
      ((show e U ≤ point z ↔ U ≤ point z by
          conv_lhs => rw [h]
          exact e.le_iff_le).trans
        (le_point_iff U z))

theorem rigidity (ha : Generated a) (e : Interval a ≃o Interval a) : e = OrderIso.refl _ :=
  OrderIso.ext (funext fun U => Subtype.ext (iso_apply_val ha ha e U))

end Upsets

/-! ## Principal upper cones -/

abbrev Interval (a : Degree) := Set.Iic (UpperSet.Ici a)

variable {a b : Degree}

theorem principal_generated (a : Degree) : Upsets.Generated (UpperSet.Ici a) :=
  ⟨{a}, Set.countable_singleton a, (survivors_singleton a).symm⟩

abbrev point (x : cc a) : Interval a := Upsets.point (a := UpperSet.Ici a) x

abbrev IsPoint (U : Interval a) : Prop := Upsets.IsPoint U

theorem le_point_iff (U : Interval a) (x : cc a) : U ≤ point x ↔ x.val ∈ U.val :=
  Upsets.le_point_iff U x

theorem point_le_iff (x y : cc a) : point x ≤ point y ↔ x ≤ y :=
  Upsets.point_le_iff (a := UpperSet.Ici a) x y

theorem point_injective : Function.Injective (point (a := a)) :=
  Upsets.point_injective (a := UpperSet.Ici a)

theorem isPoint_point (x : cc a) : IsPoint (point x) :=
  Upsets.isPoint_point (a := UpperSet.Ici a) x

theorem isPoint_iff (U : Interval a) : IsPoint U ↔ ∃ x : cc a, point x = U :=
  Upsets.isPoint_iff U

theorem map_point (e : Interval a ≃o Interval b) (x : cc a) :
    ∃ y : cc b, point y = e (point x) := Upsets.map_point e x

theorem restrict (e : Interval a ≃o Interval b) :
    ∃ f : cc a ≃o cc b, ∀ x, point (f x) = e (point x) := Upsets.restrict e

theorem base_eq (e : Interval a ≃o Interval b) : a = b := by
  obtain ⟨f, _⟩ := restrict e
  exact (cocones_orderIso_iff _ _).mp ⟨f⟩

theorem intervals_orderIso_iff (a b : Degree) :
    Nonempty (Interval a ≃o Interval b) ↔ a = b := by
  constructor
  · rintro ⟨e⟩
    exact base_eq e
  · rintro rfl
    exact ⟨OrderIso.refl _⟩

theorem iso_apply_val (e : Interval a ≃o Interval b) (U : Interval a) :
    (e U).val = U.val :=
  Upsets.iso_apply_val (principal_generated a) (principal_generated b) e U

theorem rigidity (a : Degree) (e : Interval a ≃o Interval a) : e = OrderIso.refl _ :=
  Upsets.rigidity (principal_generated a) e

end Cocones.Muchnik
