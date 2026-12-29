/-
Adapted from the GenericMeet file of Bjørn Kjos-Hanssen's tt-auto and
OpenAI's DegreeRigidity development, Apache-2.0. See LICENSE and NOTICE.
Modified: arbitrary partial Turing programs replace total truth-table
functionals. Finite disagreement requirements give a residual meet
theorem, and the section theorem yields cone avoidance.
-/
module

public import Cocones.Base
public import Cocones.Sections
public import RequestProject.TT.GenericMeet
public import OAI.Computability.DegreeRigidity.Representation.CommonIdealSearch
public import OAI.Computability.DegreeRigidity.SetModels.IdealSelection

@[expose] public section

open OAI.TuringRigidity Filter Topology TT

namespace Cocones

/-- Borel candidates suffice. If a program diverges the candidate may fail
to be a reduction, which is why the meet test checks both inequalities. -/
theorem enumeration :
    ∃ f : ℕ → Oracle → Oracle, (∀ i, Measurable (f i)) ∧
      ∀ X Y : Oracle, degree Y ≤ degree X → ∃ i, f i X = Y :=
  ⟨fun i => programOutput (codeEnumeration i),
    fun _ => programOutput_measurable _, exists_programOutput⟩

private theorem meet_iff (A B C : Oracle) (f : ℕ → Oracle → Oracle)
    (hf : ∀ X Y, degree Y ≤ degree X → ∃ i, f i X = Y) :
    Meet (degree A) (degree B) (degree C) ↔
      (degree C ≤ degree A ∧ degree C ≤ degree B) ∧
      ∀ i, degree (f i A) ≤ degree A ∧ degree (f i A) ≤ degree B →
        degree (f i A) ≤ degree C := by
  constructor
  · intro h
    exact ⟨(h _).mp le_rfl, fun _ => (h _).mpr⟩
  · rintro ⟨⟨h, k⟩, hmax⟩ d
    obtain ⟨D, rfl⟩ := degree_surjective d
    refine ⟨fun l => ⟨l.trans h, l.trans k⟩, fun hd => ?_⟩
    obtain ⟨i, rfl⟩ := hf A D hd.1
    exact hmax i hd

section Borel

variable {Ω ι : Type} [MeasurableSpace Ω] [Countable ι]

variable {A B C : Ω → Oracle}

theorem mRed (a : Measurable A) (b : Measurable B) :
    MeasurableSet {x | degree (A x) ≤ degree (B x)} :=
  reduces_measurable A B a b

theorem mEq (a : Measurable A) (b : Measurable B) :
    MeasurableSet {x | degree (A x) = degree (B x)} := by
  simp only [degree_eq_iff]
  exact (mRed a b).inter (mRed b a)

theorem mMeet (a : Measurable A) (b : Measurable B) (c : Measurable C) :
    MeasurableSet {x | Meet (degree (A x)) (degree (B x)) (degree (C x))} := by
  obtain ⟨f, hf, h⟩ := enumeration
  simp only [meet_iff _ _ _ f h]
  refine ((mRed c a).inter (mRed c b)).inter (TT.Rigidity.mAll fun i => ?_)
  have m := (hf i).comp a
  exact TT.Rigidity.mImp ((mRed m a).inter (mRed m b)) (mRed m c)

theorem mJoin (a : Measurable A) (b : Measurable B) :
    Measurable fun x => ojoin (A x) (B x) :=
  TT.Rigidity.mJoin a b

theorem select [Nonempty ι] (f : ι → Ω → Oracle) (P : Ω → Oracle → Prop)
    (hf : ∀ i, Measurable (f i)) (hp : ∀ i, MeasurableSet {x | P x (f i x)}) :
    ∃ g : Ω → Oracle, Measurable g ∧ ∀ x, (∃ i, P x (f i x)) → P x (g x) :=
  TT.Rigidity.select f P hf hp

end Borel

/-- One Borel map returns a representative of each existing binary meet. -/
theorem selector :
    ∃ m : Oracle × Oracle → Oracle, Measurable m ∧
      ∀ A B c, Meet (degree A) (degree B) c → degree (m (A, B)) = c := by
  obtain ⟨f, hf, h⟩ := enumeration
  obtain ⟨m, hm, hs⟩ := select (fun i (p : Oracle × Oracle) => f i p.1)
    (fun p C => Meet (degree p.1) (degree p.2) (degree C))
    (fun i => (hf i).comp measurable_fst)
    (fun i => mMeet measurable_fst measurable_snd ((hf i).comp measurable_fst))
  refine ⟨m, hm, fun A B c hc => Meet.unique (hs (A, B) ?_) hc⟩
  obtain ⟨C, rfl⟩ := degree_surjective c
  obtain ⟨i, rfl⟩ := h A C ((hc _).mp le_rfl).1
  exact ⟨i, hc⟩

section Category

open OAI.TuringRigidity.CommonIdeal

private theorem extends_of_mem {s : List Bool} {X : Oracle} (h : X ∈ Ncyl s) :
    Extends X s := by
  intro i hi
  simpa [List.getD, hi] using mem_Ncyl.mp h i hi

/-- Each pair of programs can be forced to disagree or to have
no conflicting finite computations above a given pair of prefixes. -/
private theorem generic_requirement (Z : Oracle) (p q : OracleCode) :
    ∀ᶠ x : Oracle × Oracle in residual (Oracle × Oracle),
      ∃ s t, Extends x.1 s ∧ Extends x.2 t ∧ Requirement Z p q s t := by
  let U := {x : Oracle × Oracle | ∃ s t, x.1 ∈ Ncyl s ∧ x.2 ∈ Ncyl t ∧ Requirement Z p q s t}
  have ho : IsOpen U := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨s, t, hs, ht, h⟩
    exact ⟨Ncyl s ×ˢ Ncyl t, fun _ hy => ⟨s, t, hy.1, hy.2, h⟩,
      (isOpen_Ncyl s).prod (isOpen_Ncyl t), hs, ht⟩
  have hd : Dense U := by
    rw [dense_iff_inter_open]
    rintro V hv ⟨⟨G, H⟩, hx⟩
    obtain ⟨k, hk⟩ := exists_cyl_prod_subset hv hx
    obtain ⟨s, t, hs, ht, h⟩ := requirement_dense Z p q (pre G k) (pre H k)
    have hG := prep_mem s zzero
    have hH := prep_mem t zzero
    exact ⟨(prep s zzero, prep t zzero),
      hk ⟨mem_Ncyl_pre.mp (Ncyl_antitone hs hG), mem_Ncyl_pre.mp (Ncyl_antitone ht hH)⟩,
      s, t, hG, hH, h⟩
  filter_upwards [residual_of_dense_open ho hd] with x hx
  obtain ⟨s, t, hs, ht, h⟩ := hx
  exact ⟨s, t, extends_of_mem hs, extends_of_mem ht, h⟩

theorem generic_meet (Z : Oracle) :
    ∀ᶠ p : Oracle × Oracle in residual (Oracle × Oracle),
      Meet (degree (ojoin Z p.1)) (degree (ojoin Z p.2)) (degree Z) := by
  have h : ∀ᶠ x : Oracle × Oracle in residual (Oracle × Oracle),
      ∀ p q : OracleCode, ∃ s t, Extends x.1 s ∧ Extends x.2 t ∧ Requirement Z p q s t :=
    eventually_countable_forall.mpr fun p =>
      eventually_countable_forall.mpr fun q => generic_requirement Z p q
  filter_upwards [h] with x hx
  rw [ojoin_eq_join, ojoin_eq_join]
  exact ideal_of_meets Z x.1 x.2 hx

/-- If a degree did not already compute a, adjoining a generic real
preserves this property. Two independent exceptions would contradict
the generic meet theorem. -/
theorem avoid_one {a : Degree} {X : Oracle} (h : degree X ∈ cc a) :
    ∀ᶠ Y in residual Oracle, degree (ojoin X Y) ∈ cc a := by
  have hs := section_residual
    (P := fun Y Z => Meet (degree (ojoin X Y)) (degree (ojoin X Z)) (degree X))
    (generic_meet X)
  by_contra hn
  apply hn
  filter_upwards [hs] with Y hy
  intro ha
  apply hn
  filter_upwards [hy] with Z hz
  intro hb
  exact h ((hz a).mpr ⟨ha, hb⟩)

/-- Simultaneous cone avoidance for the full countable set of deletions. -/
theorem avoid {a : Deletion} {X : Oracle} (h : degree X ∈ kept a) :
    ∀ᶠ Y in residual Oracle, degree (ojoin X Y) ∈ kept a := by
  exact (eventually_countable_ball a.property
    (p := fun Y d _ => ¬ d ≤ degree (ojoin X Y))).mpr
      (fun d hd => avoid_one (a := d) (X := X) (h d hd))

end Category

end Cocones
