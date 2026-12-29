module
public import Elementary.Bridge

/-!
# Choosing fixed programs on nested open sets

Start with a countable repertoire of continuous programs. For generic
arguments there is a program for the first four equations. For each k
there is also a program for the shift equations. Choose the former on
an open box, fix the truncation level, and only then choose the latter
on a smaller box. This order keeps the first equations valid throughout
all changes of coordinates used by the mixed difference.
-/

@[expose] public section
open OAI.TuringRigidity Topology Filter
open TT (pre Ncyl cyl)
open TT.Rigidity (hit localize)
open Elementary.Interpolation (code)
namespace Elementary.Decoder

private theorem local_choice {Y : Type} [TopologicalSpace Y] [BaireSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (P : ℕ → Y → Prop)
    (hm : ∀ i, MeasurableSet {y | P i y})
    (h : ∀ᶠ y in residual Y, ∃ i, P i y)
    {V : Set Y} (ho : IsOpen V) (hne : V.Nonempty) :
    ∃ i, ∃ W : Set Y, IsOpen W ∧ W.Nonempty ∧ W ⊆ V ∧
      ∀ᶠ y in residual Y, y ∈ W → P i y := by
  have hx : ∃ i, ¬ ∀ᶠ y in residual Y, y ∈ V → ¬ P i y := by
    by_contra hn
    have hh : ∀ᶠ y in residual Y, ∀ i, y ∈ V → ¬ P i y :=
      eventually_countable_forall.mpr fun i => by_contra fun h' => hn ⟨i,h'⟩
    obtain ⟨y,hy,⟨i,hi⟩,hb⟩ := hit (h.and hh) ho hne
    exact hb i hy hi
  obtain ⟨i,hi⟩ := hx
  exact ⟨i,localize (hm i).baireMeasurableSet ho hi⟩

private theorem aux_box {V : Set Aux} (ho : IsOpen V) (hne : V.Nonempty) :
    ∃ k S, IsOpen S ∧ S.Nonempty ∧ S ⊆ V ∧ Switch.Initial k S := by
  obtain ⟨⟨L,D⟩,h⟩ := hne
  obtain ⟨A,B,hA,hB,ha,hb,hsub⟩ := isOpen_prod_iff.mp ho L D h
  obtain ⟨j,hj⟩ := TT.exists_cyl_subset hA ha
  obtain ⟨J,f,hf,hsub'⟩ := isOpen_pi_iff.mp hB D hb
  have hg : ∀ i : J, ∃ l, cyl (D i) l ⊆ f i :=
    fun i => TT.exists_cyl_subset (hf i i.property).1 (hf i i.property).2
  choose g hg using hg
  let k := max j (Finset.univ.sup g)
  let S : Set Aux := cyl L k ×ˢ {U | ∀ i, U i ∈ cyl (D i) k}
  refine ⟨k,S,?_,⟨(L,D),fun _ _ => rfl,fun _ _ _ => rfl⟩,?_,?_⟩
  · refine (TT.isOpen_cyl L k).prod ?_
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => (TT.isOpen_cyl _ _).preimage (continuous_apply i)
  · intro p hp
    refine hsub ⟨hj (TT.cyl_antitone L (le_max_left _ _) hp.1), hsub' ?_⟩
    intro i hi
    have hle : g ⟨i,hi⟩ ≤ k := le_trans (Finset.le_sup (f := g) (Finset.mem_univ _))
      (le_max_right _ _)
    exact hg ⟨i,hi⟩ (TT.cyl_antitone (D i) hle (hp.2 i))
  · intro p q hp hl hd
    exact ⟨fun n hn => (hl n hn).trans (hp.1 n hn),
      fun i n hn => (hd i n hn).trans (hp.2 i n hn)⟩

private theorem target_box {U : Set Oracle} (ho : IsOpen U) (hne : U.Nonempty)
    {C : Set Oracle} (hc : C ∈ residual Oracle) {I : Oracle → Oracle}
    (hi : ContinuousOn I C) (k : ℕ) :
    ∃ B, Ncyl B ⊆ U ∧ ∀ x ∈ Ncyl B ∩ C, ∀ y ∈ Ncyl B ∩ C,
      pre (I x) k = pre (I y) k := by
  obtain ⟨u,hu,hu'⟩ := hit (show ∀ᶠ x in residual Oracle, x ∈ C from hc) ho hne
  have hv : I ⁻¹' cyl (I u) k ∈ 𝓝[C] u :=
    hi u hu' ((TT.isOpen_cyl _ _).mem_nhds (fun _ _ => rfl))
  obtain ⟨W,hw,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hv
  obtain ⟨V,hv',ho',huv⟩ := mem_nhds_iff.mp hw
  obtain ⟨j,hj⟩ := TT.exists_cyl_subset (ho.inter ho') (X := u) ⟨hu,huv⟩
  refine ⟨pre u j,?_,?_⟩
  · exact fun x hx => (hj (TT.mem_Ncyl_pre.mp hx)).1
  · have eq : ∀ x ∈ Ncyl (pre u j) ∩ C, pre (I x) k = pre (I u) k := by
      intro x hx
      exact TT.pre_eq_iff.mpr (hsub ⟨hv' (hj (TT.mem_Ncyl_pre.mp hx.1)).2,hx.2⟩)
    exact fun x hx y hy => (eq x hx).trans (eq y hy).symm

/-- All equations independent of the as yet unspecified truncation level. -/
def BaseAt (R : Fin 3 → SwitchPrograms) (F I : Oracle → Oracle)
    (H X : Oracle) (z : Oracle × Aux) : Prop :=
  ∀ a, ((R a).α (F z.2.1) (F ∘ z.2.2) = F (ox z.2.1 (arrayMap H X a z.2.2)) ∧
        (R a).β (F (ox z.2.1 (arrayMap H X a z.2.2))) (F ∘ z.2.2) = F z.2.1) ∧
       ((R a).φ (F z.2.1) (F (ox z.2.1 (I z.1))) = z.1 ∧
        (R a).ψ (F z.2.1) z.1 = F (ox z.2.1 (I z.1)))

/-- Only the four coordinate shifts require the newly chosen level. -/
def ShiftAt (R : Fin 3 → SwitchPrograms) (F I : Oracle → Oracle)
    (k : ℕ) (z : Oracle × Aux) : Prop :=
  ∀ a i, (R a).γ i (F (z.2.2 i)) z.1 = F (ox (z.2.2 i) (code k (I z.1)))

def combine (R Q : Fin 3 → SwitchPrograms) (a : Fin 3) : SwitchPrograms :=
  { R a with γ := (Q a).γ }

theorem combine_regular {R Q : Fin 3 → SwitchPrograms}
    (hr : ∀ a, (R a).Regular) (hq : ∀ a, (Q a).Regular) (a : Fin 3) :
    (combine R Q a).Regular :=
  ⟨(hr a).α,(hr a).β,(hr a).φ,(hr a).ψ,(hq a).γ⟩

private theorem measurable_ox {Y : Type} [MeasurableSpace Y] {A B : Y → Oracle}
    (ha : Measurable A) (hb : Measurable B) : Measurable fun y => ox (A y) (B y) :=
  (continuous_ox (continuous_fst (X := Oracle) (Y := Oracle)) continuous_snd).measurable.comp
    (ha.prodMk hb)

theorem continuous_code (k : ℕ) : Continuous (code k) := by
  refine continuous_pi fun t => ?_
  let g : Interpolation.Word (t.unpair.1+1) → Bool :=
    fun w => decide (k ≤ t.unpair.1 ∧ t.unpair.2 = Interpolation.number w)
  have h : Continuous (Interpolation.word t.unpair.1) :=
    continuous_pi fun i => continuous_apply i.val
  exact (continuous_of_discreteTopology (f := g)).comp h

variable {F I : Oracle → Oracle} {H X : Oracle} {C : Set Oracle}
    {R : ℕ → Fin 3 → SwitchPrograms}

theorem measurable_base {Q : Fin 3 → SwitchPrograms} (hf : Measurable F) (hi : Measurable I)
    (hq : ∀ a, (Q a).Regular) (H X : Oracle) :
    MeasurableSet {z | BaseAt Q F I H X z} := by
  unfold BaseAt
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun a => ?_
  have hu : Measurable (fun z : Oracle × Aux => z.1) := measurable_fst
  have hl : Measurable (fun z : Oracle × Aux => z.2.1) := measurable_snd.fst
  have hd : Measurable (fun z : Oracle × Aux => z.2.2) := measurable_snd.snd
  have hd' : Measurable (fun z : Oracle × Aux => F ∘ z.2.2) :=
    Measurable.of_eval fun i => hf.comp ((measurable_pi_apply i).comp hd)
  have hm : Continuous (arrayMap H X a) := Interpolation.continuous_interpolate _
  have hp := hf.comp (measurable_ox hl (hm.measurable.comp hd))
  have hs := hf.comp (measurable_ox hl (hi.comp hu))
  exact ((measurableSet_eq_fun ((hq a).α.measurable.comp ((hf.comp hl).prodMk hd')) hp).inter
    (measurableSet_eq_fun ((hq a).β.measurable.comp (hp.prodMk hd')) (hf.comp hl))).inter
    ((measurableSet_eq_fun ((hq a).φ.measurable.comp ((hf.comp hl).prodMk hs)) hu).inter
      (measurableSet_eq_fun ((hq a).ψ.measurable.comp ((hf.comp hl).prodMk hu)) hs))

theorem measurable_shift {Q : Fin 3 → SwitchPrograms} (hf : Measurable F) (hi : Measurable I)
    (hq : ∀ a, (Q a).Regular) (k : ℕ) :
    MeasurableSet {z | ShiftAt Q F I k z} := by
  unfold ShiftAt
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun a => ?_
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  have hd : Measurable (fun z : Oracle × Aux => z.2.2 i) :=
    (measurable_pi_apply i).comp measurable_snd.snd
  exact measurableSet_eq_fun ((hq a).γ i |>.measurable.comp ((hf.comp hd).prodMk measurable_fst))
    (hf.comp (measurable_ox hd ((continuous_code k).measurable.comp (hi.comp measurable_fst))))

/-- Choose two program indices, one for the original equations and one
for the shifts. The resulting switches work on a single target cylinder
for generic auxiliary tuples in one nonempty open set. -/
theorem reliable_of_countable
    (hf : Measurable F) (hi : Measurable I) (hc : C ∈ residual Oracle)
    (hi' : ContinuousOn I C) (hr : ∀ n a, (R n a).Regular)
    (hb : ∀ᶠ z in residual (Oracle × Aux), ∃ n, BaseAt (R n) F I H X z)
    (hshift : ∀ k, ∀ᶠ z in residual (Oracle × Aux), ∃ m, ShiftAt (R m) F I k z) :
    ∃ n m B T, IsOpen T ∧ T.Nonempty ∧ ∀ᶠ p in residual Aux, p ∈ T →
      Reliable I H X B (assembled (combine (R n) (R m)) F p) := by
  obtain ⟨n,W,hw,⟨⟨u,p⟩,hwp⟩,_,hbase⟩ :=
    local_choice (fun i => BaseAt (R i) F I H X) (fun i => measurable_base hf hi (hr i) H X)
      hb isOpen_univ Set.univ_nonempty
  obtain ⟨U,V,hu,hv,hu',hv',hsub⟩ := isOpen_prod_iff.mp hw u p hwp
  obtain ⟨k,S,hs,hs',hsv,hinit⟩ := aux_box hv ⟨p,hv'⟩
  obtain ⟨m,W',hw',⟨⟨v,q⟩,hwq⟩,hws,hgamma⟩ :=
    local_choice (fun i => ShiftAt (R i) F I k) (fun i => measurable_shift hf hi (hr i) k)
      (hshift k) (hu.prod hs) ((Set.nonempty_of_mem hu').prod hs')
  obtain ⟨U',T,huo,hto,hvU,hqT,hsub'⟩ := isOpen_prod_iff.mp hw' v q hwq
  have ht : T ⊆ S := fun x hx => (hws (hsub' (a := (v,x)) ⟨hvU,hx⟩)).2
  obtain ⟨B,hbu,hpre⟩ := target_box huo ⟨v,hvU⟩ hc hi' k
  have hbu' : Ncyl B ⊆ U := fun x hx => (hws (hsub' (a := (x,q)) ⟨hbu hx,hqT⟩)).1
  refine ⟨n,m,B,T,hto,⟨q,hqT⟩,reliable_of_equations hinit ht hto hc hpre hf hi
    (combine_regular (hr n) (hr m)) ?_ ?_⟩
  · intro a
    have hsect := Cocones.section_residual (P := fun x z =>
      (x,z) ∈ W → BaseAt (R n) F I H X (x,z)) hbase
    obtain ⟨x,hx,hx'⟩ := hit hsect hu ⟨u,hu'⟩
    filter_upwards [hx'] with y hy hS
    exact (hy (hsub ⟨hx,hsv hS⟩) a).1
  · intro a
    filter_upwards [hbase,hgamma] with z hz hz' hB
    exact ⟨fun hS => (hz (hsub ⟨hbu' hB,hsv hS⟩) a).2,
      fun hT => hz' (hsub' ⟨hbu hB,hT⟩) a⟩

end Elementary.Decoder
