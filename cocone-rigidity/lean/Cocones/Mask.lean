/-
Adaptation of the column method in Bjørn Kjos-Hanssen's tt-auto,
RequestProject/TT/Mask.lean, Apache-2.0. See NOTICE.
At ordinary Turing strength a selector may encode an omitted column.
We force independence before transport, requiring it only for generic inputs.
-/
module
public import Cocones.Meet
public import RequestProject.TT.CompareRows

@[expose] public section
open OAI.TuringRigidity TT Filter Topology
open TT.Rigidity (mask col mask_red col_functional continuous_mask
  changeAt free_region localize hit)

namespace Cocones

def omitBit (i : ℕ) (n : ℕ) := if n = i then false else true

theorem omitBit_le (i : ℕ) (G : Oracle) : degree (omitBit i) ≤ degree G := by
  apply TTReducible.reduces
  refine ⟨fun _ => omitBit i, isTTFunctional_of_utot ?_, rfl⟩
  have h : Primrec (fun n => if n = i then 0 else 1 : ℕ → ℕ) :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const i)) (Primrec.const 0) (Primrec.const 1)
  have h' : (fun n => bv (omitBit i n)) = (fun n => if n = i then 0 else 1) := by
    funext n
    unfold omitBit
    split <;> rfl
  exact h'.symm ▸ UTot.const h.to_comp

def rest (i : ℕ) (G : Oracle) : Oracle := mask G (omitBit i)

theorem col_le (i : ℕ) (G : Oracle) : degree (col i G) ≤ degree G :=
  (show TTReducible (col i G) G from ⟨_, col_functional i, rfl⟩).reduces

theorem mask_le (G Y : Oracle) : degree (mask G Y) ≤ degree G ⊔ degree Y := by
  rw [← degree_ojoin]
  exact (mask_red G Y).reduces

theorem rest_le (i : ℕ) (G : Oracle) : degree (rest i G) ≤ degree G :=
  (mask_le G (omitBit i)).trans (sup_le le_rfl (omitBit_le i G))

theorem preserve_bit (G Y : Oracle) (i : ℕ) (hy : Y i = true) :
    degree (col i G) ≤ degree (mask G Y) := by
  have h : col i (mask G Y) = col i G := by
    funext n
    simp [mask, col, hy]
  exact h ▸ col_le i (mask G Y)

theorem missing_bit (G Y : Oracle) (i : ℕ) (hy : Y i = false) :
    degree (mask G Y) ≤ degree (rest i G) ⊔ degree Y := by
  have h : mask (rest i G) Y = mask G Y := by
    funext n
    by_cases t : n.unpair.1 = i <;> simp [mask, rest, omitBit, t, hy]
  exact h ▸ mask_le (rest i G) Y

def invert : Bool ≃ₜ Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv := Bool.not_not
  right_inv := Bool.not_not
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

/-- An arbitrary Borel guess from the other columns is wrong generically.
After localising, flip one unrestricted bit in column i. -/
theorem wrong_guess (i : ℕ) (f : Oracle → Oracle) (hf : Measurable f) :
    ∀ᶠ G in residual Oracle, f (rest i G) ≠ col i G := by
  let s := {G | f (rest i G) = col i G}
  have hm : MeasurableSet s := measurableSet_eq_fun
    (hf.comp (continuous_mask.comp (continuous_id.prodMk continuous_const)).measurable)
    (col_functional i).continuous.measurable
  by_contra hn
  obtain ⟨U,ho,hu,_,hg⟩ := localize hm.baireMeasurableSet isOpen_univ
    (fun h => hn (h.mono fun _ hh => hh trivial))
  obtain ⟨V,hv,he,hs,k,hk⟩ := free_region ho hu
  let t := changeAt (Nat.pair i k) invert
  have hg' := (tendsto_residual_of_isOpenMap t.continuous t.isOpenMap).eventually hg
  obtain ⟨G,hG,h1,h2⟩ := hit (hg.and hg') hv he
  have ht : t G ∈ V := hk _ (Nat.right_le_pair i k) G hG _
  have heq : rest i (t G) = rest i G := by
    funext n
    by_cases h : n = Nat.pair i k
    · subst n
      simp [rest, mask, omitBit]
    · simp [rest, mask, t, changeAt, Function.update_of_ne h]
  have h3 : col i (t G) = col i G :=
    (h2 (hs ht)).symm.trans ((congrArg f heq).trans (h1 (hs hG)))
  have h4 := congrFun h3 k
  simp [col, t, changeAt, invert] at h4

theorem generic_independent :
    ∀ᶠ G in residual Oracle, ∀ i : ℕ, ¬degree (col i G) ≤ degree (rest i G) := by
  obtain ⟨f,hf,h⟩ := enumeration
  refine eventually_countable_forall.mpr fun i => ?_
  filter_upwards [eventually_countable_forall.mpr (fun n => wrong_guess i (f n) (hf n))]
    with G hG hc
  obtain ⟨n,hn⟩ := h _ _ hc
  exact hG n hn

noncomputable def readBelow (A : ℕ → Degree) (W : Oracle) : Oracle := by
  classical
  exact fun i => decide (A i ≤ degree W)

theorem readBelow_iff (A : ℕ → Degree) (W : Oracle) (i : ℕ) :
    readBelow A W i = true ↔ A i ≤ degree W := by
  classical
  simp [readBelow]

theorem measurable_readBelow (A : ℕ → Degree) : Measurable (readBelow A) := by
  refine Measurable.of_eval fun i => measurable_to_bool ?_
  obtain ⟨X,hX⟩ := degree_surjective (A i)
  have hs : MeasurableSet {W | degree X ≤ degree W} := mRed measurable_const measurable_id
  rw [hX] at hs
  convert hs using 1
  ext W
  exact readBelow_iff A W i

variable {a b : Deletion}

theorem avoid_degree {d : Degree} (h : d ∈ kept a) :
    ∀ᶠ X in residual Oracle, d ⊔ degree X ∈ kept a := by
  obtain ⟨Y,rfl⟩ := degree_surjective d
  simpa only [degree_ojoin] using avoid h

theorem generic_mem (hb : (⊥ : Degree) ∈ kept b) : ∀ᶠ G in residual Oracle, degree G ∈ kept b := by
  simpa only [bot_sup_eq] using avoid_degree hb

theorem act_inv (e : kept a ≃o kept b) {x : Degree} (hx : x ∈ kept b) :
    act e (act e.symm x) = x := by
  simpa using act_symm e.symm hx

theorem transport_avoid (e : kept a ≃o kept b) {x y : Degree}
    (hx : x ∈ kept b) (hy : y ∈ kept b) (h : ¬x ≤ y) :
    ∀ᶠ X in residual Oracle, ¬x ≤ y ⊔ act e (degree X) := by
  have hne : act e.symm y ∈ cc (act e.symm x) :=
    fun hu => h ((act_le_iff e.symm hx hy).mp hu)
  have havoid : ∀ᶠ X in residual Oracle, act e.symm y ⊔ degree X ∈ cc (act e.symm x) := by
    obtain ⟨Y, hY⟩ := degree_surjective (act e.symm y)
    rw [← hY] at hne ⊢
    simpa only [degree_ojoin] using avoid_one hne
  filter_upwards [avoid_degree (act_mem e.symm hy), havoid] with X h1 h2
  have h3 : ¬act e (act e.symm x) ≤ act e (act e.symm y ⊔ degree X) :=
    fun hu => h2 ((act_le_iff e (act_mem e.symm hx) h1).mp hu)
  rw [act_join e h1, act_inv e hx, act_inv e hy] at h3
  exact h3

/-- Countably many Borel maps cover the desired image degrees on a
comeager set. No measurability of the isomorphism is assumed. -/
theorem exists_cover (hb : (⊥ : Degree) ∈ kept b) (e : kept a ≃o kept b) : ∃ g, Covers e g := by
  obtain ⟨G,_,hG,hind⟩ := hit ((generic_mem hb).and generic_independent)
    isOpen_univ Set.univ_nonempty
  obtain ⟨B,hB⟩ := degree_surjective (act e.symm (degree G))
  let A := fun i => act e.symm (degree (col i G))
  obtain ⟨f,hf,hf'⟩ := enumeration
  refine ⟨fun n X => readBelow A (f n (ojoin B X)), ?_, ?_⟩
  · exact fun n => (measurable_readBelow A).comp
      ((hf n).comp (mJoin measurable_const measurable_id))
  have hgood : ∀ᶠ X in residual Oracle, ∀ i, ¬degree (col i G) ≤
      degree (rest i G) ⊔ act e (degree X) :=
    eventually_countable_forall.mpr fun i =>
      transport_avoid e (lower hG (col_le i G)) (lower hG (rest_le i G)) (hind i)
  have hb' : degree B ∈ kept a := hB.symm ▸ act_mem e.symm hG
  filter_upwards [hgood,avoid hb'] with X hX hBX
  rw [degree_ojoin] at hBX
  obtain ⟨Y,hY⟩ := degree_surjective (act e (degree X))
  have htarget : act e (degree B ⊔ degree X) = degree G ⊔ degree Y := by
    rw [act_join e hBX,hB,act_inv e hG,hY]
  have hsub : degree (mask G Y) ≤ act e (degree B ⊔ degree X) :=
    htarget.symm ▸ mask_le G Y
  have hm := lower (act_mem e hBX) hsub
  obtain ⟨W,hW⟩ := degree_surjective (act e.symm (degree (mask G Y)))
  have hw : degree W ≤ degree (ojoin B X) := by
    have ht := (act_le_iff e.symm hm (act_mem e hBX)).mpr hsub
    rw [act_symm e hBX] at ht
    rw [hW,degree_ojoin]
    exact ht
  have eq : readBelow A W = Y := by
    funext i
    rw [Bool.eq_iff_iff, readBelow_iff, hW]
    change act e.symm _ ≤ _ ↔ _
    rw [act_le_iff e.symm (lower hG (col_le i G)) hm]
    refine ⟨fun h => ?_, preserve_bit G Y i⟩
    cases hy : Y i with
    | true => rfl
    | false =>
      have ht := h.trans (missing_bit G Y i hy)
      rw [hY] at ht
      exact (hX i ht).elim
  obtain ⟨n,hn⟩ := hf' _ _ hw
  refine ⟨n, ?_⟩
  rw [hn,eq,hY]

end Cocones
