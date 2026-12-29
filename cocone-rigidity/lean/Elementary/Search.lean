module
public import Elementary.Decode
public import Elementary.Costs
@[expose] public section
open OAI.TuringRigidity Set Topology Filter
open TT (Ncyl pre)
namespace Elementary.Decoder
variable {i m : ℕ} {B : List Bool} {X H : Oracle} {I : Oracle → Oracle}
  {P : Gates} {C : Set Oracle}

/-- A transcript at any tuple is also a transcript on a generic tuple. -/
theorem sound {t : Inputs i} {j : ℕ} (h : Reliable I H X B P) (hm : Use B i m P)
    (hj : j < Bound B i) (hb : Fits B t) (ht : Accept P j t) : X i = true := by
  have ho : IsOpen {u | Agree m t u} := by
    have he : {u | Agree m t u} = ⋂ k, (fun u => u k) ⁻¹' Ncyl (pre (t k) m) := by
      ext u
      simp only [Agree, mem_ofPred_eq, mem_iInter, mem_preimage, Ncyl,
        TT.length_pre, TT.pre_eq_iff]
      exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => eq_comm
    rw [he]
    exact isOpen_iInter_of_finite fun k => (TT.isOpen_Ncyl _).preimage (continuous_apply k)
  obtain ⟨u,he,hu⟩ := TT.Rigidity.hit (simultaneous h) ho ⟨t,fun _ _ _ => rfl⟩
  obtain ⟨hb',ht'⟩ := copy hm hj he hb ht
  exact sound_good (hu hb') ht'

private def boxes (W : VisibleBox I C B H i) : Slots i → Set Oracle :=
  Sum.elim W.G ![W.D,W.E,W.D,W.E]

theorem complete (h : Reliable I H X B P) (hC : C ∈ residual Oracle)
    (W : VisibleBox I C B H i) (hx : X i = true) :
    ∃ j < Bound B i, ∃ t : Inputs i, Fits B t ∧ Accept P j t := by
  have hb (s : Slots i) : IsOpen (boxes W s) ∧ (boxes W s ∩ C).Nonempty ∧ boxes W s ⊆ Ncyl B := by
    cases s with
    | inl r => exact W.witnesses r
    | inr r => fin_cases r
               · exact W.left
               · exact W.right
               · exact W.left
               · exact W.right
  have hr : ∀ᶠ t in residual (Inputs i), ∀ s, t s ∈ C :=
    eventually_all.mpr fun s =>
      (tendsto_residual_of_isOpenMap (continuous_apply s) (isOpenMap_eval s)).eventually hC
  have ho : IsOpen {t : Inputs i | ∀ s, t s ∈ boxes W s} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun s => (hb s).1.preimage (continuous_apply s)
  choose u hu using fun s => (hb s).2.1
  obtain ⟨t, ht, hgood, htC⟩ := TT.Rigidity.hit ((simultaneous h).and hr)
    ho ⟨u, fun s => (hu s).1⟩
  have hbox : Fits B t := fun s => (hb s).2.2 (ht s)
  have hg := hgood hbox
  have ⟨hne,hs⟩ := W.split (t first) ⟨ht first,htC first⟩ (t second) ⟨ht second,htC second⟩
  have hl (r : Fin (i+1)) := W.colors r (t (.inl r)) ⟨ht (.inl r),htC (.inl r)⟩
  refine ⟨W.j,W.visible,t,hbox,hne,(hg.1 W.j hne).mpr ⟨W.ℓ,hs,hl 0⟩,
    fun r => (hg.2.1 r W.j hne).mpr ⟨W.ℓ,hs,?_⟩,(hg.2.2 W.j hne).mpr ⟨W.ℓ,hs,?_⟩⟩
  · change label H (pre (I (t (.inl r.succ))) W.ℓ) =
      label H (pre (I (t (.inl r.castSucc))) W.ℓ) + 1
    rw [hl,hl]; rfl
  · change X (label H (pre (I (t (.inl (Fin.last i)))) W.ℓ)) = true
    rw [hl]
    exact hx

/-- Fill every table with zero beyond its finite query range. -/
def expand (u : Fin (i+5) → Fin m → Bool) : Inputs i :=
  fun s n => if h : n < m then u ((finSumFinEquiv : Slots i ≃ Fin (i+1+4)) s) ⟨n,h⟩ else false

def record (m : ℕ) (t : Inputs i) : Fin (i+5) → Fin m → Bool :=
  fun s n => t (finSumFinEquiv.symm s) n

theorem record_agree (m : ℕ) (t : Inputs i) : Agree m t (expand (record m t)) := by
  intro s n hn
  simp [record,expand,hn]

/-- Only the three target switch calls and their query bound occur here.
There is no appeal to the inverse lift or to the random labels. -/
def check (P : Gates) (B : List Bool) (a : SearchSpace B.length i m) : Bool :=
  let t : Inputs i := expand a.2
  let j := a.1.val
  decide ((∀ s, pre (t s) B.length = B) ∧
    t first j ≠ t second j ∧ P 0 (t ∘ start i) j = t second j ∧
    (∀ r : Fin i, P 1 (t ∘ next r) j = t second j) ∧
    P 2 (t ∘ last i) j = t second j)

theorem check_iff (P : Gates) (B : List Bool) (a : SearchSpace B.length i m) :
    check P B a = true ↔ Fits B (expand a.2) ∧ Accept P a.1.val (expand a.2) := by
  unfold check
  exact decide_eq_true_iff

def search (P : Gates) (B : List Bool) (i m : ℕ) : Bool :=
  decide (∃ a : SearchSpace B.length i m, check P B a = true)

theorem search_eq (h : Reliable I H X B P) (hm : Use B i m P) (hC : C ∈ residual Oracle)
    (W : VisibleBox I C B H i) : search P B i m = X i := by
  apply Bool.eq_iff_iff.mpr
  unfold search
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨hb,ht⟩ := (check_iff _ _ _).mp ha
    exact sound h hm a.1.isLt hb ht
  · intro hx
    obtain ⟨j,hj,t,hb,ht⟩ := complete h hC W hx
    exact ⟨(⟨j,hj⟩,record m t),(check_iff _ _ _).mpr
      (copy hm hj (record_agree m t) hb ht)⟩

theorem fair_search (hC : C ∈ residual Oracle) (hc : ContinuousOn I C)
    (hf : ∀ Y, {U | U ∈ C ∧ I U = Y}.Countable) :
    ∀ᵐ H ∂fairCoin, ∀ B : List Bool, ∀ᶠ i in atTop,
      ∀ (X : Oracle) (P : Gates) (m : ℕ),
      Reliable I H X B P → Use B i m P → search P B i m = X i := by
  filter_upwards [visible_witnesses hC hc hf] with H h
  intro B
  filter_upwards [h B] with i hi X P m hr hu
  exact search_eq hr hu hC hi.some

end Elementary.Decoder
