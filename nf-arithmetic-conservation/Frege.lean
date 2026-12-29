import HostTerm
import Count

/-!
# Finite cardinal representatives in the tangled tower

On a chain c < b < a, a numeral at level a represents all b-objects
whose extension at c has the specified cardinality in the host.
The number k is allowed to be nonstandard in the host.
-/

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

namespace Host.Tower

variable {H : Host} (T : Tower H)

/-- The extension of y at c has host size k. -/
def Rep (b c y k : H.W) : Prop :=
  ∃ E, (∀ z, z ∈ E ↔ H.Mem T.M T.d T.F b c z y) ∧ H.Size E k

/-- The Frege numeral of size k along a > b > c. -/
def IsFrege (a b c k x : H.W) : Prop :=
  x ∈ T.Tp a ∧ ∀ y, y ∈ T.Tp b → (H.Mem T.M T.d T.F a b y x ↔ T.Rep b c y k)

theorem def_rep (b c : H.W) : Def2 H (T.Rep b c) := by
  have hm := def_mem T.M T.d T.F b c
  have hs := H.def_size
  hdef

theorem def_isFrege (a b c : H.W) : Def2 H (T.IsFrege a b c) := by
  have hm := def_mem T.M T.d T.F a b
  have hr := T.def_rep b c
  hdef

variable {a b c d k l x y y' z π : H.W}

theorem rep_iff_ext {E : H.W} (he : T.Ext b y c E) :
    T.Rep b c y k ↔ H.Size E k := by
  constructor
  · rintro ⟨D, hd, h⟩
    have eq : D = E := H.ext' fun w => (hd w).trans (T.mem_of_ext he)
    rwa [← eq]
  · exact fun h => ⟨E, fun _ => (T.mem_of_ext he).symm, h⟩

theorem rep_unique (h : T.Rep b c y k) (h' : T.Rep b c y l) : k = l := by
  obtain ⟨D, hd, hs⟩ := h
  obtain ⟨E, he, ht⟩ := h'
  have eq : E = D := H.ext' fun w => (he w).trans (hd w).symm
  rw [eq] at ht
  exact H.size_unique hs ht

theorem rep_equi (hb : T.Proper b) (hcb : c ∈ b) (hc0 : c ≠ H.emp)
    (hπ : H.IsAut T.M T.d T.F b π) (hy : y ∈ T.Tp b) (hact : H.ActRaw T.F b π y y') :
    T.Rep b c y k ↔ T.Rep b c y' k := by
  obtain ⟨D, hd, hD⟩ := T.ext_ex hb hy hcb hc0
  obtain ⟨E, he, hE⟩ := T.ext_ex hb (T.act_mem hb hπ hy hact) hcb hc0
  rw [T.rep_iff_ext hd, T.rep_iff_ext he]
  have hc := T.lower_proper hb hcb hc0
  obtain ⟨ρ, hρ, -⟩ := exists_der T.hM (aut_sub T.hM T.hdM hπ.1) b c
  have hr := der_aut (T.proper_om hb) hb.1 hcb hc0 hπ hρ
  have eqv : ∀ u v, u ∈ T.Tp c → H.ActRaw T.F c ρ u v → (u ∈ D ↔ v ∈ E) := by
    intro u v hu huv
    rw [← T.mem_of_ext hd, ← T.mem_of_ext he]
    exact T.mem_equi hb hπ hy hact hcb hc0 hu
      ((T.low_proper hb (T.invT_all c hc) hcb hc0 hπ hρ).mpr ⟨hu, huv⟩)
  refine H.size_bij (R := H.ActRaw T.F c ρ) (by hdef) ?_ ?_ ?_ ?_
  · intro u hu
    obtain ⟨v, -, hv⟩ := T.act_fwd hc hr (hD u hu)
    exact ⟨v, (eqv u v (hD u hu) hv).mp hu, hv⟩
  · intro v hv
    obtain ⟨u, hu, hu'⟩ := T.act_bwd hc hr (hE v hv)
    exact ⟨u, (eqv u v hu hu').mpr hv, hu'⟩
  · exact fun _ _ _ _ _ _ h h' => actRaw_fun h h'
  · exact fun _ _ u hu w hw h h' => T.act_inj hc hr (hD u hu) (hD w hw) h h'

theorem frege_unique (ha : T.Proper a) (hba : b ∈ a) (hb0 : b ≠ H.emp)
    (hx : T.IsFrege a b c k x) (hy : T.IsFrege a b c k y) : x = y :=
  T.ext_full ha hx.1 hy.1 hba hb0 fun z hz => (hx.2 z hz).trans (hy.2 z hz).symm

section Chain

variable (ha : T.Proper a) (hba : b ∈ a) (hb0 : b ≠ H.emp) (hcb : c ∈ b) (hc0 : c ≠ H.emp)
include ha hba hb0 hcb hc0

/-- Every class of fixed host size is supported by the empty set. -/
theorem frege_supported (k : H.W) :
    ∃ x, T.IsFrege a b c k x ∧ H.SuppSet T.F (T.Gs a) a H.emp x := by
  have hb := T.lower_proper ha hba hb0
  have hr := T.def_rep b c
  obtain ⟨X, hX⟩ := H.sep' (T.Tp b) (fun y => T.Rep b c y k) (by hdef)
  have hXT : ∀ z, z ∈ X → z ∈ T.Ts b := by
    rw [T.Ts_of_ne hb0]
    exact fun z hz => ((hX z).mp hz).1
  obtain ⟨x, hx, hsupp, hcase⟩ := T.symm_comp ha (T.hI a) hba hXT H.fin_emp
    (fun v hv => (H.not_mem_emp v hv).elim) (by
      intro σ hσ _ y y' hy hmove
      obtain ⟨ρ, hρ, -⟩ := exists_der T.hM (aut_sub T.hM T.hdM hσ.1) a b
      have hρ' := der_aut (T.proper_om ha) ha.1 hba hb0 hσ hρ
      obtain ⟨hyT, hact⟩ := (T.low_proper ha (T.invT_all b hb) hba hb0 hσ hρ).mp hmove
      exact (hX y').mpr ⟨T.act_mem hb hρ' hyT hact,
        (T.rep_equi hb hcb hc0 hρ' hyT hact).mp ((hX y).mp hy).2⟩)
  have he := T.ext_of_cases hb0 hcase
  refine ⟨x, ⟨hx, fun y hy => ?_⟩, hsupp⟩
  rw [T.mem_of_ext he, hX]
  exact ⟨And.right, fun hr => ⟨hy, hr⟩⟩

theorem frege_ex (_hk : k ∈ H.om) : ∃ x, T.IsFrege a b c k x := by
  obtain ⟨x, hx, -⟩ := T.frege_supported ha hba hb0 hcb hc0 k
  exact ⟨x, hx⟩

theorem frege_fixed (hx : T.IsFrege a b c k x) (hπ : H.IsAut T.M T.d T.F a π) :
    H.ActRaw T.F a π x x := by
  obtain ⟨w, hw, hw'⟩ := T.frege_supported ha hba hb0 hcb hc0 k
  rw [T.frege_unique ha hba hb0 hx hw]
  exact hw' π ((T.mem_Gs ha).mpr hπ) fun v hv => (H.not_mem_emp v hv).elim

/-- Induction for membership in a fixed object at any higher level. -/
theorem frege_ind {I : H.W}
    (h0 : ∀ x, T.IsFrege a b c H.emp x → H.Mem T.M T.d T.F d a x I)
    (hs : ∀ k x y, k ∈ H.om → T.IsFrege a b c k x → T.IsFrege a b c (H.suc k) y →
      H.Mem T.M T.d T.F d a x I → H.Mem T.M T.d T.F d a y I) :
    ∀ k, k ∈ H.om → ∀ x, T.IsFrege a b c k x → H.Mem T.M T.d T.F d a x I := by
  have hf := T.def_isFrege a b c
  have hm := def_mem T.M T.d T.F d a
  refine H.om_ind (fun k => ∀ x, T.IsFrege a b c k x → H.Mem T.M T.d T.F d a x I)
    (by hdef) h0 ?_
  intro k hk ih y hy
  obtain ⟨x, hx⟩ := T.frege_ex ha hba hb0 hcb hc0 hk
  exact hs k x y hk hx hy (ih x hx)

end Chain

/-- The label object indexed by a number gives a definable injection of the
host numbers into each proper level. -/
theorem tp_infinite (ha : T.Proper a) : ¬ H.Fin (T.Tp a) := by
  have hlabel : ∀ i, i ∈ H.om → H.label i H.emp H.emp H.emp ∈ T.M :=
    fun i hi => T.hM.label_mem (T.hM.trans _ _ hi T.hM.om_mem)
      T.hM.emp_mem T.hM.emp_mem T.hM.emp_mem
  refine H.not_fin_of_om_inj (R := fun i v => H.IsLit T.M (H.label i H.emp H.emp H.emp) v)
    (by hdef) ?_ ?_
  · intro i hi
    obtain ⟨v, hv⟩ := H.lit_ex T.M (H.label i H.emp H.emp H.emp)
    exact ⟨v, T.lit_mem ha ⟨hlabel i hi, _, _, _, _, rfl⟩ hv, hv⟩
  · intro v _ u hu w hw huv hwv
    exact (H.label_inj (lit_inj T.hM (hlabel u hu) (hlabel w hw) huv hwv)).1

/-- Every host-finite subset of a lower level occurs as an extension.
The induction is internal even when the finite set is externally infinite. -/
theorem finite_extension (hb : T.Proper b) (hcb : c ∈ b) (hc0 : c ≠ H.emp)
    {E : H.W} (hfin : H.Fin E) (hsub : H.Sub E (T.Tp c)) :
    ∃ w, w ∈ T.Tp b ∧ ∀ z, z ∈ E ↔ H.Mem T.M T.d T.F b c z w := by
  have hm := def_mem T.M T.d T.F b c
  refine H.fin_ind (fun X => H.Sub X (T.Tp c) →
    ∃ w, w ∈ T.Tp b ∧ ∀ z, z ∈ X ↔ H.Mem T.M T.d T.F b c z w) (by hdef) ?_ ?_ E hfin hsub
  · intro _
    have hem : T.Ext b (H.op H.emp H.emp) c H.emp := T.ext_of_cases hc0 (Or.inl ⟨rfl, rfl⟩)
    exact ⟨_, T.emp_mem_Tp hb, fun _ => (T.mem_of_ext hem).symm⟩
  · intro X u _ ih hs
    have hu := hs u (H.mem_bun.mpr (Or.inr (H.mem_sg.mpr rfl)))
    obtain ⟨w, hw, hw'⟩ := ih fun z hz => hs z (H.mem_bun.mpr (Or.inl hz))
    obtain ⟨s, hsing⟩ := T.sing_ex hb hcb hc0 hu
    obtain ⟨w', hw't, hw'c⟩ := T.compl_ex hb hcb hc0 hw
    obtain ⟨s', hs't, hs'c⟩ := T.compl_ex hb hcb hc0 hsing.1
    obtain ⟨i, hit, hi⟩ := T.inter_ex hb hcb hc0 hw't hs't
    obtain ⟨r, hrt, hr⟩ := T.compl_ex hb hcb hc0 hit
    refine ⟨r, hrt, fun z => ?_⟩
    by_cases hz : z ∈ T.Tp c
    · rw [H.mem_bun, H.mem_sg, hw' z, hr z hz, hi z hz, hw'c z hz, hs'c z hz, hsing.2 z hz]
      exact ⟨fun h h' => h.elim h'.1 h'.2, fun h => Classical.byContradiction fun hn =>
        h ⟨fun h1 => hn (Or.inl h1), fun h2 => hn (Or.inr h2)⟩⟩
    · exact ⟨fun h => (hz (hs z h)).elim,
        fun h => (hz (T.mem_Tp hb hrt hcb hc0 h)).elim⟩

theorem rep_ex (hb : T.Proper b) (hcb : c ∈ b) (hc0 : c ≠ H.emp)
    (hk : k ∈ H.om) : ∃ y, y ∈ T.Tp b ∧ T.Rep b c y k := by
  have hc := T.lower_proper hb hcb hc0
  have hsize := H.def_size
  have h : ∀ n, n ∈ H.om → ∃ E, H.Sub E (T.Tp c) ∧ H.Size E n := by
    refine H.om_ind (fun n => ∃ E, H.Sub E (T.Tp c) ∧ H.Size E n) (by hdef)
      ⟨H.emp, fun z hz => (H.not_mem_emp z hz).elim, H.size_zero.mpr rfl⟩ ?_
    rintro n _ ⟨E, hE, he⟩
    obtain ⟨u, hu, hne⟩ := H.size_fresh he (T.tp_infinite hc)
    refine ⟨_, ?_, H.size_ins he hne⟩
    intro z hz
    rcases H.mem_bun.mp hz with hv | hv
    · exact hE z hv
    · rw [H.mem_sg.mp hv]
      exact hu
  obtain ⟨E, hE, he⟩ := h k hk
  obtain ⟨w, hw, hw'⟩ := T.finite_extension hb hcb hc0 (H.size_fin he) hE
  exact ⟨w, hw, E, hw', he⟩

section Chain

variable (ha : T.Proper a) (hba : b ∈ a) (hb0 : b ≠ H.emp) (hcb : c ∈ b) (hc0 : c ≠ H.emp)
include ha hba hb0 hcb hc0

theorem frege_inj (hk : k ∈ H.om) (_hl : l ∈ H.om)
    (hx : T.IsFrege a b c k x) (hy : T.IsFrege a b c l x) : k = l := by
  obtain ⟨w, hw, he⟩ := T.rep_ex (T.lower_proper ha hba hb0) hcb hc0 hk
  exact T.rep_unique he ((hy.2 w hw).mp ((hx.2 w hw).mpr he))

theorem frege_zero (hx : T.IsFrege a b c H.emp x) (hy : y ∈ T.Tp b) :
    H.Mem T.M T.d T.F a b y x ↔ ∀ z, z ∈ T.Tp c → ¬ H.Mem T.M T.d T.F b c z y := by
  obtain ⟨E, he, hE⟩ := T.ext_ex (T.lower_proper ha hba hb0) hy hcb hc0
  rw [hx.2 y hy, T.rep_iff_ext he, H.size_zero]
  constructor
  · intro h z _ hz
    exact H.not_mem_emp z (h ▸ (T.mem_of_ext he).mp hz)
  · exact fun h => H.eq_emp fun z hz => h z (hE z hz) ((T.mem_of_ext he).mpr hz)

theorem frege_succ {x' : H.W} (hk : k ∈ H.om) (hx : T.IsFrege a b c k x)
    (hx' : T.IsFrege a b c (H.suc k) x') (hy : y ∈ T.Tp b) :
    H.Mem T.M T.d T.F a b y x' ↔ ∃ w u, w ∈ T.Tp b ∧ u ∈ T.Tp c ∧
      H.Mem T.M T.d T.F a b w x ∧ ¬ H.Mem T.M T.d T.F b c u w ∧
      ∀ z, z ∈ T.Tp c → (H.Mem T.M T.d T.F b c z y ↔ H.Mem T.M T.d T.F b c z w ∨ z = u) := by
  have hb := T.lower_proper ha hba hb0
  obtain ⟨E, he, hE⟩ := T.ext_ex hb hy hcb hc0
  rw [hx'.2 y hy, T.rep_iff_ext he, H.size_suc hk]
  constructor
  · rintro ⟨D, u, hd, hu, rfl⟩
    have hsub : H.Sub D (T.Tp c) := fun z hz => hE z (H.mem_bun.mpr (Or.inl hz))
    obtain ⟨w, hw, hw'⟩ := T.finite_extension hb hcb hc0 (H.size_fin hd) hsub
    refine ⟨w, u, hw, hE u (H.mem_bun.mpr (Or.inr (H.mem_sg.mpr rfl))),
      (hx.2 w hw).mpr ⟨D, hw', hd⟩, fun h => hu ((hw' u).mpr h), ?_⟩
    intro z _
    rw [T.mem_of_ext he, H.mem_bun, H.mem_sg, hw' z]
  · rintro ⟨w, u, hw, hu, hwx, hne, h⟩
    obtain ⟨D, hd, hs⟩ := (hx.2 w hw).mp hwx
    refine ⟨D, u, hs, fun h => hne ((hd u).mp h), H.ext' fun z => ?_⟩
    rw [H.mem_bun, H.mem_sg, hd z, ← T.mem_of_ext he]
    by_cases hz : z ∈ T.Tp c
    · exact h z hz
    · exact ⟨fun h => (hz (T.mem_Tp hb hy hcb hc0 h)).elim,
        fun h => h.elim (fun h => (hz (T.mem_Tp hb hw hcb hc0 h)).elim)
          (fun e => (hz (e ▸ hu)).elim)⟩

end Chain

/-- The higher-type extension consisting of singletons has the very same
host cardinal. No ambient ambiguity assumption is used here. -/
theorem rep_singletons (ha : T.Proper a) (hba : b ∈ a) (hb0 : b ≠ H.emp)
    (hcb : c ∈ b) (hc0 : c ≠ H.emp) (hy : y ∈ T.Tp b) (hrep : T.Rep b c y k) :
    ∃ Y, Y ∈ T.Tp a ∧ T.Rep a b Y k ∧
      ∀ s, s ∈ T.Tp b → (H.Mem T.M T.d T.F a b s Y ↔
        ∃ z, z ∈ T.Tp c ∧ H.Mem T.M T.d T.F b c z y ∧ T.IsSing b c z s) := by
  have hb := T.lower_proper ha hba hb0
  obtain ⟨E, he, hE⟩ := T.ext_ex hb hy hcb hc0
  have hsize := (T.rep_iff_ext he).mp hrep
  have hm := def_mem T.M T.d T.F b c
  have hs : Def2 H (T.IsSing b c) := by hdef
  obtain ⟨D, hd⟩ := H.sep' (T.Tp b) (fun s => ∃ z, z ∈ E ∧ T.IsSing b c z s) (by hdef)
  have hD : H.Size D k := by
    refine H.size_of_bij hs ?_ ?_ ?_ ?_ hsize
    · intro z hz
      obtain ⟨s, hsing⟩ := T.sing_ex hb hcb hc0 (hE z hz)
      exact ⟨s, (hd s).mpr ⟨hsing.1, z, hz, hsing⟩, hsing⟩
    · exact fun s h => ((hd s).mp h).2
    · exact fun _ _ _ _ _ _ h h' => T.sing_unique hb hcb hc0 h h'
    · exact fun _ _ z hz _ _ h h' => T.sing_inj (hE z hz) h h'
  obtain ⟨Y, hY, hY'⟩ := T.finite_extension ha hba hb0 (H.size_fin hD)
    (fun s h => ((hd s).mp h).1)
  refine ⟨Y, hY, ⟨D, hY', hD⟩, ?_⟩
  intro s hst
  rw [← hY' s, hd]
  constructor
  · rintro ⟨_, z, hz, hsing⟩
    exact ⟨z, hE _ hz, (T.mem_of_ext he).mpr hz, hsing⟩
  · rintro ⟨z, _, hz, hsing⟩
    exact ⟨hst, z, (T.mem_of_ext he).mp hz, hsing⟩

theorem frege_singletons {x' : H.W} (hd : T.Proper d) (had : a ∈ d) (ha0 : a ≠ H.emp)
    (hba : b ∈ a) (hb0 : b ≠ H.emp) (hcb : c ∈ b) (hc0 : c ≠ H.emp)
    (hx : T.IsFrege a b c k x) (hx' : T.IsFrege d a b k x')
    (hy : y ∈ T.Tp b) (hym : H.Mem T.M T.d T.F a b y x) :
    ∃ Y, Y ∈ T.Tp a ∧ H.Mem T.M T.d T.F d a Y x' ∧
      ∀ s, s ∈ T.Tp b → (H.Mem T.M T.d T.F a b s Y ↔
        ∃ z, z ∈ T.Tp c ∧ H.Mem T.M T.d T.F b c z y ∧ T.IsSing b c z s) := by
  obtain ⟨Y, hY, hrep, h⟩ := T.rep_singletons (T.lower_proper hd had ha0) hba hb0 hcb hc0
    hy ((hx.2 y hy).mp hym)
  exact ⟨Y, hY, (hx'.2 Y hY).mpr hrep, h⟩

end Host.Tower

namespace Host.Tower

variable {H : Host} (T : Tower H)
variable {a b c d : H.W}

/-- One object at d collects exactly the numerals at a along the given chain.
The action of the d-stage fixes each of those numerals individually. -/
theorem frege_collection (hd : T.Proper d) (had : a ∈ d) (ha0 : a ≠ H.emp)
    (hba : b ∈ a) (hb0 : b ≠ H.emp) (hcb : c ∈ b) (hc0 : c ≠ H.emp) :
    ∃ N, N ∈ T.Tp d ∧ ∀ x, x ∈ T.Tp a → (H.Mem T.M T.d T.F d a x N ↔
      ∃ k, k ∈ H.om ∧ T.IsFrege a b c k x) := by
  have ha := T.lower_proper hd had ha0
  have hf := T.def_isFrege a b c
  obtain ⟨X, hX⟩ := H.sep' (T.Tp a) (fun x => ∃ k, k ∈ H.om ∧ T.IsFrege a b c k x) (by hdef)
  have hXT : ∀ z, z ∈ X → z ∈ T.Ts a := by
    rw [T.Ts_of_ne ha0]
    exact fun z hz => ((hX z).mp hz).1
  obtain ⟨N, hN, _, hcase⟩ := T.symm_comp hd (T.hI d) had hXT H.fin_emp
    (fun v hv => (H.not_mem_emp v hv).elim) (by
      intro σ hσ _ x x' hx hmove
      obtain ⟨ρ, hρ, -⟩ := exists_der T.hM (aut_sub T.hM T.hdM hσ.1) d a
      have hρ' := der_aut (T.proper_om hd) hd.1 had ha0 hσ hρ
      obtain ⟨-, hact⟩ := (T.low_proper hd (T.invT_all a ha) had ha0 hσ hρ).mp hmove
      obtain ⟨-, k, _, hfx⟩ := (hX x).mp hx
      rw [actRaw_fun hact (T.frege_fixed ha hba hb0 hcb hc0 hfx hρ')]
      exact hx)
  have he := T.ext_of_cases ha0 hcase
  refine ⟨N, hN, fun x hx => ?_⟩
  rw [T.mem_of_ext he, hX]
  exact ⟨And.right, fun h => ⟨hx, h⟩⟩

/-- The ordered pair of the numerals for k and l lies in G.
Levels g > e > d > a > b > c are listed in descending order. -/
def FregeGraphAt (g e d a b c G k l : H.W) : Prop :=
  ∀ x y p, T.IsFrege a b c k x → T.IsFrege a b c l y → T.IsOp e d a x y p →
    H.Mem T.M T.d T.F g e p G

theorem def_fregeGraphAt (g e d a b c G : H.W) : Def2 H (T.FregeGraphAt g e d a b c G) := by
  have h1 := def_mem T.M T.d T.F g e
  have h2 := def_mem T.M T.d T.F e d
  have h3 := def_mem T.M T.d T.F d a
  have hf := T.def_isFrege a b c
  hdef

/-- Internal induction for a graph predicate with an arbitrary definable relation. -/
theorem frege_graph_ind_rel (g e d a b c G : H.W) {R : H.W → H.W → Prop} (hR : Def2 H R)
    (h0 : ∀ l, R H.emp l → T.FregeGraphAt g e d a b c G H.emp l)
    (hs : ∀ k, k ∈ H.om → (∀ l, R k l → T.FregeGraphAt g e d a b c G k l) →
      ∀ l, R (H.suc k) l → T.FregeGraphAt g e d a b c G (H.suc k) l) :
    ∀ k, k ∈ H.om → ∀ l, R k l → T.FregeGraphAt g e d a b c G k l := by
  have h := T.def_fregeGraphAt g e d a b c G
  exact H.om_ind (fun k => ∀ l, R k l → T.FregeGraphAt g e d a b c G k l) (by hdef) h0 hs

section GraphInduction

variable {N : Type} [CommSemiring N] [PartialOrder N] {E : N → N} {num : N → H.W}

/-- A definable host graph transfers to the corresponding represented graph by
its base and successor equations. This applies to nonstandard inputs. -/
theorem frege_graph_ind (ar : H.Arith E num) (g e d a b c G : H.W) (f : N → N)
    {R : H.W → H.W → Prop} (hR : Def2 H R) (hRf : ∀ i v, R (num i) v ↔ v = num (f i))
    (h0 : T.FregeGraphAt g e d a b c G (num 0) (num (f 0)))
    (hs : ∀ i, T.FregeGraphAt g e d a b c G (num i) (num (f i)) →
      T.FregeGraphAt g e d a b c G (num (i + 1)) (num (f (i + 1)))) :
    ∀ i, T.FregeGraphAt g e d a b c G (num i) (num (f i)) := by
  have h := T.def_fregeGraphAt g e d a b c G
  let P := fun k => ∀ l, R k l → T.FregeGraphAt g e d a b c G k l
  have hP : Def1 H P := by unfold P; hdef
  have heq : ∀ i, P (num i) ↔ T.FregeGraphAt g e d a b c G (num i) (num (f i)) := by
    intro i
    exact ⟨fun hp => hp _ ((hRf i _).mpr rfl), fun hi l hl => by rw [(hRf i l).mp hl]; exact hi⟩
  have hall := ar.num_ind P hP ((heq 0).mpr h0)
    (fun i hi => (heq (i + 1)).mpr (hs i ((heq i).mp hi)))
  exact fun i => (heq i).mp (hall i)

/-- Induct in the right argument of addition, with the left argument fixed. -/
theorem frege_add_ind (ar : H.Arith E num) (g e d a b c G : H.W) (r : N)
    (h0 : T.FregeGraphAt g e d a b c G (num 0) (num r))
    (hs : ∀ i, T.FregeGraphAt g e d a b c G (num i) (num (r + i)) →
      T.FregeGraphAt g e d a b c G (num (i + 1)) (num (r + i + 1))) :
    ∀ i, T.FregeGraphAt g e d a b c G (num i) (num (r + i)) := by
  have h := ar.def_Ad
  refine T.frege_graph_ind ar g e d a b c G (fun i => r + i)
    (R := ar.Ad (num r)) (by hdef) (fun _ _ => ar.ad_iff) ?_ ?_
  · rw [add_zero]; exact h0
  · intro i hi
    rw [← add_assoc]
    exact hs i hi

/-- Induct in the right argument of multiplication, with the left argument fixed. -/
theorem frege_mul_ind (ar : H.Arith E num) (g e d a b c G : H.W) (r : N)
    (h0 : T.FregeGraphAt g e d a b c G (num 0) (num 0))
    (hs : ∀ i, T.FregeGraphAt g e d a b c G (num i) (num (r * i)) →
      T.FregeGraphAt g e d a b c G (num (i + 1)) (num (r * i + r))) :
    ∀ i, T.FregeGraphAt g e d a b c G (num i) (num (r * i)) := by
  have h := ar.def_Mu
  refine T.frege_graph_ind ar g e d a b c G (fun i => r * i)
    (R := ar.Mu (num r)) (by hdef) (fun _ _ => ar.mu_iff) ?_ ?_
  · rw [mul_zero]; exact h0
  · intro i hi
    rw [mul_add, mul_one]
    exact hs i hi

end GraphInduction

end Host.Tower

namespace Host.Tower

variable {H : Host} (T : Tower H)
variable {g e d a b c G k l x y p : H.W}

/-- A graph check needs only a single choice of representatives and pair. -/
theorem fregeGraphAt_iff (he : T.Proper e) (hde : d ∈ e) (hd0 : d ≠ H.emp)
    (had : a ∈ d) (ha0 : a ≠ H.emp) (hba : b ∈ a) (hb0 : b ≠ H.emp)
    (hx : T.IsFrege a b c k x) (hy : T.IsFrege a b c l y) (hp : T.IsOp e d a x y p) :
    T.FregeGraphAt g e d a b c G k l ↔ H.Mem T.M T.d T.F g e p G := by
  have hd := T.lower_proper he hde hd0
  have ha := T.lower_proper hd had ha0
  constructor
  · exact fun h => h x y p hx hy hp
  · intro h u v q hu hv hq
    rw [T.frege_unique ha hba hb0 hu hx, T.frege_unique ha hba hb0 hv hy] at hq
    rw [T.op_unique he hde hd0 had ha0 hq hp]
    exact h

/-- Existence of the ordered pair of two numerals, including when the host
thinks a number is finite but the metalanguage does not. -/
theorem frege_pair_ex (he : T.Proper e) (hde : d ∈ e) (hd0 : d ≠ H.emp)
    (had : a ∈ d) (ha0 : a ≠ H.emp) (hba : b ∈ a) (hb0 : b ≠ H.emp)
    (hcb : c ∈ b) (hc0 : c ≠ H.emp) (hk : k ∈ H.om) (hl : l ∈ H.om) :
    ∃ x y p, T.IsFrege a b c k x ∧ T.IsFrege a b c l y ∧ T.IsOp e d a x y p := by
  have hd := T.lower_proper he hde hd0
  have ha := T.lower_proper hd had ha0
  obtain ⟨x, hx⟩ := T.frege_ex ha hba hb0 hcb hc0 hk
  obtain ⟨y, hy⟩ := T.frege_ex ha hba hb0 hcb hc0 hl
  obtain ⟨s, hs⟩ := T.sing_ex hd had ha0 hx.1
  obtain ⟨u, hu⟩ := T.up_ex hd had ha0 hx.1 hy.1
  obtain ⟨p, hp⟩ := T.up_ex he hde hd0 hs.1 hu.1
  exact ⟨x, y, p, hx, hy, s, u, hs, hu, hp⟩

end Host.Tower

namespace Host.Tower

variable {H : Host} (T : Tower H)
variable {a b c k x y : H.W}

/-- Every representative of a numeral omits a point at the level below.
In particular the universal extension never belongs to a numeral. -/
theorem frege_fresh (ha : T.Proper a) (hba : b ∈ a) (hb0 : b ≠ H.emp)
    (hcb : c ∈ b) (hc0 : c ≠ H.emp) (_hk : k ∈ H.om)
    (hx : T.IsFrege a b c k x) (hy : y ∈ T.Tp b) (hym : H.Mem T.M T.d T.F a b y x) :
    ∃ t ∈ T.Tp c, ¬ H.Mem T.M T.d T.F b c t y := by
  have hc := T.lower_proper (T.lower_proper ha hba hb0) hcb hc0
  obtain ⟨D, hd, hsize⟩ := (hx.2 y hy).mp hym
  obtain ⟨t, ht, hne⟩ := H.size_fresh hsize (T.tp_infinite hc)
  exact ⟨t, ht, fun h => hne ((hd t).mpr h)⟩

end Host.Tower
