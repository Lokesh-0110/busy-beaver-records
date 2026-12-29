import Host

/-!
# Exact finite cardinalities in a host

`H.Size x k` counts in the natural numbers of H, which need not be standard.
In particular, none of the induction arguments below uses external finiteness.
-/

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

namespace Host

variable (H : Host) {x y k l a : H.W}

/-- A host bijection from the host ordinal k onto x. -/
def Size (x k : H.W) : Prop :=
  k ∈ H.om ∧ ∃ f, H.FunOn f k ∧ (∀ z, z ∈ x ↔ ∃ i, H.App f i z) ∧
    ∀ i j z, H.App f i z → H.App f j z → i = j

theorem def_size : Def2 H H.Size := by hdef

theorem size_om (hx : H.Size x k) : k ∈ H.om := hx.1

theorem size_fin (hx : H.Size x k) : H.Fin x := by
  obtain ⟨hk, f, hf, hr, _⟩ := hx
  exact ⟨k, f, hk, hf, hr⟩

theorem size_zero : H.Size x H.emp ↔ x = H.emp := by
  constructor
  · rintro ⟨_, f, hf, hr, _⟩
    apply H.eq_emp
    intro z hz
    obtain ⟨i, hi⟩ := (hr z).mp hz
    exact H.not_mem_emp i ((hf.2 i).mpr ⟨z, hi⟩)
  · rintro rfl
    exact ⟨H.emp_mem_om, H.emp, H.funOn_emp,
      fun z => ⟨fun h => (H.not_mem_emp z h).elim,
        fun ⟨_, h⟩ => (H.not_mem_emp _ (H.app_iff.mp h)).elim⟩,
      fun _ _ _ h => (H.not_mem_emp _ (H.app_iff.mp h)).elim⟩

theorem size_ins (hx : H.Size x k) (ha : a ∉ x) :
    H.Size (H.bun x (H.sg a)) (H.suc k) := by
  obtain ⟨hk, f, hf, hr, hi⟩ := hx
  refine ⟨H.suc_mem_om hk, H.ins f k a, H.funOn_ins hf, fun z => ?_, fun i j z h h' => ?_⟩
  · rw [mem_bun, mem_sg, hr z]
    constructor
    · rintro (⟨i, h⟩ | h)
      · exact ⟨i, H.app_ins.mpr (Or.inl h)⟩
      · exact ⟨k, H.app_ins.mpr (Or.inr ⟨rfl, h⟩)⟩
    · rintro ⟨i, h⟩
      rcases H.app_ins.mp h with h | ⟨-, h⟩
      · exact Or.inl ⟨i, h⟩
      · exact Or.inr h
  · rcases H.app_ins.mp h with h | ⟨e, e'⟩
    · rcases H.app_ins.mp h' with h' | ⟨-, ez⟩
      · exact hi i j z h h'
      · exact (ha (ez ▸ (hr z).mpr ⟨i, h⟩)).elim
    · rcases H.app_ins.mp h' with h' | ⟨ej, -⟩
      · exact (ha (e' ▸ (hr z).mpr ⟨j, h'⟩)).elim
      · exact e.trans ej.symm

theorem size_suc (hk : k ∈ H.om) : H.Size x (H.suc k) ↔
    ∃ y a, H.Size y k ∧ a ∉ y ∧ x = H.bun y (H.sg a) := by
  constructor
  · rintro ⟨_, f, hf, hr, hi⟩
    obtain ⟨a, ha⟩ := (hf.2 k).mp (H.mem_suc.mpr (Or.inr rfl))
    have hsub : H.Sub k (H.suc k) := fun z hz => H.mem_suc.mpr (Or.inl hz)
    refine ⟨H.ran (H.res f k), a, ⟨hk, H.res f k, H.funOn_res hf hsub, fun _ => H.mem_ran,
      fun i j z h h' => hi i j z (H.app_res.mp h).2 (H.app_res.mp h').2⟩, ?_, ?_⟩
    · intro h
      obtain ⟨i, hi'⟩ := H.mem_ran.mp h
      obtain ⟨hik, hia⟩ := H.app_res.mp hi'
      exact H.mem_irrefl k ((hi i k a hia ha) ▸ hik)
    · apply H.ext'
      intro z
      rw [mem_bun, mem_sg, mem_ran, hr z]
      constructor
      · rintro ⟨i, h⟩
        rcases H.mem_suc.mp ((hf.2 i).mpr ⟨z, h⟩) with hik | e
        · exact Or.inl ⟨i, H.app_res.mpr ⟨hik, h⟩⟩
        · exact Or.inr (hf.1.2 k z a (e ▸ h) ha)
      · rintro (⟨i, h⟩ | e)
        · exact ⟨i, (H.app_res.mp h).2⟩
        · exact ⟨k, e.symm ▸ ha⟩
  · rintro ⟨y, a, hy, ha, rfl⟩
    exact H.size_ins hy ha

theorem size_fresh (hx : H.Size x k) (hy : ¬ H.Fin y) : ∃ a ∈ y, a ∉ x := by
  by_contra h
  exact hy (H.fin_sub (H.size_fin hx) y fun a ha => not_not.mp fun hax => h ⟨a, ha, hax⟩)

/-- Transport an enumeration along a relation which is a bijection on the indicated sets.
No conditions are imposed on the relation off the indicated rectangle. -/
theorem size_of_bij {R : H.W → H.W → Prop} (hR : Def2 H R)
    (ht : ∀ u ∈ x, ∃ v ∈ y, R u v)
    (hs : ∀ v ∈ y, ∃ u ∈ x, R u v)
    (hf : ∀ u ∈ x, ∀ v ∈ y, ∀ w ∈ y, R u v → R u w → v = w)
    (hi : ∀ v ∈ y, ∀ u ∈ x, ∀ w ∈ x, R u v → R w v → u = w)
    (hx : H.Size x k) : H.Size y k := by
  obtain ⟨hk, f, hfun, hr, hinj⟩ := hx
  let S : H.W → H.W → Prop := fun i v => v ∈ y ∧ ∃ u, H.App f i u ∧ R u v
  have hS : Def2 H S := by unfold S; hdef
  have huniq : ∀ i ∈ k, ∀ v w, S i v → S i w → v = w := by
    rintro i _ v w ⟨hv, u, hu, huv⟩ ⟨hw, u', hu', huw⟩
    rw [← hfun.1.2 i u u' hu hu'] at huw
    exact hf u ((hr u).mpr ⟨i, hu⟩) v hv w hw huv huw
  let g := H.mkFun k S hS huniq
  have hg : ∀ i v, H.App g i v ↔ i ∈ k ∧ S i v := fun _ _ => H.app_mkFun
  refine ⟨hk, g, ⟨H.isFun_mkFun, fun i => ?_⟩, fun v => ?_, fun i j v hiv hjv => ?_⟩
  · constructor
    · intro hik
      obtain ⟨u, hu⟩ := (hfun.2 i).mp hik
      obtain ⟨v, hv, huv⟩ := ht u ((hr u).mpr ⟨i, hu⟩)
      exact ⟨v, (hg i v).mpr ⟨hik, hv, u, hu, huv⟩⟩
    · rintro ⟨v, h⟩
      exact ((hg i v).mp h).1
  · constructor
    · intro hv
      obtain ⟨u, hu, huv⟩ := hs v hv
      obtain ⟨i, h⟩ := (hr u).mp hu
      exact ⟨i, (hg i v).mpr ⟨(hfun.2 i).mpr ⟨u, h⟩, hv, u, h, huv⟩⟩
    · rintro ⟨i, h⟩
      exact ((hg i v).mp h).2.1
  · obtain ⟨_, hv, u, hu, huv⟩ := (hg i v).mp hiv
    obtain ⟨_, _, w, hw, hwv⟩ := (hg j v).mp hjv
    have e := hi v hv u ((hr u).mpr ⟨i, hu⟩) w ((hr w).mpr ⟨j, hw⟩) huv hwv
    rw [← e] at hw
    exact hinj i j u hu hw

theorem size_bij {R : H.W → H.W → Prop} (hR : Def2 H R)
    (ht : ∀ u ∈ x, ∃ v ∈ y, R u v)
    (hs : ∀ v ∈ y, ∃ u ∈ x, R u v)
    (hf : ∀ u ∈ x, ∀ v ∈ y, ∀ w ∈ y, R u v → R u w → v = w)
    (hi : ∀ v ∈ y, ∀ u ∈ x, ∀ w ∈ x, R u v → R w v → u = w) :
    H.Size x k ↔ H.Size y k :=
  ⟨H.size_of_bij hR ht hs hf hi,
    H.size_of_bij (R := fun u v => R v u) (by hdef) hs ht hi hf⟩

/-- Deleting either of two elements gives equipotent sets.  The only exceptional
point of the bijection goes from b to a. -/
theorem size_cancel {b : H.W} (ha : a ∉ x) (hb : b ∉ y)
    (e : H.bun x (H.sg a) = H.bun y (H.sg b)) :
    H.Size x k ↔ H.Size y k := by
  have h : ∀ u, (u ∈ x ∨ u = a) ↔ (u ∈ y ∨ u = b) := by
    intro u
    rw [← H.mem_sg, ← H.mem_sg, ← H.mem_bun, ← H.mem_bun, e]
  refine H.size_bij (R := fun u v => (u = b ∧ v = a) ∨ (u ≠ b ∧ v = u)) (by hdef) ?_ ?_ ?_ ?_
  · intro u hu
    by_cases eb : u = b
    · have hne : a ≠ b := fun e' => ha ((eb.trans e'.symm) ▸ hu)
      exact ⟨a, ((h a).mp (Or.inr rfl)).resolve_right hne, Or.inl ⟨eb, rfl⟩⟩
    · exact ⟨u, ((h u).mp (Or.inl hu)).resolve_right eb, Or.inr ⟨eb, rfl⟩⟩
  · intro v hv
    by_cases ea : v = a
    · have hne : b ≠ a := fun e' => hb ((ea.trans e'.symm) ▸ hv)
      exact ⟨b, ((h b).mpr (Or.inr rfl)).resolve_right hne, Or.inl ⟨rfl, ea⟩⟩
    · have hne : v ≠ b := fun e' => hb (e' ▸ hv)
      exact ⟨v, ((h v).mpr (Or.inl hv)).resolve_right ea, Or.inr ⟨hne, rfl⟩⟩
  · rintro u _ v _ w _ (⟨e1, e2⟩ | ⟨e1, e2⟩) (⟨e3, e4⟩ | ⟨e3, e4⟩)
    · exact e2.trans e4.symm
    · exact (e3 e1).elim
    · exact (e1 e3).elim
    · exact e2.trans e4.symm
  · rintro v _ u hu w hw (⟨e1, e2⟩ | ⟨-, e2⟩) (⟨e3, e4⟩ | ⟨-, e4⟩)
    · exact e1.trans e3.symm
    · exact (ha ((e4.symm.trans e2) ▸ hw)).elim
    · exact (ha ((e2.symm.trans e4) ▸ hu)).elim
    · exact e2.symm.trans e4

theorem size_emp (hx : H.Size H.emp k) : k = H.emp := by
  rcases H.om_cases (H.size_om hx) with h | ⟨n, hn, rfl⟩
  · exact h
  · obtain ⟨y, a, -, -, e⟩ := (H.size_suc hn).mp hx
    have ha : a ∈ H.bun y (H.sg a) := H.mem_bun.mpr (Or.inr (H.mem_sg.mpr rfl))
    exact (H.not_mem_emp a (e.symm ▸ ha)).elim

theorem size_unique (hx : H.Size x k) (hx' : H.Size x l) : k = l := by
  have ds := H.def_size
  refine H.om_ind (fun k => ∀ x l, H.Size x k → H.Size x l → k = l)
    (by hdef) ?_ ?_ k (H.size_om hx) x l hx hx'
  · intro x l h h'
    rw [H.size_zero.mp h] at h'
    exact (H.size_emp h').symm
  · intro n hn ih x l h h'
    rcases H.om_cases (H.size_om h') with hl | ⟨m, hm, rfl⟩
    · rw [hl] at h' ⊢
      rw [H.size_zero.mp h'] at h
      exact H.size_emp h
    · obtain ⟨y, a, hy, ha, ey⟩ := (H.size_suc hn).mp h
      obtain ⟨z, b, hz, hb, ez⟩ := (H.size_suc hm).mp h'
      exact congrArg H.suc (ih z m ((H.size_cancel ha hb (ey.symm.trans ez)).mp hy) hz)

theorem not_fin_om : ¬ H.Fin H.om := by
  intro h
  have hne : H.om ≠ H.emp := fun e => H.not_mem_emp H.emp (e ▸ H.emp_mem_om)
  obtain ⟨m, hm, hmax⟩ := H.fin_max h hne
  have hlt : H.lt m (H.suc m) := H.mem_lt _ _ (H.mem_suc.mpr (Or.inr rfl))
  exact (hmax _ (H.suc_mem_om hm)).elim
    (fun e => H.lt_ne hlt e.symm) (H.lt_asymm hlt)

/-- Even a multivalued definable relation suffices if its fibres are disjoint. -/
theorem not_fin_of_om_inj {R : H.W → H.W → Prop} (hR : Def2 H R)
    (ht : ∀ u ∈ H.om, ∃ v ∈ x, R u v)
    (hi : ∀ v ∈ x, ∀ u ∈ H.om, ∀ w ∈ H.om, R u v → R w v → u = w) :
    ¬ H.Fin x := by
  intro hx
  obtain ⟨y, hy⟩ := H.sep' x (fun v => ∃ u ∈ H.om, R u v) (by hdef)
  have hfin := H.fin_sub hx y fun v hv => ((hy v).mp hv).1
  let S : H.W → H.W → Prop := fun v u => u ∈ H.om ∧ R u v
  have hS : Def2 H S := by unfold S; hdef
  have hu : ∀ v ∈ y, ∀ u w, S v u → S v w → u = w :=
    fun v hv u w huv hwv => hi v ((hy v).mp hv).1 u huv.1 w hwv.1 huv.2 hwv.2
  let f := H.mkFun y S hS hu
  have htot : ∀ v ∈ y, ∃ u, H.App f v u := by
    intro v hv
    obtain ⟨u, hu, huv⟩ := ((hy v).mp hv).2
    exact ⟨u, H.app_mkFun.mpr ⟨hv, hu, huv⟩⟩
  obtain ⟨z, hz, hr⟩ := fin_image hfin H.isFun_mkFun htot
  have e : z = H.om := by
    apply H.ext'
    intro u
    rw [hr u]
    constructor
    · rintro ⟨v, _, hv⟩
      exact (H.app_mkFun.mp hv).2.1
    · intro h
      obtain ⟨v, hv, huv⟩ := ht u h
      have hv' := (hy v).mpr ⟨hv, u, h, huv⟩
      exact ⟨v, hv', H.app_mkFun.mpr ⟨hv', h, huv⟩⟩
  exact H.not_fin_om (e ▸ hz)

/-- The deleted point can be specified in advance. -/
theorem size_del (hk : k ∈ H.om) (ha : a ∉ x) :
    H.Size (H.bun x (H.sg a)) (H.suc k) ↔ H.Size x k := by
  refine ⟨fun h => ?_, fun h => H.size_ins h ha⟩
  obtain ⟨y, b, hy, hb, e⟩ := (H.size_suc hk).mp h
  exact (H.size_cancel ha hb e).mpr hy

theorem fin_iff_size : H.Fin x ↔ ∃ k, H.Size x k := by
  refine ⟨?_, fun ⟨_, h⟩ => H.size_fin h⟩
  have ds := H.def_size
  refine H.fin_ind (fun x => ∃ k, H.Size x k) (by hdef)
    ⟨H.emp, H.size_zero.mpr rfl⟩ ?_ x
  rintro u a _ ⟨k, hk⟩
  by_cases h : a ∈ u
  · have e : H.bun u (H.sg a) = u := by
      apply H.ext'
      intro z
      rw [mem_bun, mem_sg]
      exact ⟨fun h' => h'.elim id (fun hz => hz.symm ▸ h), Or.inl⟩
    rw [e]
    exact ⟨k, hk⟩
  · exact ⟨H.suc k, H.size_ins hk h⟩

end Host
