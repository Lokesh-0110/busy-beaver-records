module
public import Elementary.FairLabels
public import Elementary.Switch

/-! # Finite search from three generically correct switches

A tuple has two distinguished inputs, i+1 proposed labels and two spare
inputs. Every individual projection has four distinct coordinates. The
bound on the use of each switch is a hypothesis.
-/
@[expose] public section
open OAI.TuringRigidity Set Topology Filter
open TT (Ncyl pre)
namespace Elementary.Decoder
abbrev Slots (i : ℕ) := Fin (i+1) ⊕ Fin 4
abbrev Inputs (i : ℕ) := Slots i → Oracle
abbrev Tables (i m : ℕ) := Slots i → Fin m → Bool
abbrev Gates := Fin 3 → Quad → Oracle
variable {i m : ℕ} {B : List Bool} {X H : Oracle} {I : Oracle → Oracle}
  {P : Gates} {C : Set Oracle}

def first : Slots i := .inr 0
def second : Slots i := .inr 1
def wiring (r : Fin (i+1)) (w : Slots i) : Fin 4 → Slots i :=
  ![first, second, .inl r, w]
def start (i : ℕ) := wiring (i := i) 0 (.inr 2)
def next (r : Fin i) := wiring r.castSucc (.inl r.succ)
def last (i : ℕ) := wiring (Fin.last i) (.inr 3)

private theorem project_open {J : Type} (f : Fin 4 → J) (hf : Function.Injective f) :
    IsOpenMap (fun t : J → Oracle => t ∘ f) := by
  classical
  intro V hv
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨t,ht,rfl⟩
  let g : Quad → J → Oracle := fun u b =>
    if b ∈ range f then u (Function.invFun f b) else t b
  have gc : Continuous g := by
    apply continuous_pi
    intro b
    by_cases h : b ∈ range f
    · simpa only [g,ite_eq_left h] using
        (continuous_apply (A := fun _ : Fin 4 => Oracle) (Function.invFun f b))
    · simp only [g,ite_eq_right h]
      exact continuous_const
  have ge : g (t ∘ f) = t := by
    funext b
    by_cases h : b ∈ range f
    · exact (ite_eq_left h).trans (congrArg t (Function.invFun_eq h))
    · exact ite_eq_right h
  refine mem_of_superset ((hv.preimage gc).mem_nhds (x := t ∘ f)
    (show g (t ∘ f) ∈ V from by rw [ge]; exact ht)) ?_
  intro u hu
  refine ⟨g u,hu,?_⟩
  funext b
  simp [g, Function.leftInverse_invFun hf b]

def Split (I : Oracle → Oracle) (U V : Oracle) (l : ℕ) :=
  pre (I U) l = pre (I V) l ∧ I U l ≠ I V l

theorem Split.unique {U V : Oracle} {a b : ℕ} (h : Split I U V a) (k : Split I U V b) :
    a = b := by
  rcases lt_trichotomy a b with l|l|l
  · exact False.elim (h.2 ((TT.pre_eq_iff.mp k.1) a l))
  · exact l
  · exact False.elim (k.2 ((TT.pre_eq_iff.mp h.1) b l))

def test (X : Oracle) (a : Fin 3) (p q : ℕ) : Prop :=
  if a = 0 then p = 0 else if a = 1 then q = p + 1 else X p = true

def pass (I : Oracle → Oracle) (H X : Oracle) (a : Fin 3) (U : Quad) : Prop :=
  ∃ l, Split I (U 0) (U 1) l ∧
    test X a (label H (pre (I (U 2)) l)) (label H (pre (I (U 3)) l))

def Correct (I : Oracle → Oracle) (H X : Oracle) (P : Gates) (a : Fin 3) (U : Quad) : Prop :=
  ∀ j, U 0 j ≠ U 1 j → (P a U j = U 1 j ↔ pass I H X a U)

def Reliable (I : Oracle → Oracle) (H X : Oracle) (B : List Bool) (P : Gates) : Prop :=
  ∀ a, ∀ᶠ U in residual Quad, (∀ k, U k ∈ Ncyl B) → Correct I H X P a U

def Good (I : Oracle → Oracle) (H X : Oracle) (P : Gates) (t : Inputs i) : Prop :=
  Correct I H X P 0 (t ∘ start i) ∧
  (∀ r : Fin i, Correct I H X P 1 (t ∘ next r)) ∧
  Correct I H X P 2 (t ∘ last i)

def Fits (B : List Bool) (t : Inputs i) := ∀ k, t k ∈ Ncyl B

theorem simultaneous (h : Reliable I H X B P) :
    ∀ᶠ t : Inputs i in residual (Inputs i), Fits B t → Good I H X P t := by
  have step (f : Fin 4 → Slots i) (hf : Function.Injective f) (a : Fin 3) :
      ∀ᶠ t : Inputs i in residual (Inputs i), Fits B t → Correct I H X P a (t ∘ f) := by
    have hc : Continuous (fun t : Inputs i => t ∘ f) :=
      continuous_pi fun k => continuous_apply (f k)
    exact ((tendsto_residual_of_isOpenMap hc (project_open f hf)).eventually
      (h a)).mono fun _ hu hb => hu fun k => hb (f k)
  have h₀ : Function.Injective (start i) := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [start,wiring,first,second]
  have h₁ (r : Fin i) : Function.Injective (next r) := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [next,wiring,first,second, Fin.ext_iff]
  have h₂ : Function.Injective (last i) := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [last,wiring,first,second]
  filter_upwards [step _ h₀ 0, eventually_all.mpr (fun r => step _ (h₁ r) 1),
    step _ h₂ 2] with t h0 h1 h2 hb
  exact ⟨h0 hb,fun r => h1 r hb,h2 hb⟩

/-- The test for a positive answer needs only finitely many Boolean comparisons. -/
def Accept (P : Gates) (j : ℕ) (t : Inputs i) : Prop :=
  t first j ≠ t second j ∧
  P 0 (t ∘ start i) j = t second j ∧
  (∀ r : Fin i, P 1 (t ∘ next r) j = t second j) ∧
  P 2 (t ∘ last i) j = t second j

theorem sound_good {t : Inputs i} {j : ℕ} (hg : Good I H X P t)
    (ha : Accept P j t) : X i = true := by
  obtain ⟨hne,h0,hs,hx⟩ := ha
  obtain ⟨l,h,he⟩ := (hg.1 j hne).mp h0
  change Split I (t first) (t second) l at h
  let f (r : Fin (i+1)) := label H (pre (I (t (.inl r))) l)
  have hzero : f 0 = 0 := he
  have hstep (r : Fin i) : f r.succ = f r.castSucc + 1 := by
    obtain ⟨l',h',h''⟩ := (hg.2.1 r j hne).mp (hs r)
    change Split I (t first) (t second) l' at h'
    obtain rfl := h'.unique h
    exact h''
  have hc (r : Fin (i+1)) : f r = r.val := by
    induction r using Fin.induction with
    | zero => exact hzero
    | succ r ih => rw [hstep, ih]; rfl
  obtain ⟨l',h',h''⟩ := (hg.2.2 j hne).mp hx
  change Split I (t first) (t second) l' at h'
  obtain rfl := h'.unique h
  change X (f (Fin.last i)) = true at h''
  rwa [hc] at h''

def Bound (B : List Bool) (i : ℕ) := B.length + (2*i+3)
def Use (B : List Bool) (i m : ℕ) (P : Gates) : Prop :=
  Bound B i ≤ m ∧ ∀ a U V j, j < Bound B i →
    (∀ k n, n < m → U k n = V k n) → P a U j = P a V j

def Agree (m : ℕ) (t u : Inputs i) := ∀ k n, n < m → t k n = u k n

theorem copy {t u : Inputs i} {j : ℕ} (hm : Use B i m P) (hj : j < Bound B i)
    (he : Agree m t u) (hb : Fits B t) (ht : Accept P j t) :
    Fits B u ∧ Accept P j u := by
  have he' (f : Fin 4 → Slots i) (a) : P a (u ∘ f) j = P a (t ∘ f) j :=
    hm.2 a _ _ _ hj fun k n hn => (he (f k) n hn).symm
  constructor
  · intro k
    apply TT.mem_Ncyl.mpr
    intro n hn
    have hl : B.length ≤ m := le_trans (by unfold Bound; omega) hm.1
    rw [← he k n (lt_of_lt_of_le hn hl)]
    exact TT.mem_Ncyl.mp (hb k) n hn
  · have h := hj.trans_le hm.1
    unfold Accept
    simp only [he', ← he first j h, ← he second j h]
    exact ht
