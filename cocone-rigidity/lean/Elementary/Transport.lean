module

public import Elementary.Cube

/-!
# Transport of the mixed difference

The two input arrays to a gate are the values of the lift on the four
unchanged and the four shifted coordinates. Each binary difference reuses
these eight values. The calculation uses the forward equation on one
corner and the backward equation on its neighbour. Their intermediate
value may be outside the open box.
-/

@[expose] public section

open OAI.TuringRigidity Topology Filter

namespace Elementary.Switch

/-- A box whose membership only depends on positions below k. -/
def Initial (k : ℕ) (S : Set Aux) : Prop :=
  ∀ p q : Aux, p ∈ S → (∀ n < k, q.1 n = p.1 n) →
    (∀ i n, n < k → q.2 i n = p.2 i n) → q ∈ S

def Small (k : ℕ) (e : Quad) : Prop := ∀ i n, n < k → e i n = false

/-- The perturbations must preserve the low output bits. The addresses
read in computing these bits can themselves exceed k. -/
def Prefix (k : ℕ) (e : Quad) (M : Quad → Oracle) : Prop :=
  ∀ i D n, n < k → M (flip i e D) n = M D n

def Vanishes (k : ℕ) (M : Quad → Oracle) : Prop := ∀ D n, n < k → M D n = false

variable {k : ℕ} {e : Quad} {M : Quad → Oracle} {S : Set Aux}

theorem flip_agrees (he : Small k e) (i : Fin 4) (D : Quad) :
    ∀ j n, n < k → flip i e D j n = D j n := by
  intro j n hn
  by_cases h : j = i <;> simp [flip, toggle, addAll, h, ox, he i n hn]

theorem Prefix.delta_vanishes (hp : Prefix k e M) (i : Fin 4) :
    Vanishes k (delta M i e) := by
  intro D n hn
  have h := hp i D n hn
  simp [delta, ox, h]

theorem Vanishes.prefix (h : Vanishes k M) : Prefix k e M :=
  fun i D n hn => (h (flip i e D) n hn).trans (h D n hn).symm

theorem Prefix.mixed_prefix (hp : Prefix k e M) (l : List (Fin 4)) :
    Prefix k e (mixed M e l) := by
  induction l with
  | nil => exact hp
  | cons i l ih => exact (ih.delta_vanishes i).prefix

theorem continuous_delta (hc : Continuous M) (i : Fin 4) (e : Quad) :
    Continuous (delta M i e) :=
  continuous_ox hc (hc.comp (continuous_flip i e))

theorem continuous_mixed (hc : Continuous M) (e : Quad) (l : List (Fin 4)) :
    Continuous (mixed M e l) := by
  induction l with
  | nil => exact hc
  | cons i l ih => exact continuous_delta ih i e

/-- A fixed corner change, with a fixed displacement array. -/
def changeD (i : Fin 4) (e : Quad) : Aux ≃ₜ Aux where
  toFun p := (p.1, flip i e p.2)
  invFun p := (p.1, flip i e p.2)
  left_inv p := by simp [flip_twice]
  right_inv p := by simp [flip_twice]
  continuous_toFun := continuous_fst.prodMk ((continuous_flip i e).comp continuous_snd)
  continuous_invFun := continuous_fst.prodMk ((continuous_flip i e).comp continuous_snd)

/-- A translation of the first coordinate by a continuous function of the array. -/
def changeL (f : Quad → Oracle) (hf : Continuous f) : Aux ≃ₜ Aux where
  toFun p := (ox p.1 (f p.2), p.2)
  invFun p := (ox p.1 (f p.2), p.2)
  left_inv p := by simp [ox_cancel]
  right_inv p := by simp [ox_cancel]
  continuous_toFun := (continuous_ox continuous_fst (hf.comp continuous_snd)).prodMk continuous_snd
  continuous_invFun := (continuous_ox continuous_fst (hf.comp continuous_snd)).prodMk continuous_snd

def Valid (S : Set Aux) (P : Aux → Prop) : Prop :=
  ∀ᶠ p in residual Aux, p ∈ S → P p

theorem Valid.pull {P : Aux → Prop} (h : Valid S P) (f : Aux ≃ₜ Aux)
    (pres : ∀ p ∈ S, f p ∈ S) : Valid S (fun p => P (f p)) := by
  filter_upwards [(tendsto_residual_of_isOpenMap f.continuous f.isOpenMap).eventually h]
    with p hp hs
  exact hp (pres p hs)

theorem Valid.flipD {P : Aux → Prop} (h : Valid S P) (hs : Initial k S)
    (he : Small k e) (i : Fin 4) : Valid S (fun p => P (p.1, flip i e p.2)) :=
  h.pull (changeD i e) fun p h' =>
    hs _ _ h' (fun _ _ => rfl) (flip_agrees he i p.2)

theorem Valid.shiftL {P : Aux → Prop} (h : Valid S P) (hs : Initial k S)
    (hc : Continuous M) (hv : Vanishes k M) : Valid S (fun p => P (ox p.1 (M p.2), p.2)) :=
  h.pull (changeL M hc) fun p h' =>
    hs p (ox p.1 (M p.2), p.2) h' (fun n hn => by simp [ox, hv p.2 n hn]) (fun _ _ _ => rfl)

/-- Each operation is given the value at the current point, followed by
the original and shifted arrays of images. -/
structure Gates where
  forward : Oracle → Quad → Quad → Oracle
  backward : Oracle → Quad → Quad → Oracle

def Gates.step (A : Gates) (i : Fin 4) (x : Oracle) (d y : Quad) : Oracle :=
  A.backward (A.forward x d y) (toggle i d y) (toggle i y d)

def Gates.derive (A : Gates) (i : Fin 4) : Gates := ⟨A.step i, A.step i⟩

def Gates.iter (A : Gates) : List (Fin 4) → Gates
  | [] => A
  | i :: l => (A.iter l).derive i

def Forward (F : Oracle → Oracle) (M : Quad → Oracle) (e : Quad) (A : Gates)
    (p : Aux) : Prop :=
  A.forward (F p.1) (F ∘ p.2) (F ∘ addAll p.2 e) = F (ox p.1 (M p.2))

def Backward (F : Oracle → Oracle) (M : Quad → Oracle) (e : Quad) (A : Gates)
    (p : Aux) : Prop :=
  A.backward (F (ox p.1 (M p.2))) (F ∘ p.2) (F ∘ addAll p.2 e) = F p.1

def Transports (S : Set Aux) (F : Oracle → Oracle) (M : Quad → Oracle)
    (e : Quad) (A : Gates) : Prop :=
  Valid S (Forward F M e A) ∧ Valid S (Backward F M e A)

variable {F : Oracle → Oracle} {A : Gates}

/-- The two successive calls at adjacent corners have a common intermediate
value. The call to backward uses a translated first argument. -/
theorem Transports.forward_step (h : Transports S F M e A)
    (hs : Initial k S) (he : Small k e) (hc : Continuous M) (hp : Prefix k e M)
    (i : Fin 4) : Valid S (Forward F (delta M i e) e (A.derive i)) := by
  have hb := (h.2.flipD hs he i).shiftL hs (continuous_delta hc i e) (hp.delta_vanishes i)
  filter_upwards [h.1, hb] with p hf hg hmem
  have hf' := hf hmem
  have hg' := hg hmem
  change A.backward (A.forward (F p.1) (F ∘ p.2) (F ∘ addAll p.2 e))
    (toggle i (F ∘ p.2) (F ∘ addAll p.2 e)) (toggle i (F ∘ addAll p.2 e) (F ∘ p.2)) = _
  rw [hf']
  have equal : ox (ox p.1 (delta M i e p.2)) (M (flip i e p.2)) = ox p.1 (M p.2) := by
    rw [delta, ← ox_assoc, ox_cancel]
  change A.backward (F (ox (ox p.1 (delta M i e p.2)) (M (flip i e p.2))))
    (F ∘ flip i e p.2) (F ∘ addAll (flip i e p.2) e) = _ at hg'
  rw [equal, addAll_flip, flip, map_toggle, map_toggle] at hg'
  exact hg'

theorem Transports.derive (h : Transports S F M e A)
    (hs : Initial k S) (he : Small k e) (hc : Continuous M) (hp : Prefix k e M)
    (i : Fin 4) : Transports S F (delta M i e) e (A.derive i) := by
  have h' := h.forward_step hs he hc hp i
  refine ⟨h', ?_⟩
  filter_upwards [h'.shiftL hs (continuous_delta hc i e) (hp.delta_vanishes i)]
    with p hw hmem
  have hf := hw hmem
  simp only [Forward, ox_cancel] at hf
  exact hf

theorem Transports.iter (h : Transports S F M e A)
    (hs : Initial k S) (he : Small k e) (hc : Continuous M) (hp : Prefix k e M)
    (l : List (Fin 4)) : Transports S F (mixed M e l) e (A.iter l) := by
  induction l with
  | nil => exact h
  | cons i l ih =>
    exact ih.derive hs he (continuous_mixed hc e l) (hp.mixed_prefix l) i

/-- After all four differences, only the value at the displacements survives. -/
theorem Transports.cube (h : Transports S F M e A)
    (hs : Initial k S) (he : Small k e) (hc : Continuous M) (hp : Prefix k e M)
    (hm : FourLinear M) :
    Valid S fun p =>
      (A.iter slots).forward (F p.1) (F ∘ p.2) (F ∘ addAll p.2 e) = F (ox p.1 (M e)) := by
  filter_upwards [(h.iter hs he hc hp slots).1] with p hw hmem
  simpa only [Forward, hm.cancel] using hw hmem

end Elementary.Switch
