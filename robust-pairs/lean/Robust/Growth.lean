import Robust.Concrete

/-!
# Polynomial bounds on data growth

Use the declared representation at each occurrence of a type. The bounds
are independent of any compiler hypothesis. They control the sizes of data
passed between subprograms, including the queries of a clocked strategy.
-/

namespace Robust
open Data (width)

/-- Univariate polynomials with natural coefficients and fixed powers. -/
inductive Budget where
  | arg
  | fixed (c : Nat)
  | add (p q : Budget)
  | mul (p q : Budget)
  | pow (p : Budget) (k : Nat)
  deriving Repr

namespace Budget

def eval : Budget → Nat → Nat
  | .arg, n => n
  | .fixed c, _ => c
  | .add p q, n => p.eval n + q.eval n
  | .mul p q, n => p.eval n * q.eval n
  | .pow p k, n => (p.eval n)^k

theorem mono (p : Budget) {n m : Nat} (h : n ≤ m) : p.eval n ≤ p.eval m := by
  induction p with
  | arg => exact h
  | fixed c => exact Nat.le_refl c
  | add _ _ h₁ h₂ => exact Nat.add_le_add h₁ h₂
  | mul _ _ h₁ h₂ => exact Nat.mul_le_mul h₁ h₂
  | pow _ k ih => exact Nat.pow_le_pow_left ih k

def comp : Budget → Budget → Budget
  | .arg, q => q
  | .fixed c, _ => .fixed c
  | .add a b, q => .add (a.comp q) (b.comp q)
  | .mul a b, q => .mul (a.comp q) (b.comp q)
  | .pow a k, q => .pow (a.comp q) k

@[simp] theorem eval_comp (p q : Budget) (n : Nat) :
    (p.comp q).eval n = p.eval (q.eval n) := by
  induction p <;> simp [comp, eval, *]

/-- Convert a composite budget to the single-exponent clock convention. -/
theorem clock (p : Budget) : ∃ k : Nat, ∀ n, p.eval n ≤ (n+2)^k := by
  induction p with
  | arg => exact ⟨1, by simp [eval]⟩
  | fixed c =>
    exact ⟨c, fun n => Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
      (Nat.pow_le_pow_left (by omega) c)⟩
  | add a b ia ib =>
    obtain ⟨i, hi⟩ := ia
    obtain ⟨j, hj⟩ := ib
    refine ⟨max i j + 1, ?_⟩
    intro n
    have ha := Nat.le_trans (hi n) (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ j))
    have hb := Nat.le_trans (hj n) (Nat.pow_le_pow_right (by omega) (Nat.le_max_right i _))
    rw [eval, Nat.pow_succ]
    refine Nat.le_trans (Nat.add_le_add ha hb) ?_
    rw [← Nat.mul_two]
    exact Nat.mul_le_mul_left _ (by omega)
  | mul a b ia ib =>
    obtain ⟨i, hi⟩ := ia
    obtain ⟨j, hj⟩ := ib
    refine ⟨i+j, fun n => ?_⟩
    rw [eval, Nat.pow_add]
    exact Nat.mul_le_mul (hi n) (hj n)
  | pow a k ia =>
    obtain ⟨i, hi⟩ := ia
    refine ⟨i*k, fun n => ?_⟩
    rw [eval, Nat.pow_mul]
    exact Nat.pow_le_pow_left (hi n) k

end Budget

variable {α β γ : Type} [Data α] [Data β] [Data γ]

def PolyBound (f : α → β) : Prop :=
  ∃ p : Budget, ∀ x, width (f x) ≤ p.eval (width x)

namespace PolyBound

theorem clock {f : α → β} (h : PolyBound f) :
    ∃ k : Nat, ∀ x, width (f x) ≤ (width x + 2)^k := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨k, hk⟩ := p.clock
  exact ⟨k, fun x => Nat.le_trans (hp x) (hk _)⟩

theorem comp {f : β → γ} {g : α → β} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun x => f (g x)) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  refine ⟨p.comp q, fun x => ?_⟩
  rw [Budget.eval_comp]
  exact Nat.le_trans (hp _) (p.mono (hq _))

theorem pair {f : α → β} {g : α → γ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun x => (f x, g x)) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  refine ⟨.add p q, fun x => ?_⟩
  rw [Data.width_pair]
  exact Nat.add_le_add (hp _) (hq _)

theorem cond {f g : α → β} {b : α → Bool} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun x => if b x then f x else g x) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  refine ⟨.add p q, fun x => ?_⟩
  dsimp only
  split
  · exact Nat.le_trans (hp _) (Nat.le_add_right _ _)
  · exact Nat.le_trans (hq _) (Nat.le_add_left _ _)

theorem wordCase {u : α → Word} {f : α → β} {g : α × Bool × Word → β}
    (hu : PolyBound u) (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun x => match u x with | [] => f x | b :: w => g (x,b,w)) := by
  obtain ⟨r, hr⟩ := hu
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  refine ⟨.add p (q.comp (.add .arg r)), fun x => ?_⟩
  rw [Budget.eval, Budget.eval_comp]
  dsimp only
  cases e : u x with
  | nil => exact Nat.le_trans (hp _) (Nat.le_add_right _ _)
  | cons b w =>
    have h : width (x,b,w) ≤ width x + r.eval (width x) := by
      have := hr x
      simp [e] at this
      simp only [Data.width_pair, Data.width_bit, Data.width_word]
      omega
    exact Nat.le_trans (hq (x,b,w)) (Nat.le_trans (q.mono h) (Nat.le_add_left _ _))

theorem optCase {u : α → Option Bool} {f : α → β} {g : α × Bool → β}
    (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun x => match u x with | none => f x | some b => g (x,b)) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  refine ⟨.add p (q.comp (.add .arg (.fixed 1))), fun x => ?_⟩
  rw [Budget.eval, Budget.eval_comp]
  dsimp only
  cases u x with
  | none => exact Nat.le_trans (hp _) (Nat.le_add_right _ _)
  | some b =>
    have h := hq (x,b)
    rw [Data.width_pair, Data.width_bit] at h
    exact Nat.le_trans h (Nat.le_add_left _ _)

theorem bit (f : α → Bool) : PolyBound f := ⟨.fixed 1, fun _ => Nat.le_refl 1⟩
theorem result (f : α → Option Bool) : PolyBound f := ⟨.fixed 2, fun _ => Nat.le_refl 2⟩

variable {σ : Type} [Data σ] {step : α × Nat × σ → Bool × β × σ} {out : α × σ → β}

omit [Data β] in
/-- Keep a reserve of `limit+5` cells for each remaining iteration. One
cell pays for the counter and the remaining cells pay for state growth. -/
theorem loopReserve {a : α} {i k limit cap : Nat} {s : σ}
    (inc : ∀ a i s, (step (a,i,s)).1 = false →
      width (step (a,i,s)).2.2 ≤ width s + i + 4)
    (live : (step (a,i,s)).1 = false)
    (ticks : i + (k + 1) ≤ limit)
    (reserve : width (a,i,s) + (k+1)*(limit+5) ≤ cap) :
    width (a,i+1,(step (a,i,s)).2.2) + k*(limit+5) ≤ cap := by
  have := inc a i s live
  simp only [Data.width_pair, Data.width_counter, Nat.succ_mul] at reserve ⊢
  omega

/-- It suffices to bound outputs of the step and exit procedures on
arguments of width at most `cap`, independently of which branches fire. -/
theorem loopBound {a : α} {i k limit cap size : Nat} {s : σ}
    (inc : ∀ a i s, (step (a,i,s)).1 = false →
      width (step (a,i,s)).2.2 ≤ width s + i + 4)
    (ticks : i + k ≤ limit)
    (reserve : width (a,i,s) + k*(limit+5) ≤ cap)
    (inside : ∀ v, width v ≤ cap → width (step v) ≤ size)
    (outside : ∀ v, width v ≤ cap → width (out v) ≤ size) :
    width (loopRun step out a i s k) ≤ size := by
  induction k generalizing i s with
  | zero =>
    apply outside (a,s)
    simp only [Data.width_pair, Data.width_counter] at reserve ⊢
    omega
  | succ k ih =>
    simp only [loopRun]
    split
    · have h := inside (a,i,s) (by omega)
      generalize step (a,i,s) = p at h ⊢
      obtain ⟨b,r,t⟩ := p
      simp only [Data.width_pair, Data.width_bit] at h
      exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_left _ _) h)
    · rename_i h
      exact ih (by omega) (loopReserve inc (Bool.eq_false_iff.mpr h) ticks reserve)

/-- Every in-loop argument has polynomial size even if the step procedure
has a superlinear bound as a function of its own input. -/
theorem loop {start : α → σ} {n : α → Nat}
    (inside : PolyBound step) (outside : PolyBound out)
    (init : PolyBound start) (fuel : PolyBound n)
    (inc : ∀ a i s, (step (a,i,s)).1 = false →
      width (step (a,i,s)).2.2 ≤ width s + i + 4) :
    PolyBound (fun a => loopRun step out a 0 (start a) (n a)) := by
  obtain ⟨p, hp⟩ := inside
  obtain ⟨q, hq⟩ := outside
  obtain ⟨r, hr⟩ := init
  obtain ⟨t, ht⟩ := fuel
  let cap := Budget.add (.add .arg r) (.mul t (.add t (.fixed 5)))
  refine ⟨(.add p q : Budget).comp cap, fun a => ?_⟩
  rw [Budget.eval_comp, Budget.eval]
  apply loopBound (limit := t.eval (width a)) (cap := cap.eval (width a)) inc
  · simpa using ht a
  · have h : n a ≤ t.eval (width a) := ht a
    simp only [cap, Budget.eval, Data.width_pair, Data.width_counter, Nat.zero_add]
    exact Nat.add_le_add (Nat.add_le_add_left (hr a) _) (Nat.mul_le_mul_right _ h)
  · exact fun v hv => Nat.le_trans (hp v) (Nat.le_trans (p.mono hv) (Nat.le_add_right _ _))
  · exact fun v hv => Nat.le_trans (hq v) (Nat.le_trans (q.mono hv) (Nat.le_add_left _ _))

end PolyBound

theorem splitMark_width (w : Word) :
    (splitMark w).1.length + (splitMark w).2.length ≤ w.length := by
  fun_induction splitMark w <;> simp only [splitMark, List.length_cons, List.length_nil] <;> omega

theorem words_getD_width (n i : Nat) : ((words n).getD i []).length ≤ n := by
  rw [List.getD_eq_getElem?_getD]
  cases h : (words n)[i]? with
  | none => exact Nat.zero_le _
  | some w => exact length_of_mem_words (List.mem_of_getElem? h)

/-- A fixed stack machine can generate queries of length at most the
initial input size plus its clock, independently of the answer history. -/
theorem stack_strategy_bound (e k : Nat) :
    PolyBound (fun p : Word × Word => Stack.strategy e k p.1 p.2) := by
  refine ⟨.add (.fixed 1) (.add .arg (.pow (.add .arg (.fixed 2)) k)), ?_⟩
  rintro ⟨x,h⟩
  have hlen := Stack.strategy_length e k x h
  simp only [Budget.eval, Data.width_pair, Data.width_bit, Data.width_word]
  exact Nat.add_le_add_left (Nat.le_trans hlen (Nat.add_le_add
    (Nat.le_add_right _ _) (Nat.pow_le_pow_left (by omega) k))) _

variable {D : Lang}

theorem Fast.polyBoundOf {L : Library} {f : α → β} (hf : Fast L D f)
    (next : ∀ i, PolyBound (fun p : Word × Word => L.strategy i p.1 p.2)) :
    PolyBound f := by
  induction hf with
  | ident => exact ⟨.arg, fun _ => Nat.le_refl _⟩
  | const b => exact ⟨.fixed (width b), fun _ => Nat.le_refl _⟩
  | fst =>
    refine ⟨.arg, ?_⟩
    rintro ⟨x,y⟩
    rw [Data.width_pair]
    exact Nat.le_add_right _ _
  | snd =>
    refine ⟨.arg, ?_⟩
    rintro ⟨x,y⟩
    rw [Data.width_pair]
    exact Nat.le_add_left _ _
  | pair _ _ a b => exact a.pair b
  | comp _ _ a b => exact a.comp b
  | cond _ _ _ _ a b => exact a.cond b
  | wordCase _ _ _ a b c => exact a.wordCase b c
  | optCase _ _ _ _ a b => exact a.optCase b
  | someB | universal | stack => exact .result _
  | le | eqN | eqW | finite | ask => exact .bit _
  | add => exact ⟨.arg, by rintro ⟨x,y⟩; simp [Budget.eval]⟩
  | pad => exact ⟨.arg, by simp [Budget.eval]⟩
  | div4 => exact ⟨.arg, fun n => Nat.div_le_self n 4⟩
  | mod4 => exact ⟨.arg, fun n => Nat.mod_le n 4⟩
  | lg => exact ⟨.arg, Nat.log2_le_self⟩
  | pow k => exact ⟨.pow (.add .arg (.fixed 2)) k, fun _ => Nat.le_refl _⟩
  | len => exact ⟨.arg, fun _ => Nat.le_refl _⟩
  | cons => exact ⟨.arg, by rintro ⟨x,y⟩; simp [Budget.eval, Nat.add_comm]⟩
  | enc n =>
    refine ⟨.add (.add (.mul (.fixed 2) .arg) (.fixed 2)) (.fixed n), ?_⟩
    rintro ⟨x,y⟩
    simp [Budget.eval, encode_length]
  | leftW =>
    refine ⟨.arg, fun x => ?_⟩
    exact Nat.le_trans (Nat.le_add_right _ _) (splitMark_width x)
  | rightW =>
    refine ⟨.arg, fun x => ?_⟩
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (splitMark_width (splitMark x).2))
      (Nat.le_trans (Nat.le_add_left _ _) (splitMark_width x))
  | next e => exact next e
  | wordAt =>
    refine ⟨.arg, ?_⟩
    rintro ⟨n,i⟩
    rw [Data.width_pair]
    exact Nat.le_trans (words_getD_width n i) (Nat.le_add_right _ _)
  | wordCount => exact ⟨.arg, words_length⟩
  | pred => exact ⟨.arg, Nat.pred_le⟩
  | loop _ _ _ _ h a b c d => exact a.loop b c d h

theorem Fast.polyBound {f : α → β} (hf : Fast Stack.machines D f) :
    PolyBound f :=
  hf.polyBoundOf (fun e => stack_strategy_bound (unpair e).1 (unpair e).2)

theorem Fast.growth {f : α → β} (hf : Fast Stack.machines D f) :
    ∃ k : Nat, ∀ x, width (f x) ≤ (width x + 2)^k :=
  hf.polyBound.clock

/-- A polynomial bound on transcript length gives a polynomial bound on
all oracle queries, uniformly over the values of the answer bits. -/
theorem Fast.query_growth {S : Strategy}
    (hs : Fast Stack.machines D (fun p : Word × Word => S p.1 p.2)) (t : Budget) :
    ∃ k, ∀ x h : Word, h.length ≤ t.eval x.length →
      (S x h).2.length ≤ clock k x := by
  obtain ⟨p, hp⟩ := hs.polyBound
  obtain ⟨k, hk⟩ := (p.comp (.add .arg t)).clock
  refine ⟨k, ?_⟩
  intro x h lim
  have r := hp (x,h)
  change width ((S x h).1, (S x h).2) ≤ p.eval (width (x,h)) at r
  simp only [Data.width_pair, Data.width_word, Data.width_bit] at r
  have a := hk x.length
  rw [Budget.eval_comp] at a
  exact Nat.le_trans (Nat.le_add_left _ _)
    (Nat.le_trans r (Nat.le_trans (p.mono (Nat.add_le_add_left lim _)) a))

end Robust
