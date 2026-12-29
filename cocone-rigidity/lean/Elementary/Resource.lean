module
public import Elementary.Program

/-!
# A uniform elementary bound on evaluation

We charge for the actual number of summands and loop steps. An oracle reply
at index `j` has a parameterised extra cost `q j`. In particular, a call with
a substituted oracle pays for evaluating the inner program *at each query*.
Local operations pay a polynomial in their numerical operands and results.
This is a cost semantics for the program language, independent of any choice
of Turing machine or binary encoding of its work tapes.
-/

@[expose] public section
open OAI.TuringRigidity

namespace Elementary

/-- A generous polynomial charge for a local operation on data of size `n`. -/
def work (n : ℕ) : ℕ := (n + 1) ^ 4

theorem work_mono : Monotone work := fun _ _ h =>
  Nat.pow_le_pow_left (Nat.succ_le_succ h) 4

namespace Prog

/-- State of a bounded iteration immediately before step `t`. -/
def state (c a b : Prog) (X : Oracle) (i t : ℕ) : ℕ :=
  (fun x => min (b.eval X x) (c.eval X i))^[t] (min (a.eval X i) (c.eval X i))

theorem state_succ (c a b : Prog) (X : Oracle) (i t : ℕ) :
    state c a b X i (t + 1) = min (b.eval X (state c a b X i t)) (c.eval X i) :=
  Function.iterate_succ_apply' _ _ _

theorem state_le (c a b : Prog) (X : Oracle) (i t : ℕ) :
    state c a b X i t ≤ c.eval X i := by
  cases t with
  | zero => exact min_le_right _ _
  | succ t => rw [state_succ]; exact min_le_right _ _

/-- Cost of evaluation, including query preparation and an arbitrary additional
charge `q j` per external oracle reply. A sum pays for each accumulator update
using the final total as an upper bound for every partial sum. -/
def time : Prog → Oracle → ℕ → (ℕ → ℕ) → ℕ
  | .input, _, i, _ => work i
  | .num k, _, _, _ => work k
  | .bin k a b, X, i, q =>
      a.time X i q + b.time X i q +
        work (a.eval X i + b.eval X i + (bin k a b).eval X i)
  | .ask a, X, i, q => a.time X i q + work (a.eval X i) + q (a.eval X i)
  | .sum a b, X, i, q =>
      a.time X i q + work (i + a.eval X i) +
        ∑ j : Fin (a.eval X i),
          (b.time X (Nat.pair i j.val) q +
            work (i + a.eval X i + Nat.pair i j.val + (sum a b).eval X i))
  | .call f g a, X, i, q =>
      a.time X i q + work (i + a.eval X i + (call f g a).eval X i) +
        f.time (fun j => decide (g.eval X (Nat.pair i j) = 1)) (a.eval X i)
          (fun j => g.time X (Nat.pair i j) q +
                    work (i + j + Nat.pair i j + g.eval X (Nat.pair i j)))
  | .loop d c a b, X, i, q =>
      d.time X i q + c.time X i q + a.time X i q +
        work (i + d.eval X i + c.eval X i + a.eval X i) +
        ∑ j : Fin (d.eval X i),
          (b.time X (state c a b X i j.val) q +
            work (d.eval X i + c.eval X i + b.eval X (state c a b X i j.val)))

end Prog

local infixl:65 " +ᶜ " => Clock.add
local infixl:70 " *ᶜ " => Clock.mul

private def charge (a : Clock) : Clock :=
  let s := a +ᶜ .num 1
  (s *ᶜ s) *ᶜ (s *ᶜ s)

private theorem val_charge (a : Clock) (n : ℕ) :
    (charge a).val n = work (a.val n) := by
  simp only [charge, Clock.val, work, show 4 = 2 + 2 from rfl, Nat.pow_add, Nat.pow_two]

private def pairBound (a b : Clock) : Clock :=
  let s := a +ᶜ b +ᶜ .num 1
  s *ᶜ s

private theorem pair_le {i j n : ℕ} {a b : Clock} (hi : i ≤ a.val n) (hj : j ≤ b.val n) :
    Nat.pair i j ≤ (pairBound a b).val n := by
  refine (Nat.pair_lt_max_add_one_sq i j).le.trans ?_
  rw [Nat.pow_two]
  simp only [pairBound, Clock.val]
  exact Nat.mul_le_mul (by omega) (by omega)

private def opBound (a b : Clock) : Clock :=
  a +ᶜ b +ᶜ a *ᶜ b +ᶜ .exp a +ᶜ pairBound a b +ᶜ .num 1

private theorem op_le (k : ℕ) {i j n : ℕ} {a b : Clock}
    (hi : i ≤ a.val n) (hj : j ≤ b.val n) : op k i j ≤ (opBound a b).val n := by
  have hp := pair_le hi hj
  have hm := Nat.mul_le_mul hi hj
  have he := Nat.pow_le_pow_right (by decide : 2 > 0) hi
  have hl : i.unpair.1 ≤ i := by simpa using Nat.left_le_pair i.unpair.1 i.unpair.2
  have hr : i.unpair.2 ≤ i := by simpa using Nat.right_le_pair i.unpair.1 i.unpair.2
  have hd := Nat.div_le_self i j
  have hrm := Nat.mod_le i j
  have hq := Bool.toNat_le (decide (i = j))
  have ht := Bool.toNat_le (decide (i < j))
  have hb := Bool.toNat_le (i.testBit j)
  simp only [opBound, Clock.val]
  generalize 2 ^ a.val n = K at *
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | _ + 12 => simp only [op]; omega

private theorem finSum_le {m M n : ℕ} {f : Fin m → ℕ} (hm : m ≤ M)
    (h : ∀ j, f j ≤ n) : ∑ j, f j ≤ M * n := by
  calc
    _ ≤ ∑ _j : Fin m, n := Finset.sum_le_sum fun j _ => h j
    _ = m * n := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hm

private theorem add_cost {x y a b m : ℕ}
    (h : x ≤ a * (m + 1)) (k : y ≤ b * (m + 1)) :
    x + y ≤ (a + b) * (m + 1) := by
  rw [Nat.add_mul]
  exact Nat.add_le_add h k

private theorem work_cost {x a m : ℕ} (h : x ≤ a) : work x ≤ work a * (m + 1) :=
  (work_mono h).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

private theorem sum_cost {x a b m : ℕ} {f : Fin x → ℕ} (hx : x ≤ a)
    (h : ∀ j, f j ≤ b * (m + 1)) : ∑ j, f j ≤ a * b * (m + 1) := by
  rw [Nat.mul_assoc]
  exact finSum_le hx h

private theorem extend_cost {x a b m : ℕ} (h : x ≤ a * (m + 1)) (hab : a ≤ b) :
    x ≤ b * (m + 1) := h.trans (Nat.mul_le_mul_right _ hab)

namespace Prog

/-- One clock controls output, dependence on the oracle, and running time.
The last clause supports substitution of nonconstant-cost oracles. -/
def Bounded (p : Prog) (c : Clock) : Prop :=
  ∀ i n, i ≤ n → ∀ X : Oracle,
    p.eval X i ≤ c.val n ∧
    (∀ Y : Oracle, (∀ j < c.val n, X j = Y j) → p.eval X i = p.eval Y i) ∧
    ∀ (q : ℕ → ℕ) (m : ℕ), (∀ j < c.val n, q j ≤ m) → p.time X i q ≤ c.val n * (m + 1)

private theorem bounded_bin {a b : Prog} {A B : Clock} (k : ℕ)
    (ha : a.Bounded A) (hb : b.Bounded B) : ∃ c, (bin k a b).Bounded c := by
  let O := opBound A B
  refine ⟨A +ᶜ B +ᶜ O +ᶜ charge (A +ᶜ B +ᶜ O), ?_⟩
  intro i n hi X
  obtain ⟨va, ea, ta⟩ := ha i n hi X
  obtain ⟨vb, eb, tb⟩ := hb i n hi X
  have vo : (bin k a b).eval X i ≤ O.val n := op_le k va vb
  simp only [Clock.val, val_charge]
  refine ⟨by omega, ?_, ?_⟩
  · intro Y h
    rw [eval, eval, ea Y (fun j hj => h j (by omega)), eb Y (fun j hj => h j (by omega))]
  · intro q m h
    rw [time]
    exact add_cost (extend_cost (add_cost (ta q m (fun j hj => h j (by omega)))
      (tb q m (fun j hj => h j (by omega)))) (by omega)) (work_cost (by omega))

private theorem bounded_ask {a : Prog} {A : Clock}
    (ha : a.Bounded A) : ∃ c, (ask a).Bounded c := by
  refine ⟨A +ᶜ charge A +ᶜ .num 1, ?_⟩
  intro i n hi X
  obtain ⟨va, ea, ta⟩ := ha i n hi X
  simp only [Clock.val, val_charge]
  refine ⟨(Bool.toNat_le _).trans (by omega), ?_, ?_⟩
  · intro Y h
    rw [eval, eval, h _ (by omega), ea Y (fun j hj => h j (by omega))]
  · intro q m h
    rw [time]
    refine add_cost (add_cost (ta q m (fun j hj => h j (by omega))) (work_cost va)) ?_
    rw [Nat.one_mul]
    exact Nat.le_succ_of_le (h _ (by omega))

private theorem bounded_sum {a b : Prog} {A B : Clock}
    (ha : a.Bounded A) (hb : b.Bounded B) : ∃ c, (sum a b).Bounded c := by
  let P := pairBound .input A
  let L := P.subst B
  let V := A *ᶜ L
  let U := charge (.input +ᶜ A +ᶜ P +ᶜ V)
  refine ⟨A +ᶜ L +ᶜ V +ᶜ charge (.input +ᶜ A) +ᶜ A *ᶜ (L +ᶜ U), ?_⟩
  intro i n hi X
  obtain ⟨va, ea, ta⟩ := ha i n hi X
  have hp (j : Fin (a.eval X i)) : Nat.pair i j.val ≤ P.val n :=
    pair_le (a := .input) hi (j.isLt.le.trans va)
  have vs : (sum a b).eval X i ≤ A.val n * B.val (P.val n) := by
    rw [eval]
    exact finSum_le va fun j => (hb _ _ (hp j) X).1
  simp only [V, L, U, Clock.val, val_charge, Clock.val_subst]
  refine ⟨by omega, ?_, ?_⟩
  · intro Y h
    rw [eval, eval, ← ea Y (fun j hj => h j (by omega))]
    exact Finset.sum_congr rfl fun j _ =>
      (hb _ _ (hp j) X).2.1 Y (fun k hk => h k (by omega))
  · intro q m h
    rw [time]
    refine add_cost (add_cost (extend_cost (ta q m (fun j hj => h j (by omega))) (by omega))
      (work_cost (by omega))) (sum_cost va ?_)
    intro j
    have vp := hp j
    exact add_cost ((hb _ _ vp X).2.2 q m (fun k hk => h k (by omega)))
      (work_cost (by omega))

private theorem bounded_loop {d c a b : Prog} {D C A B : Clock}
    (hd : d.Bounded D) (hc : c.Bounded C) (ha : a.Bounded A) (hb : b.Bounded B) :
    ∃ r, (loop d c a b).Bounded r := by
  let L := C.subst B
  let U := charge (.input +ᶜ D +ᶜ C +ᶜ A)
  let V := charge (D +ᶜ C +ᶜ L)
  refine ⟨D +ᶜ C +ᶜ A +ᶜ L +ᶜ U +ᶜ D *ᶜ (L +ᶜ V), ?_⟩
  intro i n hi X
  obtain ⟨vd, ed, td⟩ := hd i n hi X
  obtain ⟨vc, ec, tc⟩ := hc i n hi X
  obtain ⟨va, ea, ta⟩ := ha i n hi X
  have hs (t) := (state_le c a b X i t).trans vc
  simp only [V, L, U, Clock.val, val_charge, Clock.val_subst]
  refine ⟨(hs (d.eval X i)).trans (by omega), ?_, ?_⟩
  · intro Y h
    have ec' := ec Y fun j hj => h j (by omega)
    have es (t : ℕ) : state c a b X i t = state c a b Y i t := by
      induction t with
      | zero =>
        exact congrArg₂ min (ea Y fun j hj => h j (by omega)) ec'
      | succ t ih =>
        have eb := (hb _ _ (hs t) X).2.1 Y fun j hj => h j (by omega)
        rw [state_succ, state_succ, eb, ih, ec']
    change state c a b X i (d.eval X i) = state c a b Y i (d.eval Y i)
    rw [es, ed Y (fun j hj => h j (by omega))]
  · intro q m h
    rw [time]
    have td' := td q m fun j hj => h j (by omega)
    have tc' := tc q m fun j hj => h j (by omega)
    have ta' := ta q m fun j hj => h j (by omega)
    refine add_cost (add_cost (extend_cost (add_cost (add_cost td' tc') ta') (by omega))
      (work_cost (by omega))) (sum_cost vd ?_)
    intro j
    obtain ⟨vb, _, tb⟩ := hb _ _ (hs j.val) X
    exact add_cost (tb q m (fun k hk => h k (by omega))) (work_cost (by omega))

private theorem nested_cost {x a b m : ℕ} (h : x ≤ a * (b * (m + 1) + 1)) :
    x ≤ a * (b + 1) * (m + 1) := by
  rw [Nat.mul_assoc]
  apply h.trans
  apply Nat.mul_le_mul_left
  rw [Nat.add_mul, Nat.one_mul]
  omega

private theorem bounded_call {f g a : Prog} {F G A : Clock}
    (hf : f.Bounded F) (hg : g.Bounded G) (ha : a.Bounded A) :
    ∃ c, (call f g a).Bounded c := by
  let K := A.subst F
  let P := pairBound .input K
  let L := P.subst G
  let U := charge (.input +ᶜ A +ᶜ K)
  let V := charge (.input +ᶜ K +ᶜ P +ᶜ L)
  refine ⟨A +ᶜ K +ᶜ L +ᶜ U +ᶜ K *ᶜ (L +ᶜ V +ᶜ .num 1), ?_⟩
  intro i n hi X
  obtain ⟨va, ea, ta⟩ := ha i n hi X
  let Z : Oracle := fun j => decide (g.eval X (Nat.pair i j) = 1)
  obtain ⟨vf, ef, tf⟩ := hf _ _ va Z
  have vo : (call f g a).eval X i ≤ F.val (A.val n) := vf
  have hp (j) (hj : j < F.val (A.val n)) : Nat.pair i j ≤ P.val n :=
    pair_le (a := .input) (b := K) hi (by simpa [K] using hj.le)
  simp only [V, L, U, K, Clock.val, val_charge, Clock.val_subst]
  refine ⟨by omega, ?_, ?_⟩
  · intro Y h
    rw [eval, eval, ← ea Y (fun j hj => h j (by omega))]
    apply ef
    intro j hj
    unfold Z
    rw [(hg _ _ (hp j hj) X).2.1 Y (fun k hk => h k (by omega))]
  · intro q m h
    rw [time]
    refine add_cost (add_cost (extend_cost (ta q m (fun j hj => h j (by omega))) (by omega))
      (work_cost (by omega))) (nested_cost (tf _ _ ?_))
    intro j hj
    have vp := hp j hj
    obtain ⟨vg, _, tg⟩ := hg _ _ vp X
    exact add_cost (tg q m (fun k hk => h k (by omega))) (work_cost (by omega))

/-- Every program has a uniform elementary clock, including for the work
performed on behalf of oracle queries in a nested call. -/
theorem bounded (a : Prog) : ∃ c, a.Bounded c := by
  induction a with
  | input =>
    refine ⟨.input +ᶜ charge .input, ?_⟩
    intro i n hi X
    simp only [Clock.val, val_charge, eval, time]
    exact ⟨by omega, fun _ _ => trivial, fun _ _ _ => extend_cost (work_cost hi) (by omega)⟩
  | num k =>
    refine ⟨.num k +ᶜ charge (.num k), ?_⟩
    intro i n hi X
    simp only [Clock.val, val_charge, eval, time]
    exact ⟨by omega, fun _ _ => trivial, fun _ _ _ => extend_cost (work_cost le_rfl) (by omega)⟩
  | bin k a b ha hb => exact bounded_bin k ha.choose_spec hb.choose_spec
  | ask a ha => exact bounded_ask ha.choose_spec
  | sum a b ha hb => exact bounded_sum ha.choose_spec hb.choose_spec
  | loop d c a b hd hc ha hb =>
    exact bounded_loop hd.choose_spec hc.choose_spec ha.choose_spec hb.choose_spec
  | call f g a hf hg ha => exact bounded_call hf.choose_spec hg.choose_spec ha.choose_spec

/-- The actual external queries, including those whose answers are discarded.
The oracle of `f` in a call is virtual, so an external query there comes from
running `g` on a query made by `f`. -/
def Queries : Prog → Oracle → ℕ → ℕ → Prop
  | .input, _, _, _ | .num _, _, _, _ => False
  | .bin _ a b, X, i, j => a.Queries X i j ∨ b.Queries X i j
  | .ask a, X, i, j => a.Queries X i j ∨ a.eval X i = j
  | .sum a b, X, i, j =>
      a.Queries X i j ∨ ∃ t : Fin (a.eval X i), b.Queries X (Nat.pair i t.val) j
  | .call f g a, X, i, j =>
      a.Queries X i j ∨ ∃ k,
        f.Queries (fun s => decide (g.eval X (Nat.pair i s) = 1)) (a.eval X i) k ∧
        g.Queries X (Nat.pair i k) j
  | .loop d c a b, X, i, j =>
      d.Queries X i j ∨ c.Queries X i j ∨ a.Queries X i j ∨
      ∃ t : Fin (d.eval X i), b.Queries X (state c a b X i t.val) j

private theorem term_le_sum {l : ℕ} (t : Fin l) (f : Fin l → ℕ) :
    f t ≤ ∑ j, f j :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)

theorem query_cost {p : Prog} {X : Oracle} {i j : ℕ}
    (h : p.Queries X i j) (q : ℕ → ℕ) : q j ≤ p.time X i q := by
  induction p generalizing X i j q with
  | input | num => contradiction
  | bin k a b ha hb =>
    rw [time]
    rcases h with h | h
    · exact (ha h q).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    · exact (hb h q).trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  | ask a ha =>
    rw [time]
    rcases h with h | rfl
    · exact (ha h q).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    · exact Nat.le_add_left _ _
  | sum a b ha hb =>
    rw [time]
    rcases h with h | ⟨t,h⟩
    · exact (ha h q).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    · refine le_trans ?_ (Nat.le_add_left _ _)
      refine le_trans ?_ (term_le_sum t _)
      exact (hb h q).trans (Nat.le_add_right _ _)
  | loop d c a b hd hc ha hb =>
    rw [time]
    rcases h with h | h | h | ⟨t,h⟩
    · have := hd h q; omega
    · have := hc h q; omega
    · have := ha h q; omega
    · refine le_trans ?_ (Nat.le_add_left _ _)
      refine le_trans ?_ (term_le_sum t _)
      exact (hb h q).trans (Nat.le_add_right _ _)
  | call f g a hf hg ha =>
    rw [time]
    rcases h with h | ⟨k,hk,hj⟩
    · exact (ha h q).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    · refine le_trans ?_ (Nat.le_add_left _ _)
      refine le_trans ?_ (hf hk _)
      exact (hg hj q).trans (Nat.le_add_right _ _)

/-- An expensive reply outside the clock's range cannot occur. -/
theorem Bounded.query_lt {a : Prog} {c : Clock} (h : a.Bounded c)
    {i n j : ℕ} {X : Oracle} (hi : i ≤ n) (hj : a.Queries X i j) : j < c.val n := by
  by_contra! hge
  let q (k : ℕ) := if k = j then c.val n + 1 else 0
  have ht := (h i n hi X).2.2 q 0 (fun k hk => by simp [q, show k ≠ j by omega])
  have hq := (query_cost hj q).trans ht
  simp [q] at hq

/-- One clock bounds the numerical result, the cost with unit-cost oracle
access included in `work`, and every actual query on every oracle. -/
theorem resource_bound (p : Prog) : ∃ c : Clock, ∀ i n, i ≤ n → ∀ X : Oracle,
    p.eval X i ≤ c.val n ∧ p.time X i (fun _ => 0) ≤ c.val n ∧
    ∀ j, p.Queries X i j → j < c.val n := by
  obtain ⟨c,h⟩ := p.bounded
  refine ⟨c, fun i n hi X => ⟨(h i n hi X).1, ?_, fun _ hj => h.query_lt hi hj⟩⟩
  simpa using (h i n hi X).2.2 (fun _ => 0) 0 (fun _ _ => le_rfl)

/-- Word-length version. This covers all length-`n` words under the
length-lexicographic indexing, including the empty input. -/
theorem word_bound (p : Prog) : ∃ c : Clock, ∀ i n, i < 2 ^ (n + 1) → ∀ X : Oracle,
    p.eval X i ≤ c.val n ∧ p.time X i (fun _ => 0) ≤ c.val n ∧
    ∀ j, p.Queries X i j → j < c.val n := by
  obtain ⟨c,h⟩ := p.resource_bound
  refine ⟨(Clock.exp (.input +ᶜ .num 1)).subst c, ?_⟩
  intro i n hi X
  rw [Clock.val_subst]
  exact h _ _ hi.le X

theorem use_bound (a : Prog) : ∃ c : Clock, ∀ i n, i ≤ n → ∀ X Y : Oracle,
    (∀ j < c.val n, X j = Y j) → a.eval X i = a.eval Y i := by
  obtain ⟨c, hc⟩ := a.bounded
  exact ⟨c, fun i n hi X => (hc i n hi X).2.1⟩

end Prog

theorem EFun.continuous {f} (hf : EFun f) : Continuous f := by
  obtain ⟨p, rfl⟩ := hf
  obtain ⟨c, h⟩ := p.use_bound
  apply TT.continuous_of_locally_determined
  intro X n
  refine ⟨c.val n, fun Y hY => ?_⟩
  unfold Prog.output
  rw [h n n le_rfl Y X hY]

end Elementary
