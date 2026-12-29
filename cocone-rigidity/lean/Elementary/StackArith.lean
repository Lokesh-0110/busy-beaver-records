module
public import Elementary.StackIter

/-! # Arithmetic instructions on stacks

For quotient and square root, increment a tentative answer until
the next candidate fails a monotone test. The dividend bounds the
number of trials for division, including division by zero. -/
@[expose] public section
namespace Elementary.Stack.R

variable {α : Type} {c : Frame α} {f g u v : α → ℕ}

theorem add (hf : R c f) (hg : R c g) : R c (fun x => f x + g x) := by
  obtain ⟨a,ha⟩ := hf.bound
  obtain ⟨b,hb⟩ := hg.bound
  refine hg.iter (fun x j => f x + j) hf (state _ _ _).succ ?_
  exact ⟨a.add b,fun x j hj => Nat.add_le_add (ha x) (hj.trans (hb x))⟩

theorem sub (hf : R c f) (hg : R c g) : R c (fun x => f x - g x) := by
  obtain ⟨a,ha⟩ := hf.bound
  refine hg.iter (fun x j => f x - j) hf ?_ ⟨a,fun x j _ => (Nat.sub_le _ _).trans (ha x)⟩
  exact (state c g (fun x j => f x - j)).pred.congr fun _ => Nat.sub_sub _ _ _

theorem mul (hf : R c f) (hg : R c g) : R c (fun x => f x * g x) := by
  obtain ⟨a,ha⟩ := hf.bound
  obtain ⟨b,hb⟩ := hg.bound
  refine hg.iter (fun x j => f x * j) ((zero c).congr fun _ => (Nat.mul_zero _).symm) ?_
    ⟨a.mul b,fun x j hj => Nat.mul_le_mul (ha x) (hj.trans (hb x))⟩
  exact ((state c g (fun x j => f x * j)).add hf.liftBody).congr fun _ => (Nat.mul_succ _ _).symm

theorem pow2 (hf : R c f) : R c (fun x => 2 ^ f x) := by
  obtain ⟨a,ha⟩ := hf.bound
  refine hf.iter (fun _ j => 2 ^ j) (const c 1) ?_
    ⟨a.exp,fun x j hj => Nat.pow_le_pow_right (by decide) (hj.trans (ha x))⟩
  have h := state c f (fun _ j => 2 ^ j)
  exact (h.add h).congr fun _ => by rw [Nat.pow_succ, Nat.mul_two]

theorem ifLe (hf : R c f) (hg : R c g) (hu : R c u) (hv : R c v) :
    R c (fun x => if f x ≤ g x then u x else v x) := by
  refine ((hf.sub hg).ifZero hu hv).congr ?_
  intro x
  simp [Nat.sub_eq_zero_iff_le]

theorem ifLt (hf : R c f) (hg : R c g) (hu : R c u) (hv : R c v) :
    R c (fun x => if f x < g x then u x else v x) :=
  hf.succ.ifLe hg hu hv

theorem eq (hf : R c f) (hg : R c g) :
    R c (fun x => (decide (f x = g x)).toNat) := by
  refine (((hf.sub hg).add (hg.sub hf)).ifZero (const _ 1) (zero _)).congr ?_
  intro x
  by_cases h : f x = g x
  · simp [h]
  · simp [h]; omega

theorem lt (hf : R c f) (hg : R c g) :
    R c (fun x => (decide (f x < g x)).toNat) := by
  refine (hf.ifLt hg (const _ 1) (zero _)).congr ?_
  intro x
  by_cases h : f x < g x <;> simp [h]

theorem pair (hf : R c f) (hg : R c g) : R c (fun x => Nat.pair (f x) (g x)) :=
  hf.ifLt hg ((hg.mul hg).add hf) (((hf.mul hf).add hf).add hg)

private theorem climb (hf : R c f) (hn : ∀ x, g x ≤ f x)
    (ht : R (body c f (fun x j => min j (g x))) (fun z =>
      if min z.2 (g z.1) + 1 ≤ g z.1 then min z.2 (g z.1) + 1 else min z.2 (g z.1))) :
    R c g := by
  obtain ⟨a,ha⟩ := hf.bound
  have h := hf.iter (fun x j => min j (g x)) ((zero c).congr fun x => (Nat.zero_min _).symm)
    (ht.congr (by intro z; split <;> omega)) ⟨a,fun x j hj => (min_le_left _ _).trans (hj.trans (ha x))⟩
  exact h.congr fun x => min_eq_right (hn x)

theorem div (hf : R c f) (hg : R c g) : R c (fun x => f x / g x) := by
  apply hf.climb (fun _ => Nat.div_le_self _ _)
  have h := state c f (fun x j => min j (f x / g x))
  refine (hg.liftBody.ifZero h ((h.succ.mul hg.liftBody).ifLe hf.liftBody h.succ h)).congr ?_
  rintro ⟨x,j⟩
  by_cases e : g x = 0
  · simp [e]
  · simp [e,Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero e)]

theorem sqrt (hf : R c f) : R c (fun x => (f x).sqrt) := by
  apply hf.climb (fun _ => Nat.sqrt_le_self _)
  have h := state c f (fun x j => min j (f x).sqrt)
  refine ((h.succ.mul h.succ).ifLe hf.liftBody h.succ h).congr ?_
  intro z
  simp only [Nat.le_sqrt]
theorem mod (hf : R c f) (hg : R c g) : R c (fun x => f x % g x) :=
  (hf.sub (hg.mul (hf.div hg))).congr fun _ => Nat.mod_eq_sub_mul_div.symm

theorem bit (hf : R c f) (hg : R c g) : R c (fun x => ((f x).testBit (g x)).toNat) :=
  (((hf.div hg.pow2).mod (const _ 2)).eq (const _ 1)).congr
    fun _ => congrArg Bool.toNat Nat.testBit_eq_decide_div_mod_eq.symm

theorem left (hf : R c f) : R c (fun x => (f x).unpair.1) := by
  have s := hf.sqrt
  have d := hf.sub (s.mul s)
  refine (d.ifLt s d s).congr ?_
  intro x
  simp only [Nat.unpair]
  split <;> rfl

theorem right (hf : R c f) : R c (fun x => (f x).unpair.2) := by
  have s := hf.sqrt
  have d := hf.sub (s.mul s)
  refine (d.ifLt s s (d.sub s)).congr ?_
  intro x
  simp only [Nat.unpair]
  split <;> rfl

theorem bin (hf : R c f) (hg : R c g) (k : ℕ) :
    R c (fun x => op k (f x) (g x)) := by
  match k with
  | 0 => exact hf.add hg
  | 1 => exact hf.mul hg
  | 2 => exact hf.sub hg
  | 3 => exact hf.div hg
  | 4 => exact hf.mod hg
  | 5 => exact hf.pow2
  | 6 => exact hf.pair hg
  | 7 => exact hf.left
  | 8 => exact hf.right
  | 9 => exact hf.eq hg
  | 10 => exact hf.lt hg
  | 11 => exact hf.bit hg
  | _ + 12 => exact zero c

theorem one (hf : R c f) : R c (fun x => (decide (f x = 1)).toNat) :=
  hf.eq (const c 1)

theorem min (hf : R c f) (hg : R c g) : R c (fun x => Min.min (f x) (g x)) :=
  (hf.ifLe hg hf hg).congr fun _ => (min_def _ _).symm

end Elementary.Stack.R
