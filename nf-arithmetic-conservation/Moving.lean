import ArithLos

/-!
# Motion above the diagonal copy of arithmetic

The second index supplies a number of the source model above any fixed
source parameter. The first index gives an independently unbounded finite
height. Using a coordinate of the placement as an offset, or subtracting
it from the finite height before taking the offset, produces two local
sections that move in opposite directions under a shift.
-/
set_option autoImplicit false

open Filter
noncomputable section

/-- The Axiom of Counting says that singleton image fixes every finite cardinal. -/
def NFUCut.Model.AxCount {V : Type} [Nonempty V] (M : NFUCut.Model V)
    [Fact M.Infinity] : Prop := ∀ n : M.Num, M.T n = n

namespace NFTransfer

variable {V W J A : Type} [Nonempty V] [Nonempty W]

/-- The section representing the action of singleton image. -/
def LS.back (a : LS J A) : LS J A :=
  ⟨fun z => a.val (rot (-1) z), a.property.rotated _⟩

structure Motion (M : NFUCut.Model V) [Fact M.Infinity] (u : Ultrafilter J) : Prop where
  up : ∃ b : LS J M.Num,
    (∀ x : M.Num, ∀ᶠ z in (plane u).toFilter, x < b.val z) ∧
    (∀ᶠ z in (plane u).toFilter, b.val z < b.val (rot (-1) z))
  down : ∃ b : LS J M.Num,
    (∀ x : M.Num, ∀ᶠ z in (plane u).toFilter, x < b.val z) ∧
    (∀ᶠ z in (plane u).toFilter, b.val (rot (-1) z) < b.val z)

section Construction

variable (M : NFUCut.Model V) [Fact M.Infinity]

private theorem step (x : M.Num) : x < x + 1 := by
  refine lt_of_le_of_ne (M.le_def.mpr ⟨1, rfl⟩) fun e => ?_
  have h : (1 : M.Num) = 0 :=
    M.addN_left_cancel (a := x) (show x + 1 = x + 0 from e.symm.trans (add_zero _).symm)
  exact M.peano.1 0 ((zero_add _).trans h)

private theorem offsets (x : M.Num) : StrictMono (fun n : ℕ => x + (n : M.Num)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  simpa only [Nat.cast_succ, ← add_assoc] using step M (x + (n : M.Num))

private theorem proper_top : (atTop : Filter (ℕ × M.Num)).NeBot := by
  refine atTop_neBot_iff.mpr ⟨⟨(0, 0)⟩, ⟨fun a b => ?_⟩⟩
  exact ⟨(max a.1 b.1, a.2 + b.2),
    ⟨le_max_left _ _, M.le_def.mpr ⟨b.2, rfl⟩⟩,
    ⟨le_max_right _ _, M.le_def.mpr ⟨a.2, add_comm _ _⟩⟩⟩

/-- A single ultrafilter makes both tower heights and source numbers cofinal. -/
def cofinal : Ultrafilter (ℕ × M.Num) := @Ultrafilter.of _ atTop (proper_top M)

theorem cofinal_ge (a : ℕ × M.Num) : ∀ᶠ j in (cofinal M).toFilter, a ≤ j :=
  (eventually_ge_atTop a).filter_mono (@Ultrafilter.of_le _ atTop (proper_top M))

theorem cofinal_height (n : ℕ) : ∀ᶠ j in (cofinal M).toFilter, n < j.1 :=
  (cofinal_ge M (n + 1, 0)).mono fun _ h => h.1

theorem cofinal_num (x : M.Num) : ∀ᶠ j in (cofinal M).toFilter, x < j.2 :=
  (cofinal_ge M (0, x + 1)).mono fun _ h => lt_of_lt_of_le (step M x) h.2

private theorem above (f : Site (ℕ × M.Num) → ℕ) (x : M.Num) :
    ∀ᶠ z in (plane (cofinal M)).toFilter, x < z.2.2 + (f z : M.Num) := by
  change ∀ᶠ s in shifts.toFilter, ∀ᶠ j in (cofinal M).toFilter, x < j.2 + (f (s,j) : M.Num)
  exact Eventually.of_forall fun s => (cofinal_num M x).mono fun j h =>
    lt_of_lt_of_le h (M.le_def.mpr ⟨(f (s,j) : M.Num), rfl⟩)

/-- The order of the two ultrafilter quantifiers lets the height exceed
the placement coordinate, even though this coordinate is itself unbounded. -/
theorem motion : Motion M (cofinal M) := by
  have inc : ∀ᶠ z in (plane (cofinal M)).toFilter, z.1 (-1) < z.1 0 :=
    increasing _ (by decide)
  have ht : ∀ᶠ z in (plane (cofinal M)).toFilter, z.1 0 < z.2.1 := by
    change ∀ᶠ s in shifts.toFilter, ∀ᶠ j in (cofinal M).toFilter, s 0 < j.1
    exact Eventually.of_forall fun s => cofinal_height M (s 0)
  constructor
  · let b : LS (ℕ × M.Num) M.Num :=
      ⟨fun z => z.2.2 + ((z.2.1 - z.1 0 : ℕ) : M.Num),
        (atCoord 0).mono fun p e j => by simp only [e]⟩
    refine ⟨b, above M (fun z => z.2.1 - z.1 0), (inc.and ht).mono ?_⟩
    rintro z ⟨h₁, h₂⟩
    have h : z.2.1 - z.1 0 < z.2.1 - z.1 (-1) := by omega
    simpa only [b, rot, zero_add] using offsets M z.2.2 h
  · let b : LS (ℕ × M.Num) M.Num :=
      ⟨fun z => z.2.2 + (z.1 0 : M.Num), (atCoord 0).mono fun p e j => by simp only [e]⟩
    refine ⟨b, above M (fun z => z.1 0), inc.mono ?_⟩
    intro z h
    simpa only [b, rot, zero_add] using offsets M z.2.2 h

end Construction

namespace ArithLos

variable {M : NFUCut.Model V} {N : NFUCut.Model W} [Fact M.Infinity] [Fact N.Infinity]
    {u : Ultrafilter J} (D : ArithLos M N u)

/-- A local difference exists wherever the representatives are ordered.
The semiring has no need for a specified subtraction operation. -/
theorem lt_of_eventually {a b : LS J M.Num}
    (h : ∀ᶠ z in (plane u).toFilter, a.val z < b.val z) : D.L a < D.L b := by
  let : Nonempty M.Num := ⟨0⟩
  let gap (x y : M.Num) := Classical.epsilon (fun c => x + c = y)
  let c := LS.map₂ gap a b
  have e : D.L (LS.map₂ (· + ·) a c) = D.L b := by
    apply (D.eq_iff _ _).mpr
    apply h.mono
    intro z hz
    exact Classical.epsilon_spec (M.le_def.mp hz.le)
  rw [D.add] at e
  refine lt_of_le_of_ne (N.le_def.mpr ⟨D.L c, e⟩) ?_
  intro he
  obtain ⟨_, hlt, heq⟩ := (h.and ((D.eq_iff _ _).mp he)).exists
  exact hlt.ne heq

/-- The diagonal copy is fixed pointwise. Above its entire image there are
both a number moved down and a number moved up by singleton image. -/
theorem moving (h : Motion M u) (ht : ∀ a, N.T (D.L a) = D.L (LS.back a)) :
    (∀ x, N.T (D.embed x) = D.embed x) ∧
    (∃ b, (∀ x, D.embed x < b) ∧ N.T b < b) ∧
    (∃ c, (∀ x, D.embed x < c) ∧ c < N.T c) ∧
    ¬N.AxCount := by
  obtain ⟨b, hb, hdown⟩ := h.down
  obtain ⟨c, hc, hup⟩ := h.up
  have hd : N.T (D.L b) < D.L b := by
    rw [ht]
    exact D.lt_of_eventually (a := LS.back b) (b := b) hdown
  have hu : D.L c < N.T (D.L c) := by
    rw [ht]
    exact D.lt_of_eventually (a := c) (b := LS.back c) hup
  refine ⟨fun x => ht (LS.const x), ⟨D.L b, ?_, hd⟩, ⟨D.L c, ?_, hu⟩,
    fun hcount => hd.ne (hcount (D.L b))⟩
  · exact fun x => D.lt_of_eventually (a := LS.const x) (b := b) (hb x)
  · exact fun x => D.lt_of_eventually (a := LS.const x) (b := c) (hc x)

end ArithLos
end NFTransfer
