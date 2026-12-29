import Embedding

/-!
# Cofinality of the fixed and moved points

The existing tower-height coordinate supplies finite boxes of unbounded
size. A local section needs only finitely many coordinates, so its values
on each box have an upper bound independent of the placement. The resulting
bound is fixed by singleton image. Adding a moved number to that bound
preserves the direction of motion, giving cofinally many examples of both
directions in the very same model.
-/
set_option autoImplicit false
open Filter
noncomputable section
namespace NFTransfer
variable {V W J : Type} [Nonempty V] [Nonempty W]
    {M : NFUCut.Model V} {N : NFUCut.Model W} [Fact M.Infinity] [Fact N.Infinity]
    {u : Ultrafilter J}

/-- On a cofinal family of finite boxes, the image of a section has a
bound depending only on j. Each fixed placement eventually belongs to
the box since the section uses only finitely many coordinates. -/
theorem LS.bound (height : J → ℕ) (hh : ∀ n, ∀ᶠ j in u.toFilter, n < height j)
    (a : LS J M.Num) :
    ∃ b : LS J M.Num, b.back = b ∧ ∀ᶠ z in (plane u).toFilter, a.val z ≤ b.val z := by
  classical
  obtain ⟨I, hI⟩ := a.property
  let repr (n : ℕ) (r : ↥I → Fin n) : Seq :=
    fun i => if h : i ∈ I then (r ⟨i, h⟩).val else 0
  have hb (j : J) : ∃ b : M.Num, ∀ r : ↥I → Fin (height j),
      a.val (repr (height j) r,j) ≤ b := by
    let : IsDirectedOrder M.Num := ⟨fun x y =>
      ⟨x + y, M.le_def.mpr ⟨y, rfl⟩, M.le_def.mpr ⟨x, add_comm _ _⟩⟩⟩
    obtain ⟨b,h⟩ := (Set.finite_range (fun r => a.val (repr (height j) r,j))).bddAbove
    exact ⟨b, fun r => h ⟨r,rfl⟩⟩
  choose b hb' using hb
  refine ⟨⟨fun z => b z.2, Eventually.of_forall fun _ _ => rfl⟩, rfl, ?_⟩
  change ∀ᶠ s in shifts.toFilter, ∀ᶠ j in u.toFilter, a.val (s,j) ≤ b j
  apply Eventually.of_forall
  intro s
  have h : ∀ᶠ j in u.toFilter, ∀ i ∈ I, s i < height j :=
    (eventually_all_finset I).mpr fun i _ => hh (s i)
  apply h.mono
  intro j hj
  let r : ↥I → Fin (height j) := fun i => ⟨s i.val, hj i.val i.property⟩
  rw [hI s (repr (height j) r) (fun i hi => by simp [repr, hi, r]) j]
  exact hb' j r

private theorem shift_strict {x y : M.Num} (a : M.Num) (h : x < y) : a + x < a + y :=
  lt_of_le_of_ne (add_le_add_right h.le a)
    (fun e => h.ne (M.addN_left_cancel (a := a) e))

private theorem step_strict (x : M.Num) : x < x + 1 := by
  refine lt_of_le_of_ne (M.le_def.mpr ⟨1, rfl⟩) fun e => ?_
  have h : (1 : M.Num) = 0 :=
    M.addN_left_cancel (a := x) (show x + 1 = x + 0 from e.symm.trans (add_zero _).symm)
  exact M.peano.1 0 ((zero_add _).trans h)

namespace ArithLos
variable (D : ArithLos M N u)

theorem cofinal_motion (h : Motion M u) (ht : ∀ a, N.T (D.L a) = D.L (LS.back a))
    (height : J → ℕ) (hh : ∀ n, ∀ᶠ j in u.toFilter, n < height j) (x : N.Num) :
    (∃ b, x < b ∧ N.T b = b) ∧
    (∃ b, x < b ∧ N.T b < b) ∧
    (∃ b, x < b ∧ b < N.T b) := by
  obtain ⟨a,rfl⟩ := D.surj x
  obtain ⟨b,hb,hab⟩ := LS.bound height hh a
  let d : LS J M.Num := LS.map M.nsucc b
  have hd : d.back = d := congrArg (LS.map M.nsucc) hb
  have hadd : D.L a < D.L d := by
    apply D.lt_of_eventually
    exact hab.mono fun z hle => lt_of_le_of_lt hle (by
      change _ < M.nsucc (b.val z)
      rw [M.nsucc_eq_add_one]
      exact step_strict _)
  have hfix : N.T (D.L d) = D.L d := (ht d).trans (congrArg D.L hd)
  have bigger (y : LS J M.Num) : D.L a < D.L (LS.map₂ (· + ·) d y) := by
    rw [D.add]
    exact lt_of_lt_of_le hadd (N.le_def.mpr ⟨D.L y, rfl⟩)
  have move (y : LS J M.Num) :
      N.T (D.L (LS.map₂ (· + ·) d y)) = D.L d + N.T (D.L y) := by
    rw [ht, ht]
    change D.L (LS.map₂ (· + ·) d.back y.back) = _
    rw [D.add, hd]
  obtain ⟨y, _, hy⟩ := h.down
  obtain ⟨z, _, hz⟩ := h.up
  refine ⟨⟨_, hadd, hfix⟩, ⟨_, bigger y, ?_⟩, ⟨_, bigger z, ?_⟩⟩
  · rw [move, D.add, ht]
    exact shift_strict _ (D.lt_of_eventually hy)
  · rw [move, D.add, ht]
    exact shift_strict _ (D.lt_of_eventually hz)

end ArithLos
variable (M)

/-- The three classes of fixed, upward-moving, and downward-moving
numbers are simultaneously cofinal in the target. -/
theorem cofinal_elementary_embedding :
    ∃ (W : Type) (_ : Nonempty W) (N : NFUCut.Model W) (_ : Fact N.Infinity)
      (e : M.Num → N.Num),
      ConNF.NF.IsNF W N.mem ∧ (∀ x, N.isSet x) ∧
      Function.Injective e ∧
      (∀ (φ : AForm) (ρ : ℕ → M.Num), φ.Sat M ρ ↔ φ.Sat N (fun i => e (ρ i))) ∧
      (∀ a, N.T (e a) = e a) ∧
      (∃ b, (∀ a, e a < b) ∧ N.T b < b) ∧
      (∃ c, (∀ a, e a < c) ∧ c < N.T c) ∧
      ¬ N.AxCount ∧
      (∀ x : N.Num, (∃ b, x < b ∧ N.T b = b) ∧
        (∃ b, x < b ∧ N.T b < b) ∧ (∃ b, x < b ∧ b < N.T b)) := by
  obtain ⟨B,⟨C⟩,motionB,height,hh⟩ := source_with_height M
  let _ : Fact B.N.Infinity := ⟨C.infinity⟩
  let D := Calib.presentation M C
  obtain ⟨hfix,hd,hu,hcount⟩ := D.moving motionB C.T_L
  exact ⟨B.V, inferInstance, B.N, inferInstance, D.embed, B.nf.isNF,
    fun _ => trivial, D.injective, D.elementary, hfix, hd, hu, hcount,
    D.cofinal_motion motionB C.T_L height hh⟩

end NFTransfer

#print axioms NFTransfer.cofinal_elementary_embedding
