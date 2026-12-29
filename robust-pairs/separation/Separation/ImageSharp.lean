import Separation.ImageBound
import Separation.LiftMasks

/-!
# Sharpness of countability

Choose increasing chains on both sides by diagonalisation. Send each
source degree to the target rung indexed by its first source upper bound.
Inputs with no upper bound in the source chain go to a common upper bound
of the target chain. The preimages of those initial segments are principal
ideals, making the map a Borel-liftable join homomorphism.
-/

namespace Sep.Image.Sharp

private def chain (M : Model) : Nat → Real
  | 0 => zero
  | n+1 => join (chain M n) (fun i => !(M.run i (chain M n) i))

private def rung (M : Model) (n : Nat) := degree M (chain M n)

private theorem rising (M : Model) {i j : Nat} (le : i ≤ j) :
    rung M i ≤ rung M j := by
  induction le with
  | refl => exact Degree.le_refl _
  | @step j _ ih =>
    exact Degree.le_trans ih (degree_le.mpr (M.left (chain M j) _))

private theorem reflects (M : Model) {i j : Nat} (h : rung M i ≤ rung M j) :
    i ≤ j := by
  apply Classical.byContradiction
  intro hn
  have bad := Degree.le_trans (rising M (show j+1 ≤ i by omega)) h
  obtain ⟨k,hk⟩ := M.trans (M.right _ _) (degree_le.mp bad)
  have bit := congrFun hk k
  exact (Bool.not_eq_self _).mp bit.symm

/-- A single oracle contains all the target rungs in separate columns. -/
private def cap (P : Model) (a : Codec) : Real := fun t => chain P (a.fst t) (a.snd t)

private theorem bounded {P : Model} {a : Codec} (pa : ArrayOps P a) (n : Nat) : rung P n ≤ degree P (cap P a) := by
  have hc : column a (cap P a) n = chain P n := by
    funext i
    simp only [column, cap, a.left, a.right]
  exact degree_le.mpr (hc ▸ pa.col (cap P a) n)

variable {E P : Model} {a : Codec} {c : Real}

private def hit (x : Degree E) (n : Nat) := x ≤ rung E n

private noncomputable def level (P : Model) (c : Real) (x : Degree E) : Real := by
  classical
  exact if ∃ n, hit x n then chain P (pick (hit x)) else c

private noncomputable def exampleMap (P : Model) (c : Real) (x : Degree E) := degree P (level P c x)

private theorem atFirst {x : Degree E} {n : Nat} (e : First (hit x) n) :
    exampleMap P c x = rung P n := by
  simp only [exampleMap, level, if_pos (show ∃ i, hit x i from ⟨n,e.1⟩),e.pick_eq,rung]

private theorem outside {x : Degree E} (e : ¬ ∃ n, hit x n) :
    exampleMap P c x = degree P c := by
  simp only [exampleMap, level, if_neg e]

variable (bound : ∀ n, rung P n ≤ degree P c)
include bound in
private theorem leCap (x : Degree E) : exampleMap P c x ≤ degree P c := by
  by_cases e : ∃ n, hit x n
  · obtain ⟨i,hi⟩ := First.exists e
    rw [atFirst hi]
    exact bound i
  · rw [outside e]
    exact Degree.le_refl _

private theorem leRung {x : Degree E} {n : Nat} (h : hit x n) :
    exampleMap P c x ≤ rung P n := by
  obtain ⟨i, hi⟩ := First.exists (p := hit x) ⟨n,h⟩
  rw [atFirst hi]
  exact rising P (Nat.le_of_not_gt (fun lt => hi.2 n lt h))

include bound in
private theorem mono {x y : Degree E} (h : x ≤ y) :
    exampleMap P c x ≤ exampleMap P c y := by
  by_cases e : ∃ n, hit y n
  · obtain ⟨i,hi⟩ := First.exists e
    rw [atFirst hi]
    exact leRung (x := x) (n := i) (Degree.le_trans h hi.1)
  · rw [outside e]
    exact leCap bound x

include bound in
private theorem addBound (x y : Degree E) :
    exampleMap P c (djoin x y) ≤ djoin (exampleMap P c x) (exampleMap P c y) := by
  by_cases ex : ∃ i, hit x i
  · by_cases ey : ∃ j, hit y j
    · obtain ⟨i,hi⟩ := First.exists ex
      obtain ⟨j,hj⟩ := First.exists ey
      rw [atFirst hi, atFirst hj]
      rcases Nat.le_total i j with ij|ji
      · have hy : hit (djoin x y) j :=
          djoin_le (Degree.le_trans hi.1 (rising E ij)) hj.1
        exact Degree.le_trans (leRung hy) (le_djoin_right _ _)
      · have hx : hit (djoin x y) i :=
          djoin_le hi.1 (Degree.le_trans hj.1 (rising E ji))
        exact Degree.le_trans (leRung hx) (le_djoin_left _ _)
    · rw [outside ey]
      exact Degree.le_trans (leCap bound _) (le_djoin_right _ _)
  · rw [outside ex]
    exact Degree.le_trans (leCap bound _) (le_djoin_left _ _)

include bound in
private theorem preserves : PreservesJoins (E := E) (exampleMap P c) := fun x y =>
  Degree.le_antisymm (addBound bound x y)
    (djoin_le (mono bound (le_djoin_left x y)) (mono bound (le_djoin_right x y)))

private theorem lifted : HasBorelLift (E := E) (exampleMap P c) := by
  refine ⟨fun X => level P c (degree E X), ?_, fun _ => rfl⟩
  intro A _
  let R (n : Nat) (X : Real) := hit (degree E X) n
  have b (n : Nat) : Borel (R n) :=
    Meas.le E cont_id.meas (Meas.const (chain E n))
  have firstBorel (n : Nat) : Borel (fun X => First (hit (degree E X)) n) :=
    (b n).and (Borel.all fun i => (Borel.const (i < n)).imp (b i).neg)
  have normal := Borel.ex fun n => (firstBorel n).and (Borel.const (A (chain P n)))
  have last := (Borel.ex b).neg.and (Borel.const (A c))
  apply (normal.or last).congr
  intro X
  change ((∃ n, First (hit (degree E X)) n ∧ A (chain P n)) ∨
    (¬ ∃ n, hit (degree E X) n) ∧ A c) ↔ A (level P c (degree E X))
  unfold level
  constructor
  · rintro (⟨n,h,ha⟩ | ⟨e,ha⟩)
    · rw [if_pos (show ∃ i, hit (degree E X) i from ⟨n,h.1⟩), h.pick_eq]
      exact ha
    · rw [if_neg e]
      exact ha
  · split
    · next e =>
      obtain ⟨n, hn⟩ := First.exists e
      rw [hn.pick_eq]
      exact fun ha => .inl ⟨n,hn,ha⟩
    · next e => exact fun ha => .inr ⟨e,ha⟩

private theorem hits (n : Nat) : exampleMap P c (rung E n) = rung P n :=
  atFirst ⟨Degree.le_refl _, fun i hi h =>
    Nat.not_le_of_lt hi (reflects E (i := n) (j := i) h)⟩

/-- A matching lower bound. Even a homomorphism preserving the least
degree can have infinitely many distinct outputs. -/
theorem sharp (E : Model) (pa : ArrayOps P a) :
    ∃ h : Degree E → Degree P, PreservesJoins h ∧ HasBorelLift h ∧
      h (degree E zero) = degree P zero ∧
      ∃ e : Nat → Range h, ∀ i j, e i = e j → i = j := by
  refine ⟨exampleMap P (cap P a), preserves (bounded pa), lifted, hits 0, fun n =>
    ⟨rung P n, rung E n, hits n⟩, ?_⟩
  intro i j eq
  have e : rung P i = rung P j := congrArg Subtype.val eq
  apply Nat.le_antisymm
  · apply reflects P
    rw [e]
    exact Degree.le_refl _
  · apply reflects P
    rw [e]
    exact Degree.le_refl _

end Sep.Image.Sharp
