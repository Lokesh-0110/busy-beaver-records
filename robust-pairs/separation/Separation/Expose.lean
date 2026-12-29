import Separation.Meas
import Separation.Dense

/-! Every cylinder contains two subcylinders on which opposite values
of a single output bit are comeager. -/

namespace Sep

private theorem avoid_real (w : Real) : Generic (fun z => z ≠ w) := by
  apply DenseOpen.generic
  constructor
  · intro x hx
    obtain ⟨i, hi⟩ := Classical.not_forall.mp (fun eq => hx (funext eq))
    refine ⟨i+1, fun y hy e => hi ?_⟩
    rw [← e]
    exact hy i (Nat.lt_succ_self _)
  · intro x n
    let y : Real := fun i => if i = n then !(w n) else x i
    refine ⟨y, ?_, ?_⟩
    · intro i hi
      change x i = y i
      simp [y, Nat.ne_of_lt hi]
    · intro e
      have bad := congrFun e n
      simp [y] at bad

variable {E P : Model}

/-- A fibre of a lift of an order isomorphism lies in a single degree,
so its elements are all among the countably many reductions of any one. -/
private theorem no_generic_fibre (iso : Iso E P) (x : Real) (k : Nat) (w : Real) :
    ¬ Gen x k (fun z => iso.f z = w) := by
  intro g
  obtain ⟨y, _, hy⟩ := g.exists
  have avoid := Generic.all (fun i => avoid_real (E.run i y))
  obtain ⟨z, _, hz, ha⟩ := (g.and (avoid.atBall x k)).exists
  have le : E.le z y := iso.iff.mp (by rw [hz, hy]; exact P.refl _)
  obtain ⟨i, hi⟩ := le
  exact ha i hi.symm

/-- On every ball some bit takes each value on a nonmeager set.
Borel regularity then gives the two smaller balls, made equally deep. -/
theorem expose (iso : Iso E P) (h : Meas iso.f) (x : Real) (k : Nat) :
    ∃ (j r : Nat) (u v : Real), k ≤ r ∧ ag k x u ∧ ag k x v ∧
      Gen u r (fun z => iso.f z j = false) ∧ Gen v r (fun z => iso.f z j = true) := by
  have bit : ∃ j, ¬ ∃ b, Gen x k (fun z => iso.f z j = b) := by
    apply Classical.not_forall.mp
    intro all
    obtain ⟨w, hw⟩ := Classical.axiomOfChoice all
    exact no_generic_fibre iso x k w ((Gen.all hw).mono fun _ e => funext e)
  obtain ⟨j, hj⟩ := bit
  have b : Borel (fun z => iso.f z j = true) :=
    h (Borel.eq (cont_eval j) (cont_const true))
  obtain ⟨u, m, hu, hm, gu⟩ := b.failure (x := x) (n := k) (fun g => hj ⟨true, g⟩)
  obtain ⟨v, n, hv, hn, gv⟩ := b.regular (x := x) (n := k)
    (fun g => hj ⟨false, g.mono (fun _ e => Bool.eq_false_iff.mpr e)⟩)
  exact ⟨j, max m n, u, v, Nat.le_trans hm (Nat.le_max_left _ _), hu, hv,
    (gu.sub (ag_refl _) (Nat.le_max_left _ _)).mono (fun _ e => Bool.eq_false_iff.mpr e),
    gv.sub (ag_refl _) (Nat.le_max_right _ _)⟩

end Sep
