module
public import Elementary.StackOracle
public import Elementary.StackArith
public import Elementary.StackClose

/-! # From elementary expressions to clocked binary stack machines

We iterate over sums backwards so that the loop's countdown gives the index
directly. Virtual oracle substitution uses an availability hypothesis which
is stable under the addition of new loop variables.
-/
@[expose] public section
open OAI.TuringRigidity
namespace Elementary.Stack

variable {α : Type} {c : Frame α} {Y : α → Oracle} {i n : α → ℕ}

/-- Sums via an accumulator, with the summands read in reverse order. -/
theorem R.sum (hn : R c n) (F : α → ℕ → ℕ)
    (hs : ∀ v, R (R.body c n v) (fun z => F z.1 (n z.1 - (z.2+1)))) :
    R c (fun x => ∑ j : Fin (n x), F x j.val) := by
  let v (x : α) (j : ℕ) := ∑ k : Fin j, F x (n x - (k.val+1))
  have h0 : R c (fun x => v x 0) := (zero c).congr fun x => by simp [v]
  have hstep : R (body c n v) (fun z => v z.1 (z.2+1)) := by
    refine ((state c n v).add (hs v)).congr ?_
    intro z
    dsimp only [v]
    rw [Fin.sum_univ_castSucc]
    rfl
  obtain ⟨N,hN⟩ := hn.bound
  obtain ⟨K,hK⟩ := (hs (fun _ _ => 0)).bound
  let T := (Clock.add .input N).subst K
  have hv (x : α) (j : ℕ) (hj : j ≤ n x) : v x j ≤ N.val (c.size x) * T.val (c.size x) := by
    have hk (k : Fin j) : F x (n x - (k.val+1)) ≤ T.val (c.size x) := by
      apply (hK (x,k.val)).trans
      simp only [T,Clock.val_subst,Clock.val]
      exact K.mono (Nat.add_le_add_left ((Nat.sub_le _ _).trans (hN x)) _)
    have h := Finset.sum_le_card_nsmul Finset.univ
      (fun k : Fin j => F x (n x - (k.val+1))) (T.val (c.size x)) (fun k _ => hk k)
    rw [Finset.card_univ,Fintype.card_fin,smul_eq_mul] at h
    exact h.trans (Nat.mul_le_mul_right _ (hj.trans (hN x)))
  refine (hn.iter v h0 hstep ⟨N.mul T,hv⟩).congr ?_
  intro x
  simpa only [v,Fin.revPerm_apply,Fin.val_rev] using
    Equiv.sum_comp Fin.revPerm (fun k : Fin (n x) => F x k.val)

/-- Simulate a program in any context which implements its oracle. -/
theorem eval_real (p : Prog) (hY : Available c Y) (hi : R c i) :
    R c (fun x => p.eval (Y x) (i x)) := by
  induction p generalizing α with
  | input => exact hi
  | num k => exact R.const c k
  | bin k a b ha hb => exact (ha hY hi).bin (hb hY hi) k
  | ask a ha => exact hY.ask (ha hY hi)
  | sum a b ha hb =>
    let n (x : α) := a.eval (Y x) (i x)
    apply (ha hY hi).sum (fun x j => b.eval (Y x) (Nat.pair (i x) j))
    intro v
    exact hb (hY.lift (Extension.loop c n v)) (hi.liftBody.pair (R.remaining c n v))
  | call f g a hf hg ha =>
    let Z (x : α) : Oracle := fun j => decide (g.eval (Y x) (Nat.pair (i x) j) = 1)
    have hZ : Available c Z := by
      intro β d s hd j hj
      exact (hg (hY.lift hd) ((hd.lift hi).pair hj)).one
    exact hf hZ (ha hY hi)
  | loop a b d e ha hb hd he =>
    let n (x : α) := a.eval (Y x) (i x)
    let k (x : α) := b.eval (Y x) (i x)
    let v (x : α) (j : ℕ) :=
      (fun y => min (e.eval (Y x) y) (k x))^[j] (min (d.eval (Y x) (i x)) (k x))
    have hk : R c k := hb hY hi
    obtain ⟨K,hK⟩ := hk.bound
    have hv (x : α) (j : ℕ) (_ : j ≤ n x) : v x j ≤ K.val (c.size x) := by
      apply le_trans _ (hK x)
      cases j with
      | zero => exact min_le_right _ _
      | succ j =>
        dsimp only [v]
        rw [Function.iterate_succ_apply']
        exact min_le_right _ _
    refine (ha hY hi).iter v ((hd hY hi).min hk) ?_ ⟨K,hv⟩
    have hbody : R (R.body c n v) (fun z => e.eval (Y z.1) (v z.1 z.2)) :=
      he (hY.lift (Extension.loop c n v)) (R.state c n v)
    refine (hbody.min hk.liftBody).congr ?_
    intro z
    dsimp only [v]
    rw [Function.iterate_succ_apply']

/-- Every elementary functional has a single finite control and clock
that work for all oracles. The clock is measured in binary input length. -/
theorem realize {f : Oracle → Oracle} (h : EFun f) :
    ∃ (q : ℕ) (M : Machine q) (c : Clock), ∀ X, M.Decides c (f X) X := by
  obtain ⟨p,rfl⟩ := h
  let d : Frame (Oracle × ℕ) := ⟨Prod.fst,fun _ => [],fun _ => 0⟩
  let c := d.push Prod.snd
  obtain ⟨t,P,hp⟩ := (eval_real p (Available.actual c) (R.top d Prod.snd)).one
  apply closure (inputFlow.seq P) (.add inputCost t)
  intro X i
  refine ⟨tok i [],?_⟩
  have hP := (hp (X,i)).2 []
  simp only [c,d,Frame.push,Nat.zero_add] at hP
  exact (run_input X i).seq hP

end Elementary.Stack
