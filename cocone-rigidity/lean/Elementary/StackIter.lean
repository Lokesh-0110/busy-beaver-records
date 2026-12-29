module
public import Elementary.StackReal

/-! # Bounded iteration on stacks

Each step consumes a tick of the countdown. It pushes a new state, then
the control restores the countdown above it and discards the old state.
The accumulator bound makes a uniform clock for the entire loop possible.
-/
@[expose] public section
open OAI.TuringRigidity
namespace Elementary.Stack.R
open Flow
variable {α : Type} {c : Frame α} {f n : α → ℕ} {v : α → ℕ → ℕ}

def body (c : Frame α) (n : α → ℕ) (v : α → ℕ → ℕ) : Frame (α × ℕ) :=
  ((c.atMap Prod.fst).push fun z => v z.1 z.2).push fun z => n z.1 - (z.2+1)

theorem liftBody (h : R c f) : R (body c n v) (fun z => f z.1) :=
  (h.pull Prod.fst).up.up

theorem state (c : Frame α) (n : α → ℕ) (v : α → ℕ → ℕ) :
    R (body c n v) (fun z => v z.1 z.2) := (top _ _).up

theorem remaining (c : Frame α) (n : α → ℕ) (v : α → ℕ → ℕ) :
    R (body c n v) (fun z => n z.1 - (z.2+1)) := top _ _

theorem bound (h : R c f) : ∃ a : Clock, ∀ x, f x ≤ a.val (c.size x) := by
  obtain ⟨a,_,ha⟩ := h
  exact ⟨a,fun x => (ha x).1⟩

private def roll := lz.seq (lr.seq (erase.seq (zl.seq rl)))
private theorem run_roll (X : Oracle) (k j i : ℕ) (l r : Tape) :
    Does roll X ⟨tok k (tok j (tok i l)),r,[]⟩ ⟨tok j (tok k l),r,[]⟩ (4*k+4*j+2*i+15) :=
  ((run_lz X k (tok j (tok i l)) r []).seq ((run_lr _ _ _ _ _).seq
    ((run_erase _ _ _ _ _).seq ((run_zl _ _ _ _ _).seq (run_rl _ _ _ _ _))))).mono (by omega)

private def pop := fixed ⟨.pop,.stay,.stay⟩
private def cycle (P : Flow) := loop positive (pop.seq (P.seq roll))

private theorem run_cycle (P : Flow) (X : Oracle) (l r : Tape) (w : ℕ → ℕ) (N V T : ℕ)
    (hv : ∀ j, j ≤ N → w j ≤ V)
    (hp : ∀ j, j < N → Does P X ⟨tok (N-(j+1)) (tok (w j) l),r,[]⟩
      ⟨tok (w (j+1)) (tok (N-(j+1)) (tok (w j) l)),r,[]⟩ T)
    (j d : ℕ) (hd : j+d = N) :
    Does (cycle P) X ⟨tok d (tok (w j) l),r,[]⟩ ⟨tok 0 (tok (w N) l),r,[]⟩
      (d*(T+6*V+4*N+17)+1) := by
  induction d generalizing j with
  | zero =>
    rw [Nat.add_zero] at hd
    rw [hd,Nat.zero_mul]
    exact stop rfl
  | succ d ih =>
    have h0 : Does pop X ⟨tok (d+1) (tok (w j) l),r,[]⟩ ⟨tok d (tok (w j) l),r,[]⟩ 1 := by
      rw [tok_succ]
      exact fixed_run _ _ _
    have h1 := hp j (by omega)
    rw [show N - (j+1) = d by omega] at h1
    have h2 := h0.seq (h1.seq (run_roll _ _ _ _ _ _))
    have hpos : positive (Work.peek X ⟨tok (d+1) (tok (w j) l),r,[]⟩) = true := by
      rw [tok_succ]; rfl
    have h3 := again hpos h2 (ih (j+1) (by omega))
    have h4 := hv j (by omega)
    have h5 := hv (j+1) (by omega)
    rw [Nat.succ_mul]
    exact h3.mono (by omega)

theorem iter (hn : R c n) (v : α → ℕ → ℕ) (h0 : R c (fun x => v x 0))
    (hs : R (body c n v) (fun z => v z.1 (z.2+1)))
    (hbound : ∃ a : Clock, ∀ x j, j ≤ n x → v x j ≤ a.val (c.size x)) :
    R c (fun x => v x (n x)) := by
  obtain ⟨N,hN⟩ := hn.bound
  obtain ⟨V,hV⟩ := hbound
  obtain ⟨A,P,ha⟩ := h0
  obtain ⟨B,Q,hb⟩ := hn.up (g := fun x => v x 0)
  obtain ⟨T,S,ht⟩ := hs
  let B' := (Clock.add .input V).subst B
  let T' := (Clock.add (.add .input V) N).subst T
  let D := Clock.add (.add (.add T' (.mul (.num 6) V)) (.mul (.num 4) N)) (.num 17)
  refine ⟨.add (.add (.add (.add V A) B') (.mul N D)) (.num 2),
    P.seq (Q.seq ((cycle S).seq pop)),fun x => ?_⟩
  have hv := hV x (n x) le_rfl
  simp only [Clock.val]
  refine ⟨by omega,fun r => ?_⟩
  have hstep (j : ℕ) (hj : j < n x) : Does S (c.oracle x)
      ⟨tok (n x-(j+1)) (tok (v x j) (c.tape x)),r,[]⟩
      ⟨tok (v x (j+1)) (tok (n x-(j+1)) (tok (v x j) (c.tape x))),r,[]⟩
      (T'.val (c.size x)) := by
    apply ((ht (x,j)).2 r).mono
    simp only [T',Clock.val_subst,Clock.val]
    exact T.mono (Nat.add_le_add (Nat.add_le_add_left (hV x j hj.le) _)
      ((Nat.sub_le _ _).trans (hN x)))
  have hl := run_cycle S (c.oracle x) (c.tape x) r (v x) (n x) (V.val (c.size x))
    (T'.val (c.size x)) (hV x) hstep 0 (n x) (Nat.zero_add _)
  have hp : Does pop (c.oracle x) ⟨tok 0 (tok (v x (n x)) (c.tape x)),r,[]⟩
      ⟨tok (v x (n x)) (c.tape x),r,[]⟩ 1 := fixed_run _ _ _
  have hq := ((hb x).2 r).mono (show B.val ((c.push (fun x => v x 0)).size x) ≤
      B'.val (c.size x) from by
    simp only [B',Clock.val_subst,Clock.val]
    exact B.mono (Nat.add_le_add_left (hV x 0 (Nat.zero_le _)) _))
  have hn₀ := hN x
  have hmul := Nat.mul_le_mul hn₀ (show T'.val (c.size x) + 6*V.val (c.size x) + 4*n x + 17 ≤ D.val (c.size x) from by simp only [D,Clock.val]; omega)
  apply (((ha x).2 r).seq (hq.seq (hl.seq hp))).mono
  simp only [D,Clock.val] at hmul ⊢
  omega
end Elementary.Stack.R
