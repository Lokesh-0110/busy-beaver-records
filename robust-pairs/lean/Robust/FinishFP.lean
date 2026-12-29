import Robust.ValueFP
import Robust.Feed
import Robust.BlockCodeFP
import Robust.StackBackCore

/-!
# From an evaluator on transcripts to binary stack programs

For a fixed numbered verifier, a polynomial number of rounds suffices
to learn all replies on its actual path. In each round the pure
interpreter computes the first question still missing a reply. No other
branch of the verifier's decision tree needs to be built.
-/

namespace Robust.Low
open VM

variable {D X : Lang}

private def reply (D : Lang) (z : Bool × Value × Word) : Bool :=
  if z.1 then false else D z.2.2

private def transcript (D : Lang) (t : Tree Value) : Nat → Word
  | 0 => []
  | n+1 =>
    let h := transcript D t n
    h ++ [reply D (t.feed h)]

private theorem transcript_length (D : Lang) (t : Tree Value) (n : Nat) :
    (transcript D t n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [transcript,ih]

private theorem transcript_ask (D : Lang) (q : Word) (k : Bool → Tree Value) (n : Nat) :
    transcript D (.ask q k) (n+1) = D q :: transcript D (k (D q)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [transcript, ih]
    rw [show (Tree.ask q k).feed (D q :: transcript D (k (D q)) n) =
        (k (D q)).feed (transcript D (k (D q)) n) from rfl]
    rfl

private theorem transcript_correct (D : Lang) (t : Tree Value) {n cap : Nat}
    (h : t.within n cap) :
    (t.feed (transcript D t n)).2.1 = t.run D := by
  induction t generalizing n with
  | ret _ => rfl
  | ask q k ih =>
    obtain ⟨_,pos,next⟩ := h
    cases n with
    | zero => omega
    | succ n =>
      rw [transcript_ask]
      exact ih _ (next _)

private def path (i : Nat) (w : Word) : Tree Value :=
  eval (price i w - 1) (unpair i).1 (.word w)

private def advance (i : Nat) (D : Lang) (p : Word × Word) : Word × Word :=
  (p.1, p.2 ++ [reply D ((path i p.1).feed p.2)])

section
variable (h : FP D (fun p : Nat × Nat × Value × Word =>
  (eval p.1 p.2.1 p.2.2.1).feed p.2.2.2))
include h

private theorem pathFP (i : Nat) :
    FP D (fun p : Word × Word => (path i p.1).feed p.2) := by
  have bound : FP D (fun x : Word => price i x - 1) :=
    (FP.pow (unpair i).2).minus (.const 1)
  exact h.comp (.pair (bound.comp .fst) (.pair (.const (unpair i).1)
    (.pair (FP.vWord.comp .fst) .snd)))

private theorem advanceFP (i : Nat) : FP D (advance i D) := by
  have p := pathFP h i
  have b : FP D (fun z : Word × Word => reply D ((path i z.1).feed z.2)) :=
    .cond p.getL (.const false) (FP.ask.comp p.getR.getR)
  exact .pair .fst (FP.append.comp (.pair .snd (b.prepend (.const []))))

theorem decideAtFP (i : Nat) : FP D (VM.decideAt i D) := by
  have bound : FP D (fun x : Word => price i x - 1) :=
    (FP.pow (unpair i).2).minus (.const 1)
  have run : FP D (fun x : Word => (x,transcript D (path i x) (price i x - 1))) := by
    refine .iter (s := fun x n => (x,transcript D (path i x) n)) bound
      (.pair .ident (.const [])) (advanceFP h i) (by intros; rfl) ?_
    refine ⟨.add (.add (.mul (.fixed 2) .arg) (.fixed 1))
      (.pow (.add .arg (.fixed 2)) (unpair i).2), ?_⟩
    intro x n hn
    simp only [size_pair,size_word,transcript_length,Budget.eval]
    exact Nat.add_le_add_left (Nat.le_trans hn (Nat.sub_le _ _)) _
  refine (FP.vAsBit.comp ((pathFP h i).comp run).getR.getL).congr ?_
  intro x
  have ok := transcript_correct D (path i x)
    (eval_bounded (price i x - 1) (unpair i).1 (.word x))
  simp only [VM.decideAt,tree,Tree.run_convert]
  exact congrArg Value.asBit ok

theorem toStackPoly (poly : VM.Poly X D) : Stack.HaltsPoly X D := by
  obtain ⟨i,rfl⟩ := VM.poly_number.mp poly
  exact (decideAtFP h i).stack

/-- A raw program already has the desired form. For a search program
first normalize the verifiers so that a hit in *any* round gives the
correct answer, then compile one round inside an unbounded loop. -/
theorem toStackTuring (run : VM.Turing X D) : Stack.Turing X D := by
  obtain ⟨p,hp⟩ := run
  cases p with
  | raw e => exact ⟨e,hp⟩
  | search i j =>
    obtain ⟨Y,N,rY,rN,yes,no⟩ := (Robust.search_iff VM.library X D).mpr
      (VM.turing_iff.mp ⟨.search i j,hp⟩)
    have fy : FP D Y := by
      obtain ⟨a,rfl⟩ := VM.number rY
      exact decideAtFP h a
    have fn : FP D N := by
      obtain ⟨a,rfl⟩ := VM.number rN
      exact decideAtFP h a
    have arg : FP D (fun p : Word × Nat => encode p.1 (List.replicate p.2 false) 0) :=
      FP.marked.comp (.pair .fst (FP.marked.comp (.pair (FP.wire.comp .snd) (.const []))))
    have fast : FP D (fun p : Word × Nat => Stack.round Y N p.1 p.2) :=
      .cond (fy.comp arg) (.const (some true))
        (.cond (fn.comp arg) (.const (some false)) (.const none))
    refine FP.search (f := Stack.round Y N) fast ?_ ?_
    · intro x
      cases bit : X x with
      | true =>
        obtain ⟨t,ht⟩ := (yes x).mp bit
        exact ⟨t, by simp [Stack.round,ht]⟩
      | false =>
        obtain ⟨t,ht⟩ := (no x).mp bit
        have reject : Y (encode x (List.replicate t false) 0) ≠ true := by
          intro hit
          exact Bool.noConfusion (bit.symm.trans ((yes x).mpr ⟨t,hit⟩))
        exact ⟨t, by simp [Stack.round,reject,ht]⟩
    · intro x t b event
      simp only [Stack.round] at event
      split at event
      · rename_i y
        exact (Option.some.inj event).symm.trans ((yes x).mpr ⟨t,y⟩).symm
      · split at event
        · rename_i n
          exact (Option.some.inj event).symm.trans ((no x).mpr ⟨t,n⟩).symm
        · contradiction

end
end Robust.Low
