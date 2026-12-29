import Robust.BlockCodeRealize
import Robust.BlockCodeCompiler

/-!
# From word programs to raw oracle stack machines

The first compiler theorem gives a clock by which a real halt occurs.
The second builds a finite controller which tries increasing unary bounds
until the program reports some answer. No time bound is needed in this case.
-/
namespace Robust.Low

variable {D X : Lang}

theorem input_free (x : Word) : Free (input x) 1 := by
  intro j hj
  exact put_other (s := fun _ => []) (w := x) (by omega : j ≠ 0)

theorem FP.stack (h : FP D X) :
    ∃ e k, ∀ x, Stack.run e D x (clock k x) = some (X x) := by
  obtain ⟨c,p,hc⟩ := h.implements 0 1 (by decide)
  obtain ⟨k,hk⟩ := (Budget.add p (.fixed 2)).clock
  refine ⟨compile c 0,k,fun x => ?_⟩
  have done := Low.sound 0 (hc x (input x) (by rfl) (input_free x))
  rw [put_same,pack_bit] at done
  exact Stack.mono _ D x _ _ _ (hk x.length) done

private def increment (p : Word × Nat) : Word × Nat := (p.1,p.2+1)

private theorem fp_inc : FP D increment := by
  have suc : FP D Nat.succ := .recode (fun n => pack n) (.push false) (fun _ => rfl)
    (fun n => by simp [List.replicate_succ])
  exact .pair .fst (suc.comp .snd)

private def untilSome (probe : Cmd) : Cmd :=
  .whileNonempty 1 (.seq probe (.ifEmpty 2 .skip (.pop 1)))

private theorem search_runs {f : Word → Nat → Option Bool} {probe : Cmd} {p : Budget}
    (call : ∀ (y : Word × Nat) s, s 0 = pack y → Free s 2 →
      Runs D probe s
        (put (put s 2 (pack (f y.1 y.2))) 0 (pack (increment y))) (p.eval (size y)))
    (sound : ∀ x t b, f x t = some b → b = X x)
    (x : Word) (n m : Nat) (hit : f x (n+m) = some (X x))
    {s : Store} (w : s 0 = pack (x,n)) (live : s 1 = [true]) (free : Free s 2) :
    ∃ t fuel, Runs D (untilSome probe) s t fuel ∧ t 2 = [X x] := by
  induction m generalizing n s with
  | zero | succ =>
    let a := put (put s 2 (pack (f x n))) 0 (pack (x,n+1))
    have r : Runs D probe s a (p.eval (size (x,n))) := call (x,n) s w free
    have alive : a 1 = [true] := by simp [a,live]
    have value : a 2 = pack (f x n) := by simp [a]
    cases e : f x n with
    | some b =>
      have stop : Runs D (.ifEmpty 2 .skip (.pop 1)) a (put a 1 []) 3 := by
        exact .nonempty (by rw [value,e]; exact List.cons_ne_nil _ _)
          (Runs.pop.after (by rw [alive]; rfl))
      refine ⟨_,_,.more (by simp [live]) (r.seq stop) (.done (put_same _ _ _)), ?_⟩
      rw [put_other (by decide : 2 ≠ 1),value,e, sound x n b e]
      rfl
    | none =>
      first
      | exact False.elim (Option.noConfusion (e.symm.trans hit))
      | rename_i m ih
        have go : Runs D (.ifEmpty 2 .skip (.pop 1)) a a 2 :=
          .empty (by rw [value,e]; rfl) .skip
        have fresh : Free a 2 := by
          intro j hj
          by_cases q : j = 2
          · rw [q,value,e]; rfl
          · simp [a, q, show j ≠ 0 by omega, free j hj]
        obtain ⟨t,fuel,rem,out⟩ := ih (n+1) (by rw [show n+1+m = n+m.succ by omega]; exact hit)
          (s := a) (put_same _ _ _) alive fresh
        exact ⟨_,_,.more (by simp [live]) (r.seq go) rem, out⟩

theorem FP.search {f : Word → Nat → Option Bool}
    (h : FP D (fun p : Word × Nat => f p.1 p.2))
    (total : ∀ x, ∃ t, f x t = some (X x))
    (sound : ∀ x t b, f x t = some b → b = X x) :
    Stack.Turing X D := by
  have init : FP D (fun x : Word => (x,(0 : Nat))) := .pair .ident (.const _)
  obtain ⟨a,q,ha⟩ := init.implements 0 1 (by decide)
  obtain ⟨c,p,hc⟩ := h.implements.fork fp_inc.implements (by decide : 0 < 2)
  refine ⟨compile (.seq a (.seq (.push 1 true) (untilSome c))) 2, fun x => ?_⟩
  obtain ⟨m,hm⟩ := total x
  have hi := ha x (input x) rfl (input_free x)
  let u := put (input x) 0 (pack (x,(0 : Nat)))
  have hu : Free u 1 := (input_free x).update (by decide : 0 < 1) _
  have push : Runs D (.push 1 true) u (put u 1 [true]) 1 :=
    Runs.push.after (by rw [hu 1 (Nat.le_refl _)])
  obtain ⟨t,n,done,out⟩ := search_runs (f := f) hc sound x 0 m (by simpa using hm)
    (s := put u 1 [true]) (by simp [u]) (put_same _ _ _) (hu.bump.update (by decide) _)
  have r := Low.sound 2 (hi.seq (push.seq done))
  rw [out] at r
  exact ⟨_,r⟩

end Robust.Low
