module
public import Elementary.RealizeUse
public import Elementary.Resource

/-! # A common elementary clock for the three switch calls

Taking the sum of three use bounds at the largest queried position
avoids any need to determine the minimal use of a program. -/
@[expose] public section
open OAI.TuringRigidity
open TT (ojoin)
namespace Elementary.Finite
open Decoder

theorem use_clock {Y : Oracle} {P : Gates} {f : Fin 3 → Oracle → Oracle}
    (hf : ∀ a, EFun (f a)) (hp : ∀ a U, P a U = f a (ojoin Y (quadJoin U))) (b : List Bool) :
    ∃ w : Clock, ∀ i, Use b i (w.val i) P := by
  unfold EFun at hf
  choose p hprog using hf
  choose c hc using fun a => (p a).use_bound
  let k : Clock := .add (.num b.length) (.add (.mul (.num 2) .input) (.num 3))
  let w := k.add (k.subst ((c 0).add ((c 1).add (c 2))))
  have hw (i : ℕ) : w.val i = Bound b i +
      ((c 0).val (Bound b i) + ((c 1).val (Bound b i) + (c 2).val (Bound b i))) := by
    simp only [w, Clock.val, Clock.val_subst]
    rfl
  refine ⟨w, fun i => use_of_bounds hp (by rw [hw]; exact Nat.le_add_right _ _) ?_⟩
  intro a j hj A D he
  have hu : (c a).val (Bound b i) ≤ w.val i := by
    rw [hw]
    fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
  rw [← hprog a]
  unfold Prog.output
  rw [hc a j (Bound b i) hj.le A D (fun l hl => he l (hl.trans_le hu))]

end Elementary.Finite
