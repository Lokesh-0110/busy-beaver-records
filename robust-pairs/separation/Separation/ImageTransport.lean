import Separation.Operators
import Separation.ImageFibre

/-!
# Uniform reductions for join homomorphisms

For each use of the source oracle, we only transport a reduction to a binary
join. There is no need for an inverse, for order reflection or for small
fibres. We fix the two update programs before choosing the distinguished
output bit. The initialisation program can then depend on the block code.
-/

namespace Sep.Image

variable {E P : Model} {F : Real → Real}

private theorem chooseReduction {α : Type} [Space α] (P : Model)
    {f a : α → Real} (mf : Meas f) (ma : Meas a) (h : ∀ x, P.le (f x) (a x))
    (x : α) (k : Nat) :
    ∃ i y m, ag k x y ∧ k ≤ m ∧ Gen y m (fun z => f z = P.run i (a z)) := by
  apply Gen.cover (A := fun i z => f z = P.run i (a z))
  · apply Gen.of_forall
    intro z _
    obtain ⟨i, hi⟩ := h z
    exact ⟨i, hi.symm⟩
  · exact fun i => mf.eq ((P.cont i).meas.comp ma)

theorem programs (he : Rich E) (mf : Meas F) (h : Transport E P F) :
    ∃ i j g k, Gen g k (FirstLaw F (P.run i)) ∧ Gen g k (SecondLaw F (P.run j)) := by
  have a (g : Duo) : E.le (mix g) (join g.1 g.2) :=
    E.trans (E.add _ _) (E.lub (E.trans (he.sh _) (E.left _ _)) (E.right _ _))
  have b (g : Duo) : E.le g.1 (join (mix g) (key g)) := by
    have eq : add (key g) (mix g) = g.1 := undo _ _
    exact eq ▸ E.trans (E.add (key g) (mix g)) (E.lub (E.right _ _) (E.left _ _))
  obtain ⟨i, u, n, _, _, hp⟩ := chooseReduction P (mf.comp cont_mix.meas)
    ((mf.comp cont_fst.meas).join (mf.comp cont_snd.meas))
    (fun g => h _ _ _ (a g)) (zero, zero) 0
  obtain ⟨j, w, m, hw, hm, hq⟩ := chooseReduction P (mf.comp cont_fst.meas)
    ((mf.comp cont_mix.meas).join (mf.comp cont_key.meas))
    (fun g => h _ _ _ (b g)) u n
  exact ⟨i, j, w, m, hp.sub hw hm, hq⟩

theorem initReduction (he : Rich E) (mf : Meas F) (h : Transport E P F)
    {r : Nat} (hr : 0 < r) (δ : Real) (w : World) :
    ∃ i w' m, ag r w w' ∧ r ≤ m ∧ Gen w' m (Init F (P.run i) r δ) := by
  have aux (z : World) : P.le (F (add z.1.1 (enc r δ (query z.2.1 z.2.2))))
      (join (F z.1.1) (join (F z.2.1) (F z.2.2))) := by
    have a := h _ _ _ (he.ask r hr δ z.2.1 z.2.2)
    exact P.trans (h _ _ _ (E.add z.1.1 _))
      (P.lub (P.left _ _) (P.trans a (P.right _ _)))
  exact chooseReduction P
    (mf.comp (((cont_fst.comp cont_fst).add
      ((cont_enc r δ).comp (cont_query.comp cont_snd))).meas))
    ((mf.comp (cont_fst.comp cont_fst).meas).join
      ((mf.comp (cont_fst.comp cont_snd).meas).join
       (mf.comp (cont_snd.comp cont_snd).meas))) aux w r

end Sep.Image
