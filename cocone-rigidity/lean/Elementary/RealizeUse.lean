module
public import Elementary.Degrees
public import Elementary.Search

/-! # Uniform use after interleaving

An output bit below a given bound only needs the designated initial
segment of the packed oracle. The same bound suffices for each of the
four component oracles. -/
@[expose] public section
open OAI.TuringRigidity
open TT (ojoin)
namespace Elementary.Finite

theorem interleave_agree {A B C D : Oracle} {m : ℕ}
    (h : ∀ n < m, A n = C n) (k : ∀ n < m, B n = D n) :
    ∀ n < m, ojoin A B n = ojoin C D n := by
  intro n hn
  unfold ojoin
  split
  · exact h _ (by omega)
  · exact k _ (by omega)

theorem packed_agree (Y : Oracle) {U V : Quad} {m : ℕ}
    (h : ∀ a n, n < m → U a n = V a n) :
    ∀ n < m, ojoin Y (quadJoin U) n = ojoin Y (quadJoin V) n :=
  interleave_agree (fun _ _ => rfl)
    (interleave_agree (interleave_agree (h 0) (h 1)) (interleave_agree (h 2) (h 3)))

theorem use_of_bounds {Y : Oracle} {P : Decoder.Gates} {f : Fin 3 → Oracle → Oracle}
    (hp : ∀ a U, P a U = f a (ojoin Y (quadJoin U))) {i m : ℕ} {B : List Bool}
    (hm : Decoder.Bound B i ≤ m)
    (hu : ∀ a j, j < Decoder.Bound B i → ∀ A D, (∀ n < m, A n = D n) → f a A j = f a D j) :
    Decoder.Use B i m P := by
  refine ⟨hm,?_⟩
  intro a U V j hj h
  rw [hp,hp]
  exact hu a j hj _ _ (packed_agree Y h)

end Elementary.Finite
