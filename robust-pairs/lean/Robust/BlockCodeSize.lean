import Robust.Feasible

/-!
# Polynomial space occupied by encoded results

This bound also controls the input of the next command in a composition.
The concrete time bound is proved separately by compiling to stack blocks.
-/
namespace Robust.Low

variable {D : Lang} {α β : Type} [Wire α] [Wire β] {f : α → β}

theorem FP.small (h : FP D f) : Small (fun x => size (f x)) := by
  induction h with
  | ident => exact ⟨.arg, fun _ => Nat.le_refl _⟩
  | const y => exact ⟨.fixed (size y), fun _ => Nat.le_refl _⟩
  | pair _ _ ih jh =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := jh
    refine ⟨.add (.add (.mul (.fixed 2) p) (.fixed 1)) q, fun x => ?_⟩
    have hx := hp x
    have hy := hq x
    dsimp only at hx hy ⊢
    simp only [size_pair, Budget.eval]
    omega
  | comp _ _ ih jh =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := jh
    refine ⟨p.comp q, fun x => ?_⟩
    rw [Budget.eval_comp]
    exact Nat.le_trans (hp _) (p.mono (hq x))
  | fst | snd =>
    refine ⟨.arg, ?_⟩
    rintro ⟨x,y⟩
    simp only [size_pair, Budget.eval]
    omega
  | cond _ _ _ _ ih jh =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := jh
    refine ⟨.add p q, fun x => ?_⟩
    have hx := hp x
    have hy := hq x
    dsimp only at hx hy ⊢
    rw [Budget.eval]
    split <;> omega
  | push b => exact ⟨.add .arg (.fixed 1), fun _ => Nat.le_refl _⟩
  | head | empty | ask => exact ⟨.fixed 1, fun _ => Nat.le_refl _⟩
  | tail => exact ⟨.arg, fun x => by simp [Budget.eval]⟩
  | len => exact ⟨.arg, fun x => Nat.le_of_eq (size_nat _)⟩
  | recode u _ hui huo ih =>
    obtain ⟨p,hp⟩ := ih
    refine ⟨p, fun x => ?_⟩
    have hx := hp (u x)
    dsimp only [size] at hx ⊢
    rw [hui,huo] at hx
    exact hx
  | iter _ _ _ _ bound _ _ _ =>
    obtain ⟨p,hp⟩ := bound
    exact ⟨p, fun x => hp x _ (Nat.le_refl _)⟩

end Robust.Low
