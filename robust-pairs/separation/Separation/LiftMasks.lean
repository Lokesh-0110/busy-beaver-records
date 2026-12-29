import Separation.Base
import Separation.LiftPrimitives

/-!
# Independent columns and countably many guesses

We avoid a compact projection argument by working with finitely many possible
prefixes of a masked array. The array outside a prescribed prefix is zero off
the column being protected. Each possible prefix gets a fresh diagonal bit on
that column. Continuity makes all the disagreements persist simultaneously.
-/
namespace Sep

def column (a : Codec) (r : Real) (i : Nat) : Real := fun j => r (a.pair i j)

def mask (a : Codec) (r y : Real) : Real := fun n => r n && y (a.fst n)

structure ArrayOps (M : Model) (a : Codec) : Prop where
  col : ∀ (r : Real) i, M.le (column a r i) r
  mask : ∀ r y, M.le (Sep.mask a r y) (join r y)

namespace Lifting

variable {a : Codec} {P E : Model}

/-- A cylinder excluding one proposed recovery map for every mask omitting i. -/
private theorem diagonal (a : Codec) (i : Nat) (f : Real → Real) (hf : Cont f)
    (r : Real) (n : Nat) :
    ∃ t m, ag n r t ∧ ∀ u, ag m t u → ∀ y, y i = false →
      f (mask a u y) ≠ column a u i := by
  obtain ⟨k,b,hb⟩ := finitePrefixes n
  let c : Nat → Real := fun j l => if l < n then b j l else false
  let t : Real := fun l => if l < n then r l else
    if a.fst l = i then !(f (c (a.snd l - n)) (a.snd l)) else false
  have hc (j : Nat) := hf (c j) (n+j+1)
  obtain ⟨m₁,h₁⟩ := finiteBound k (fun j => Classical.choose (hc j))
  obtain ⟨m₂,h₂⟩ := finiteBound k (fun j => a.pair i (n+j))
  refine ⟨t, max m₁ m₂, fun l hl => ?_, ?_⟩
  · change r l = t l
    simp [t,hl]
  intro u hu y hy eq
  obtain ⟨j,hj,h⟩ := hb (mask a t y)
  have em : c j = mask a t y := by
    funext l
    by_cases hl : l < n
    · exact (if_pos hl).trans (h l hl)
    · by_cases e : a.fst l = i <;> simp [c,hl,mask,t,e,hy]
  have ha : ag (Classical.choose (hc j)) (c j) (mask a u y) := by
    have := h₁ j hj
    conv => arg 2; rw [em]
    intro l hl
    have htu : t l = u l := hu l (by omega)
    change (t l && y (a.fst l)) = (u l && y (a.fst l))
    rw [htu]
  have hbit : f (c j) (n+j) = f (mask a u y) (n+j) :=
    Classical.choose_spec (hc j) _ ha (n+j) (by omega)
  have := h₂ j hj
  have ht : t (a.pair i (n+j)) = u (a.pair i (n+j)) := hu _ (by omega)
  have hn : ¬ a.pair i (n+j) < n := by have := a.small i (n+j); omega
  rw [eq] at hbit
  change f (c j) (n+j) = u (a.pair i (n+j)) at hbit
  rw [← ht] at hbit
  have hjn : n+j-n=j := by omega
  simp [t,hn,a.left,a.right,hjn] at hbit

private theorem genericDiagonal (a : Codec) (i : Nat) (f : Real → Real) (hf : Cont f) :
    Generic (fun u => ∀ y, y i = false → f (mask a u y) ≠ column a u i) := by
  let D (t : Real) := ∃ m, ∀ u, ag m t u → ∀ y, y i = false →
      f (mask a u y) ≠ column a u i
  refine ⟨fun _ => D, fun _ => ⟨?_, ?_⟩, ?_⟩
  · rintro x ⟨m,h⟩
    exact ⟨m, fun _ he => ⟨m,fun _ hk => h _ (ag_trans he hk)⟩⟩
  · intro x n
    obtain ⟨t,m,ht,h⟩ := diagonal a i f hf x n
    exact ⟨t,ht,m,h⟩
  · intro u h
    obtain ⟨m,hm⟩ := h 0
    exact hm _ (ag_refl _)

theorem independent (p : ArrayOps P a) :
    ∃ r, ∀ y i, P.le (column a r i) (mask a r y) ↔ y i = true := by
  have g := Generic.all fun i => Generic.all fun e =>
    genericDiagonal a i (P.run e) (P.cont e)
  obtain ⟨r, _, h⟩ := (g.atBall (fun _ => false) 0).exists
  refine ⟨r, fun y i => ⟨?_,?_⟩⟩
  · rintro ⟨e,he⟩
    cases hy : y i with
    | true => rfl
    | false => exact False.elim (h i e y hy he)
  · intro hy
    have eq : column a (mask a r y) i = column a r i := by
      funext j
      simp [column,mask,a.left,hy]
    exact eq ▸ p.col (mask a r y) i

end Lifting
end Sep
