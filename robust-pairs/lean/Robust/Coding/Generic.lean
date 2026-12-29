import Robust.Coding.Base

/-!
# Baire avoidance for languages

A prefix of length n fixes the answers to every word shorter than n.
The countable cylinder lemma applies by using one coordinate per word length.
-/

namespace Robust.Coding

theorem Box.self (n : Nat) (G : Lang) : Box n G G := fun _ _ => rfl

theorem Box.shrink {n m : Nat} {G U : Lang} (h : Box m G U) (le : n ≤ m) : Box n G U :=
  fun w hw => h w (Nat.lt_of_lt_of_le hw le)

theorem Box.chain {n m : Nat} {G U V : Lang} (h : Box n G U) (k : Box m U V) (le : n ≤ m) :
    Box n G V :=
  fun w hw => (k.shrink le w hw).trans (h w hw)

def Thin (P : Lang → Prop) := ∀ n G, ∃ m U, n ≤ m ∧ Box n G U ∧ ∀ V, Box m U V → ¬ P V

def DenseAt (P : Lang → Prop) (n : Nat) (G : Lang) : Prop :=
  ∀ m U, n ≤ m → Box n G U → ∃ V, Box m U V ∧ P V

theorem thin_of_no_dense {P : Lang → Prop} (h : ∀ n G, DenseAt P n G → False) : Thin P := by
  intro n G
  apply Classical.byContradiction
  intro no
  apply h n G
  intro m U hm hu
  exact Classical.byContradiction fun miss =>
    no ⟨m, U, hm, hu, fun V hv hp => miss ⟨V, hv, hp⟩⟩

theorem avoid (P : Nat → Lang → Prop) (thin : ∀ i, Thin (P i)) : ∃ G, ∀ i, ¬ P i G := by
  apply Classical.byContradiction
  intro no
  let diag (s : Nat → Lang) : Lang := fun w => s w.length w
  -- Take closures so that exclusion has a finite witness.
  let closed (i : Nat) (s : Nat → Lang) := ∀ m, ∃ V, Box m (diag s) V ∧ P i V
  have cover (s : Nat → Lang) : ∃ i, closed i s := by
    apply Classical.byContradiction
    intro miss
    exact no ⟨diag s, fun i hi => miss ⟨i, fun m => ⟨_, Box.self m _, hi⟩⟩⟩
  have bad : ∀ i s, ¬ closed i s → ∃ n, ∀ t : Nat → Lang,
      (∀ j, j < n → t j = s j) → ¬ closed i t := by
    intro i s fail
    obtain ⟨n,hn⟩ := Classical.not_forall.mp fail
    refine ⟨n, ?_⟩
    intro t ht ok
    obtain ⟨V,hv,hp⟩ := ok n
    exact hn ⟨V, fun w hw => (hv w hw).trans (congrFun (ht w.length hw) w), hp⟩
  obtain ⟨i,n,s,full⟩ := cylinder (α := fun _ => Lang) closed cover bad
  obtain ⟨m,U,_,hu,excluded⟩ := thin i n (diag s)
  let t : Nat → Lang := fun j => if j < n then s j else U
  have eq : diag t = U := by
    funext w
    by_cases hw : w.length < n
    · exact (congrFun (show t w.length = s w.length from if_pos hw) w).trans (hu w hw).symm
    · exact congrFun (show t w.length = U from if_neg hw) w
  obtain ⟨V,hv,hp⟩ := full t (fun _ h => if_pos h) m
  rw [eq] at hv
  exact excluded V hv hp

end Robust.Coding
