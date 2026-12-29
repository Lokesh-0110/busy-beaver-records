import Std

namespace Sep
class Space (α : Type) where
  ag : Nat → α → α → Prop
  refl : ∀ {n} (x), ag n x x
  symm : ∀ {n x y}, ag n x y → ag n y x
  trans : ∀ {n x y z}, ag n x y → ag n y z → ag n x z
  mono : ∀ {n m x y}, n ≤ m → ag m x y → ag n x y
  sep : ∀ {x y}, (∀ n, ag n x y) → x = y
  complete : ∀ f : Nat → α, (∀ n m, n ≤ m → ag n (f n) (f m)) → ∃ x, ∀ n, ag n (f n) x

export Space (ag)
variable {α β γ : Type} [Space α] [Space β] [Space γ] {n m : Nat} {x y z : α}
theorem ag_refl (x : α) : ag n x x := Space.refl _
theorem ag_symm (h : ag n x y) : ag n y x := Space.symm h
theorem ag_trans (h : ag n x y) (g : ag n y z) : ag n x z := Space.trans h g
theorem ag_mono (le : n ≤ m) (h : ag m x y) : ag n x y := Space.mono le h
theorem ag_sep (h : ∀ n, ag n x y) : x = y := Space.sep h

def IsOpen (P : α → Prop) := ∀ x, P x → ∃ n, ∀ y, ag n x y → P y
def Cont (f : α → β) := ∀ x n, ∃ m, ∀ y, ag m x y → ag n (f x) (f y)
class DenseSeq (α : Type) [Space α] where
  seq : Nat → α
  dense : ∀ x n, ∃ i, ag n x (seq i)
inductive Borel : (α → Prop) → Prop where
  | basic {P} (h : IsOpen P) : Borel P
  | neg {P} (h : Borel P) : Borel (fun x => ¬ P x)
  | ex {P : Nat → α → Prop} (h : ∀ i, Borel (P i)) : Borel (fun x => ∃ i, P i x)

def Meas (f : α → β) := ∀ ⦃P⦄, Borel P → Borel (fun x => P (f x))

instance : Space (α × β) where
  ag n x y := ag n x.1 y.1 ∧ ag n x.2 y.2
  refl x := ⟨ag_refl _,ag_refl _⟩
  symm h := ⟨ag_symm h.1,ag_symm h.2⟩
  trans h g := ⟨ag_trans h.1 g.1,ag_trans h.2 g.2⟩
  mono le h := ⟨ag_mono le h.1,ag_mono le h.2⟩
  sep h := Prod.ext (ag_sep fun n => (h n).1) (ag_sep fun n => (h n).2)
  complete f h := by
    obtain ⟨a,ha⟩ := Space.complete (fun n => (f n).1) fun n m le => (h n m le).1
    obtain ⟨b,hb⟩ := Space.complete (fun n => (f n).2) fun n m le => (h n m le).2
    exact ⟨(a,b),fun n => ⟨ha n,hb n⟩⟩

def discrete (α : Type) : Space α where
  ag _ x y := x = y
  refl _ := rfl
  symm := Eq.symm
  trans := Eq.trans
  mono _ h := h
  sep h := h 0
  complete f h := ⟨f 0, fun n => (h 0 n (Nat.zero_le _)).symm⟩

instance : Space Bool := discrete Bool

instance : Space (Nat → α) where
  ag n x y := ∀ i, i < n → ag n (x i) (y i)
  refl _ _ _ := ag_refl _
  symm h i hi := ag_symm (h i hi)
  trans h g i hi := ag_trans (h i hi) (g i hi)
  mono le h i hi := ag_mono le (h i (Nat.lt_of_lt_of_le hi le))
  sep h := by
    funext i
    exact ag_sep fun n => ag_mono (Nat.le_max_left _ _) (h (max n (i+1)) i (by omega))
  complete f h := by
    have ex (i : Nat) := Space.complete (fun n => f (n+i+1) i) (by
      intro n m le
      exact ag_mono (by omega) (h (n+i+1) (m+i+1) (by omega) i (by omega)))
    exact ⟨fun i => Classical.choose (ex i), fun n i hi =>
      ag_trans (h n (n+i+1) (by omega) i hi) (Classical.choose_spec (ex i) n)⟩
