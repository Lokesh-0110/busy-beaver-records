import Robust.Growth

/-!
# A small algebra of programs on serialised words

The code of a product is the marked first field followed by the second.
The iteration rule uses the orbit at every stage up to the stopping time.
A derivation has to provide polynomial bounds for all intermediate sizes.
-/

namespace Robust.Low

class Wire (α : Type) where
  pack : α → Word

export Wire (pack)

instance : Wire Word := ⟨id⟩
instance : Wire Nat := ⟨fun n => List.replicate n false⟩
instance : Wire Bool := ⟨fun b => [b]⟩
instance : Wire (Option Bool) := ⟨fun o => o.toList⟩
instance {α β : Type} [Wire α] [Wire β] : Wire (α × β) :=
  ⟨fun p => marked (pack p.1) (pack p.2)⟩

def size {α : Type} [Wire α] (x : α) := (pack x).length
@[simp] theorem pack_word (w : Word) : pack w = w := rfl
@[simp] theorem pack_nat (n : Nat) : pack n = List.replicate n false := rfl
@[simp] theorem pack_bit (b : Bool) : pack b = [b] := rfl
@[simp] theorem pack_pair {α β : Type} [Wire α] [Wire β] (x : α) (y : β) :
    pack (x,y) = marked (pack x) (pack y) := rfl
@[simp] theorem size_word (w : Word) : size w = w.length := rfl
@[simp] theorem size_nat (n : Nat) : size n = n := List.length_replicate
@[simp] theorem size_bit (b : Bool) : size b = 1 := rfl
@[simp] theorem size_pair {α β : Type} [Wire α] [Wire β] (x : α) (y : β) :
    size (x,y) = 2*size x + 1 + size y := marked_length _ _

def Small {α : Type} [Wire α] (n : α → Nat) : Prop :=
  ∃ p : Budget, ∀ x, n x ≤ p.eval (size x)

inductive FP (D : Lang) : {α β : Type} → [Wire α] → [Wire β] → (α → β) → Prop where
  | ident {α} [Wire α] : FP D (fun x : α => x)
  | const {α β} [Wire α] [Wire β] (y : β) : FP D (fun _ : α => y)
  | pair {α β γ} [Wire α] [Wire β] [Wire γ] {f : α → β} {g : α → γ} :
      FP D f → FP D g → FP D (fun x => (f x, g x))
  | comp {α β γ} [Wire α] [Wire β] [Wire γ] {f : β → γ} {g : α → β} :
      FP D f → FP D g → FP D (fun x => f (g x))
  | fst {α β} [Wire α] [Wire β] : FP D (@Prod.fst α β)
  | snd {α β} [Wire α] [Wire β] : FP D (@Prod.snd α β)
  | cond {α β} [Wire α] [Wire β] {p : α → Bool} {f g : α → β} :
      FP D p → FP D f → FP D g → FP D (fun x => if p x then f x else g x)
  | push (b : Bool) : FP D (fun x : Word => b :: x)
  | head : FP D (fun x : Word => x.headD false)
  | tail : FP D (fun x : Word => x.tail)
  | len : FP D (@List.length Bool)
  | empty : FP D (fun x : Word => x.isEmpty)
  | ask : FP D D
  | recode {α β γ δ} [Wire α] [Wire β] [Wire γ] [Wire δ] {f : α → β} {g : γ → δ}
      (u : γ → α) : FP D f → (∀ x, pack (u x) = pack x) →
      (∀ x, pack (f (u x)) = pack (g x)) → FP D g
  | iter {α σ} [Wire α] [Wire σ] {n : α → Nat} {s : α → Nat → σ} {step : σ → σ} :
      FP D n → FP D (fun x => s x 0) → FP D step →
      (∀ x i, i < n x → s x (i+1) = step (s x i)) →
      (∃ p : Budget, ∀ x i, i ≤ n x → size (s x i) ≤ p.eval (size x)) →
      FP D (fun x => s x (n x))

namespace FP
variable {α β : Type} [Wire α] [Wire β] {D : Lang}

theorem congr {f g : α → β} (h : FP D f) (e : ∀ x, f x = g x) : FP D g := (funext e) ▸ h

theorem wire : FP D (@pack α _) :=
  .recode (fun x => x) .ident (fun _ => rfl) (fun _ => rfl)

theorem bnot : FP D Bool.not :=
  (FP.cond (p := id) .ident (.const false) (.const true)).congr (by intro x; cases x <;> rfl)

theorem cons : FP D (fun x : Bool × Word => x.1 :: x.2) :=
  (FP.cond (FP.fst (D := D) (β := Word)) ((FP.push true).comp .snd)
    ((FP.push false).comp .snd)).congr (by rintro ⟨b,t⟩; cases b <;> rfl)

end FP
end Robust.Low
