import Robust.ClassicDegrees

/-!
# Elementary bounds and bounded iteration

The word algebra and wire representations are those of Robust.Low.
Elementary bounds allow exponentiation on top of the polynomial
operations. An iteration must bound every intermediate configuration.
-/
namespace Robust.Low

inductive EB where
  | arg
  | fixed (c : Nat)
  | add (p q : EB)
  | mul (p q : EB)
  | pow (p : EB) (k : Nat)
  | exp (p : EB)
  deriving Repr

namespace EB

def eval : EB → Nat → Nat
  | .arg, n => n
  | .fixed c, _ => c
  | .add p q, n => p.eval n + q.eval n
  | .mul p q, n => p.eval n * q.eval n
  | .pow p k, n => (p.eval n)^k
  | .exp p, n => 2 ^ p.eval n

theorem mono (p : EB) {n m : Nat} (h : n ≤ m) : p.eval n ≤ p.eval m := by
  induction p with
  | arg => exact h
  | fixed c => exact Nat.le_refl c
  | add _ _ h₁ h₂ => exact Nat.add_le_add h₁ h₂
  | mul _ _ h₁ h₂ => exact Nat.mul_le_mul h₁ h₂
  | pow _ k ih => exact Nat.pow_le_pow_left ih k
  | exp _ ih => exact Nat.pow_le_pow_right (by decide) ih

def comp : EB → EB → EB
  | .arg, q => q
  | .fixed c, _ => .fixed c
  | .add a b, q => .add (a.comp q) (b.comp q)
  | .mul a b, q => .mul (a.comp q) (b.comp q)
  | .pow a k, q => .pow (a.comp q) k
  | .exp p, q => .exp (p.comp q)

@[simp] theorem eval_comp (p q : EB) (n : Nat) :
    (p.comp q).eval n = p.eval (q.eval n) := by
  induction p <;> simp [comp, eval, *]

def ofBudget : Budget → EB
  | .arg => .arg
  | .fixed c => .fixed c
  | .add p q => .add (ofBudget p) (ofBudget q)
  | .mul p q => .mul (ofBudget p) (ofBudget q)
  | .pow p k => .pow (ofBudget p) k

@[simp] theorem eval_ofBudget (p : Budget) (n : Nat) :
    (ofBudget p).eval n = p.eval n := by
  induction p <;> simp [ofBudget, eval, Budget.eval, *]

end EB

inductive EF (D : Lang) : {α β : Type} → [Wire α] → [Wire β] → (α → β) → Prop where
  | ident {α} [Wire α] : EF D (fun x : α => x)
  | const {α β} [Wire α] [Wire β] (y : β) : EF D (fun _ : α => y)
  | pair {α β γ} [Wire α] [Wire β] [Wire γ] {f : α → β} {g : α → γ} :
      EF D f → EF D g → EF D (fun x => (f x, g x))
  | comp {α β γ} [Wire α] [Wire β] [Wire γ] {f : β → γ} {g : α → β} :
      EF D f → EF D g → EF D (fun x => f (g x))
  | fst {α β} [Wire α] [Wire β] : EF D (@Prod.fst α β)
  | snd {α β} [Wire α] [Wire β] : EF D (@Prod.snd α β)
  | cond {α β} [Wire α] [Wire β] {p : α → Bool} {f g : α → β} :
      EF D p → EF D f → EF D g → EF D (fun x => if p x then f x else g x)
  | push (b : Bool) : EF D (fun x : Word => b :: x)
  | head : EF D (fun x : Word => x.headD false)
  | tail : EF D (fun x : Word => x.tail)
  | len : EF D (@List.length Bool)
  | empty : EF D (fun x : Word => x.isEmpty)
  | ask : EF D D
  | recode {α β γ δ} [Wire α] [Wire β] [Wire γ] [Wire δ] {f : α → β} {g : γ → δ}
      (u : γ → α) : EF D f → (∀ x, pack (u x) = pack x) →
      (∀ x, pack (f (u x)) = pack (g x)) → EF D g
  | iter {α σ} [Wire α] [Wire σ] {n : α → Nat} {s : α → Nat → σ} {step : σ → σ} :
      EF D n → EF D (fun x => s x 0) → EF D step →
      (∀ x i, i < n x → s x (i+1) = step (s x i)) →
      (∃ p : EB, ∀ x i, i ≤ n x → size (s x i) ≤ p.eval (size x)) →
      EF D (fun x => s x (n x))

namespace EF
variable {α β : Type} [Wire α] [Wire β] {D : Lang}

theorem congr {f g : α → β} (h : EF D f) (e : ∀ x, f x = g x) : EF D g := (funext e) ▸ h

theorem wire : EF D (@pack α _) :=
  .recode (fun x => x) .ident (fun _ => rfl) (fun _ => rfl)

theorem bnot : EF D Bool.not :=
  (EF.cond (p := id) .ident (.const false) (.const true)).congr (by intro x; cases x <;> rfl)

theorem cons : EF D (fun x : Bool × Word => x.1 :: x.2) :=
  (EF.cond (EF.fst (D := D) (β := Word)) ((EF.push true).comp .snd)
    ((EF.push false).comp .snd)).congr (by rintro ⟨b,t⟩; cases b <;> rfl)

end EF

variable {α β : Type} [Wire α] [Wire β] {D A : Lang} {f : α → β}

theorem FP.ef (h : FP D f) : EF D f := by
  induction h with
  | ident => exact .ident
  | const b => exact .const b
  | pair _ _ i j => exact .pair i j
  | comp _ _ i j => exact .comp i j
  | fst => exact .fst
  | snd => exact .snd
  | cond _ _ _ i j k => exact .cond i j k
  | push b => exact .push b
  | head => exact .head
  | tail => exact .tail
  | len => exact .len
  | empty => exact .empty
  | ask => exact .ask
  | recode u _ a b i => exact .recode u i a b
  | iter _ _ _ step bound i j k =>
    obtain ⟨p,hp⟩ := bound
    exact .iter i j k step ⟨EB.ofBudget p,by simpa using hp⟩

theorem EF.subst (h : EF D f) (g : EF A D) : EF A f := by
  induction h with
  | ident => exact .ident
  | const b => exact .const b
  | pair _ _ i j => exact .pair i j
  | comp _ _ i j => exact .comp i j
  | fst => exact .fst
  | snd => exact .snd
  | cond _ _ _ i j k => exact .cond i j k
  | push b => exact .push b
  | head => exact .head
  | tail => exact .tail
  | len => exact .len
  | empty => exact .empty
  | ask => exact g
  | recode u _ a b i => exact .recode u i a b
  | iter _ _ _ step bound i j k => exact .iter i j k step bound

end Robust.Low
