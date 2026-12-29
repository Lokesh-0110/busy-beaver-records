import Robust.Width
import Robust.Stack
import Robust.Diagonal
import Robust.Degrees

namespace Robust
abbrev Selector := Word → Word → Bool × Bool
abbrev Cert := Word → Nat → Option Bool
abbrev Trial := Nat → Word → Nat → Option Bool
def bitUnion (A B : Lang) : Lang := fun w => A w || B w
def nilLang : Lang := fun _ => false
structure Library where
  strategy : Nat → Strategy
  exponent : Nat → Nat
  test : Lang → Trial

def Library.run (L : Library) (e : Nat) (O : Lang) (w : Word) :=
  runS (L.strategy e) O w (clock (L.exponent e) w)

def partialPlay (S : Strategy) (O : Word → Option Bool) (x h : Word) : Nat → Option Bool
  | 0 => some false
  | k+1 =>
    let p := S x h
    if p.1 then some (p.2.headD false) else
      match O p.2 with
      | none => none
      | some b => partialPlay S O x (b :: h) k

/-- The input is read-only. Each successful continuation increments
the iteration number. The state has a separate growth restriction. -/
def loopRun {α σ β : Type} (step : α × Nat × σ → Bool × β × σ) (out : α × σ → β)
    (a : α) (i : Nat) (s : σ) : Nat → β
  | 0 => out (a,s)
  | k+1 =>
    let p := step (a,i,s)
    if p.1 then p.2.1 else loopRun step out a (i+1) p.2.2 k

/-- Input/output types have their ordinary encodings. Natural numbers
used as counters, loop bounds and simulation budgets are unary. -/
inductive Fast (L : Library) (D : Lang) : {α β : Type} → [Data α] → [Data β] → (α → β) → Prop where
  | ident {α} [Data α] : Fast L D (fun x : α => x)
  | const {α β} [Data α] [Data β] (b : β) : Fast L D (fun _ : α => b)
  | fst {α β} [Data α] [Data β] : Fast L D (@Prod.fst α β)
  | snd {α β} [Data α] [Data β] : Fast L D (@Prod.snd α β)
  | pair {α β γ} [Data α] [Data β] [Data γ] {f : α → β} {g : α → γ} : Fast L D f → Fast L D g → Fast L D (fun x => (f x, g x))
  | comp {α β γ} [Data α] [Data β] [Data γ] {f : β → γ} {g : α → β} : Fast L D f → Fast L D g → Fast L D (fun x => f (g x))
  | cond {α β} [Data α] [Data β] {p : α → Bool} {f g : α → β} : Fast L D p → Fast L D f → Fast L D g →
      Fast L D (fun x => if p x then f x else g x)
  | wordCase {α β} [Data α] [Data β] {p : α → Word} {f : α → β} {g : α × Bool × Word → β} :
      Fast L D p → Fast L D f → Fast L D g →
      Fast L D (fun x => match p x with | [] => f x | b :: w => g (x,b,w))
  | optCase {α β} [Data α] [Data β] {p : α → Option Bool} {f : α → β} {g : α × Bool → β} :
      Fast L D p → Fast L D f → Fast L D g →
      Fast L D (fun x => match p x with | none => f x | some b => g (x,b))
  | someB : Fast L D (@some Bool)
  | add : Fast L D (fun p : Nat × Nat => p.1 + p.2)
  | pad : Fast L D (fun n : Nat => List.replicate n false)
  | le : Fast L D (fun p : Nat × Nat => decide (p.1 ≤ p.2))
  | eqN : Fast L D (fun p : Nat × Nat => decide (p.1 = p.2))
  | div4 : Fast L D (fun n : Nat => n / 4)
  | mod4 : Fast L D (fun n : Nat => n % 4)
  | lg : Fast L D Nat.log2
  | pow (k : Nat) : Fast L D (clock k)
  | len : Fast L D (@List.length Bool)
  | cons : Fast L D (fun p : Bool × Word => p.1 :: p.2)
  | eqW : Fast L D (fun p : Word × Word => decide (p.1 = p.2))
  | enc (n : Nat) : Fast L D (fun p : Word × Word => encode p.1 p.2 n)
  | leftW : Fast L D left
  | rightW : Fast L D right
  | finite (F : Lang) (n : Nat) (h : ∀ w : Word, n ≤ w.length → F w = false) : Fast L D F
  | ask : Fast L D D
  | next (e : Nat) : Fast L D (fun x : Word × Word => L.strategy e x.1 x.2)
  | stack (e : Nat) {A : Lang} : Fast L D A → Fast L D (fun p : Word × Nat => Stack.run e A p.1 p.2)
  | universal {A : Lang} : Fast L D A → Fast L D (fun p : Nat × Word × Nat => L.test A p.1 p.2.1 p.2.2)
  | wordAt : Fast L D (fun p : Nat × Nat => (words p.1).getD p.2 [])
  | wordCount : Fast L D (fun n : Nat => (words n).length)
  | pred : Fast L D Nat.pred
  | loop {α σ β} [Data α] [Data σ] [Data β] {step : α × Nat × σ → Bool × β × σ}
      {out : α × σ → β} {start : α → σ} {n : α → Nat} :
      Fast L D step → Fast L D out → Fast L D start → Fast L D n →
      (∀ a i s, (step (a,i,s)).1 = false →
        Data.width (step (a,i,s)).2.2 ≤ Data.width s + i + 4) →
      Fast L D (fun a => loopRun step out a 0 (start a) (n a))

def PRed (L : Library) (X D : Lang) := Fast L D X
def TRed (L : Library) (X D : Lang) := ∃ c : Cert,
    Fast L D (fun p : Word × Nat => c p.1 p.2) ∧
    (∀ w t b, c w t = some b → b = X w) ∧
    (∀ w t n b, t ≤ n → c w t = some b → c w n = some b) ∧
    (∀ w, ∃ t, ∀ u, t ≤ u → c w u = some (X w))

structure Adequate (L : Library) : Prop where
  complete : ∀ {D X : Lang}, Fast L D X → ∃ e, X = L.run e D
  sound : ∀ D e w t b, L.test D e w t = some b → b = L.run e D w
  eventual : ∀ D e w, ∃ t, ∀ n, t ≤ n → L.test D e w n = some (L.run e D w)

variable {L : Library} {D E : Lang}

theorem Fast.change {α β : Type} [Data α] [Data β] {f : α → β} (hf : Fast L D f) (h : Fast L E D) : Fast L E f := by
  induction hf with
  | ask => exact h
  | pair _ _ h₁ h₂ => exact .pair h₁ h₂
  | comp _ _ h₁ h₂ => exact .comp h₁ h₂
  | cond _ _ _ h₁ h₂ h₃ => exact .cond h₁ h₂ h₃
  | wordCase _ _ _ h₁ h₂ h₃ => exact .wordCase h₁ h₂ h₃
  | optCase _ _ _ h₁ h₂ h₃ => exact .optCase h₁ h₂ h₃
  | stack e _ ih => exact .stack e ih
  | universal _ ih => exact .universal ih
  | wordAt => exact .wordAt
  | wordCount => exact .wordCount
  | loop _ _ _ _ h a b c d => exact .loop a b c d h
  | finite F n hf => exact .finite F n hf
  | next e => exact .next e
  | someB => exact .someB
  | lg => exact .lg
  | pow k => exact .pow k
  | pred => exact .pred
  | len => exact .len
  | leftW => exact .leftW
  | rightW => exact .rightW
  | pad => exact .pad
  | _ => constructor

theorem fast_left (A B : Lang) : Fast L (sumL A B) A :=
  Fast.ask.comp (Fast.cons.comp (.pair (.const false) .ident))

theorem fast_right (A B : Lang) : Fast L (sumL A B) B :=
  Fast.ask.comp (Fast.cons.comp (.pair (.const true) .ident))

end Robust
