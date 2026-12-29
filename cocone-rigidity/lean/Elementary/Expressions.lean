module
public import Elementary.Program

/-! # A compositional calculus for the elementary oracle language
Each witness is one finite program uniform in every argument of the context.
-/
@[expose] public section
open OAI.TuringRigidity
namespace Elementary

structure Ctx (α : Type) where
  oracle : α → Oracle
  idx : α → ℕ

def root : Ctx (Oracle × ℕ) := ⟨Prod.fst, Prod.snd⟩

variable {α β : Type}
def N (c : Ctx α) (f : α → ℕ) : Prop :=
  ∃ t : Prog, ∀ x, t.eval (c.oracle x) (c.idx x) = f x

def B (c : Ctx α) (f : α → Bool) : Prop := N c (fun x => (f x).toNat)
open scoped Classical in
def EP (c : Ctx α) (p : α → Prop) : Prop := N c (fun x => if p x then 1 else 0)

def Ctx.arg (c : Ctx α) : Ctx (α × ℕ) :=
  ⟨fun z => c.oracle z.1, fun z => Nat.pair (c.idx z.1) z.2⟩
def O (c : Ctx α) (X : α → Oracle) : Prop := B c.arg (fun z => X z.1 z.2)

def Ctx.extend (c : Ctx α) {V : α → Type} (enc : ∀ x, V x → ℕ) : Ctx (Σ x, V x) :=
  ⟨fun z => c.oracle z.1, fun z => Nat.pair (c.idx z.1) (enc z.1 z.2)⟩
def Ctx.fin (c : Ctx α) (n : α → ℕ) := c.extend (V := fun x => Fin (n x)) (fun _ j => j.val)

variable {c : Ctx α} {d : Ctx β} {u v w : α → ℕ} {f g : α → Bool}
  {p q : α → Prop} {X Y : α → Oracle}

theorem N.idx (c : Ctx α) : N c c.idx := ⟨.input, fun _ => rfl⟩
theorem N.const (c : Ctx α) (k : ℕ) : N c (fun _ => k) := ⟨.num k,fun _ => rfl⟩
theorem N.congr (h : N c u) (e : ∀ x, u x = v x) : N c v := funext e ▸ h
theorem B.congr (h : B c f) (e : ∀ x, f x = g x) : B c g := funext e ▸ h
theorem EP.congr (h : EP c p) (e : ∀ x, p x ↔ q x) : EP c q :=
  (funext fun x => propext (e x)) ▸ h
theorem O.congr (h : O c X) (e : ∀ x, X x = Y x) : O c Y := funext e ▸ h

theorem N.bin (h : N c u) (k : N c v) (i : ℕ) : N c (fun x => op i (u x) (v x)) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  exact ⟨.bin i a b,fun x => by rw [Prog.eval,ha,hb]⟩

theorem N.add (h : N c u) (k : N c v) : N c (fun x => u x + v x) := h.bin k 0
theorem N.mul (h : N c u) (k : N c v) : N c (fun x => u x * v x) := h.bin k 1
theorem N.sub (h : N c u) (k : N c v) : N c (fun x => u x - v x) := h.bin k 2
theorem N.div (h : N c u) (k : N c v) : N c (fun x => u x / v x) := h.bin k 3
theorem N.mod (h : N c u) (k : N c v) : N c (fun x => u x % v x) := h.bin k 4
theorem N.pow2 (h : N c u) : N c (fun x => 2 ^ u x) := h.bin h 5
theorem N.pair (h : N c u) (k : N c v) : N c (fun x => Nat.pair (u x) (v x)) := h.bin k 6
theorem N.left (h : N c u) : N c (fun x => (u x).unpair.1) := h.bin h 7
theorem N.right (h : N c u) : N c (fun x => (u x).unpair.2) := h.bin h 8
theorem N.eq (h : N c u) (k : N c v) : EP c (fun x => u x = v x) :=
  (h.bin k 9).congr (by intro x; simp [op,Bool.toNat])
theorem N.lt (h : N c u) (k : N c v) : EP c (fun x => u x < v x) :=
  (h.bin k 10).congr (by intro x; simp [op,Bool.toNat])
theorem N.bit (h : N c u) (k : N c v) : B c (fun x => (u x).testBit (v x)) := h.bin k 11
theorem N.ask (h : N c u) : B c (fun x => c.oracle x (u x)) := by
  obtain ⟨a,ha⟩ := h
  exact ⟨.ask a, fun x => by rw [Prog.eval,ha]⟩

theorem N.clock (h : N c u) (k : Clock) : N c (fun x => k.val (u x)) := by
  induction k with
  | input => exact h
  | num n => exact N.const _ _
  | add a b ha hb => exact ha.add hb
  | mul a b ha hb => exact ha.mul hb
  | exp a ha => exact ha.pow2

theorem B.num (h : B c f) : N c (fun x => (f x).toNat) := h
theorem B.const (c : Ctx α) (b : Bool) : B c (fun _ => b) := N.const _ _
theorem B.eq (h : B c f) (k : B c g) : EP c (fun x => f x = g x) :=
  (h.num.eq k.num).congr (by intro x; cases f x <;> cases g x <;> decide)
theorem B.isTrue (h : B c f) : EP c (fun x => f x = true) := h.eq (B.const _ _)
theorem B.isFalse (h : B c f) : EP c (fun x => f x = false) := h.eq (B.const _ _)

open scoped Classical in
theorem EP.num (h : EP c p) : N c (fun x => if p x then 1 else 0) := h
theorem EP.bool (h : EP c p) (e : ∀ x, f x = true ↔ p x) : B c f := by
  refine h.num.congr ?_
  intro x
  rw [← e x]
  cases f x <;> simp

theorem EP.not (h : EP c p) : EP c (fun x => ¬p x) :=
  ((N.const c 1).sub h.num).congr (by intro x; by_cases e : p x <;> simp [e])
theorem EP.and (h : EP c p) (k : EP c q) : EP c (fun x => p x ∧ q x) :=
  (h.num.mul k.num).congr (by intro x; split_ifs <;> first | decide | tauto)
theorem EP.or (h : EP c p) (k : EP c q) : EP c (fun x => p x ∨ q x) :=
  (h.not.and k.not).not.congr (by intro x; tauto)
theorem EP.iff (h : EP c p) (k : EP c q) : EP c (fun x => p x ↔ q x) :=
  ((h.and k).or (h.not.and k.not)).congr (by intro x; tauto)
theorem N.le (h : N c u) (k : N c v) : EP c (fun x => u x ≤ v x) :=
  (k.lt h).not.congr (by intro x; simp)
theorem EP.ite (h : EP c p) [∀ x, Decidable (p x)] (hu : N c u) (hv : N c v) :
    N c (fun x => if p x then u x else v x) :=
  ((h.num.mul hu).add (h.not.num.mul hv)).congr (by intro x; by_cases e : p x <;> simp [e])
theorem EP.bite (h : EP c p) [∀ x, Decidable (p x)] (hf : B c f) (hg : B c g) :
    B c (fun x => if p x then f x else g x) :=
  (h.ite hf.num hg.num).congr (by intro x; by_cases e : p x <;> simp [e])

theorem N.reindex (h : N c u) (π : β → α)
    (hx : ∀ z, d.oracle z = c.oracle (π z)) (hi : N d (fun z => c.idx (π z))) :
    N d (fun z => u (π z)) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := hi
  refine ⟨.call a (.ask (.bin 8 .input .input)) b, fun z => ?_⟩
  simp only [Prog.eval, hb]
  rw [← ha (π z)]
  congr 2
  funext j
  simp [op,hx]

theorem N.fst (c : Ctx α) : N c.arg (fun z => c.idx z.1) :=
  (N.idx c.arg).left.congr (by intro z; simp [Ctx.arg])
theorem N.snd (c : Ctx α) : N c.arg Prod.snd :=
  (N.idx c.arg).right.congr (by intro z; simp [Ctx.arg])
theorem N.up (h : N c u) : N c.arg (fun z => u z.1) :=
  h.reindex Prod.fst (fun _ => rfl) (N.fst c)
theorem B.up (h : B c f) : B c.arg (fun z => f z.1) := h.num.up

theorem O.reindex (h : O c X) (π : β → α)
    (hx : ∀ z, d.oracle z = c.oracle (π z)) (hi : N d (fun z => c.idx (π z))) :
    O d (fun z => X (π z)) :=
  (show B c.arg (fun z => X z.1 z.2) from h).num.reindex (fun z : β × ℕ => (π z.1,z.2))
    (fun z => hx z.1) (hi.up.pair (N.snd d))

theorem O.up (h : O c X) : O c.arg (fun z => X z.1) :=
  h.reindex Prod.fst (fun _ => rfl) (N.fst c)
theorem O.read (h : O c X) (hi : N c u) : B c (fun z => X z (u z)) :=
  (show B c.arg (fun z => X z.1 z.2) from h).num.reindex (fun z => (z,u z))
    (fun _ => rfl) ((N.idx c).pair hi)
theorem O.base (c : Ctx α) : O c c.oracle := (N.snd c).ask

theorem EFun.evalAt {F : Oracle → Oracle} (h : EFun F) (hx : O c X) (hi : N c u) :
    B c (fun z => F (X z) (u z)) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,hb⟩ := hx
  obtain ⟨d,hd⟩ := hi
  refine ⟨.bin 9 (.call a b d) (.num 1), fun z => ?_⟩
  have he : (fun j => decide (b.eval (c.oracle z) (Nat.pair (c.idx z) j) = 1)) = X z := by
    funext j
    have e : b.eval (c.oracle z) (Nat.pair (c.idx z) j) = (X z j).toNat := hb (z,j)
    simp [e]
  simp only [Prog.eval,hd,he]
  rfl

theorem O.apply {F : Oracle → Oracle} (h : EFun F) (hx : O c X) :
    O c (fun z => F (X z)) := h.evalAt hx.up (N.snd c)
theorem O.join (h : O c X) (k : O c Y) :
    O c (fun z => TT.ojoin (X z) (Y z)) := by
  have i := N.snd c
  have a := i.div (N.const _ 2)
  exact ((i.mod (N.const _ 2)).eq (N.const _ 0)).bite (h.up.read a) (k.up.read a)
theorem O.evens (h : O c X) : O c (fun z => TT.evens (X z)) :=
  h.up.read ((N.const _ 2).mul (N.snd c))
theorem O.odds (h : O c X) : O c (fun z => TT.odds (X z)) :=
  h.up.read (((N.const _ 2).mul (N.snd c)).add (N.const _ 1))

theorem ef_of_B {F : Oracle → Oracle} (h : B root (fun z => F z.1 z.2)) : EFun F := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a,?_⟩
  funext X i
  have e : a.eval X i = (F X i).toNat := ha (X,i)
  simp [Prog.output,e]

variable {V : α → Type} {enc : ∀ a, V a → ℕ}
theorem N.prev (c : Ctx α) (enc : ∀ a, V a → ℕ) : N (c.extend enc) (fun z => c.idx z.1) :=
  (N.idx (c.extend enc)).left.congr (by intro z; simp [Ctx.extend])
theorem N.bound (c : Ctx α) (enc : ∀ a, V a → ℕ) : N (c.extend enc) (fun z => enc z.1 z.2) :=
  (N.idx (c.extend enc)).right.congr (by intro z; simp [Ctx.extend])
theorem N.weaken (h : N c u) : N (c.extend enc) (fun z => u z.1) :=
  h.reindex Sigma.fst (fun _ => rfl) (N.prev _ _)
theorem B.weaken (h : B c f) : B (c.extend enc) (fun z => f z.1) := h.num.weaken
theorem O.weaken (h : O c X) : O (c.extend enc) (fun z => X z.1) :=
  h.reindex Sigma.fst (fun _ => rfl) (N.prev _ _)
theorem EP.weaken (h : EP c p) : EP (c.extend enc) (fun z => p z.1) := h.num.weaken
theorem N.finVal (c : Ctx α) (n : α → ℕ) : N (c.fin n) (fun z => z.2.val) :=
  N.bound c (V := fun x => Fin (n x)) (fun _ j => j.val)

theorem N.sum {n : α → ℕ} {f : ∀ x, Fin (n x) → ℕ}
    (hn : N c n) (h : N (c.fin n) (fun z => f z.1 z.2)) :
    N c (fun x => ∑ j, f x j) := by
  obtain ⟨a,ha⟩ := hn
  obtain ⟨b,hb⟩ := h
  refine ⟨.sum a b, fun x => ?_⟩
  rw [Prog.eval,ha]
  exact Finset.sum_congr rfl fun j _ => hb ⟨x,j⟩

theorem EP.exFin {n : α → ℕ} {p : ∀ x, Fin (n x) → Prop}
    (hn : N c n) (h : EP (c.fin n) (fun z => p z.1 z.2)) :
    EP c (fun x => ∃ j, p x j) := by
  classical
  have hs := N.sum (f := fun x j => if p x j then 1 else 0) hn h.num
  refine (hs.eq (N.const c 0)).not.congr ?_
  intro x
  simp

theorem EP.allFin {n : α → ℕ} {p : ∀ x, Fin (n x) → Prop}
    (hn : N c n) (h : EP (c.fin n) (fun z => p z.1 z.2)) :
    EP c (fun x => ∀ j, p x j) :=
  (EP.exFin (p := fun x j => ¬p x j) hn h.not).not.congr (by intro x; simp)

theorem EP.fixedAll {ι : Type} [Finite ι] {q : α → ι → Prop}
    (h : ∀ i, EP c (fun x => q x i)) : EP c (fun x => ∀ i, q x i) := by
  classical
  let _ := Fintype.ofFinite ι
  have h' (s : Finset ι) : EP c (fun x => ∀ i ∈ s, q x i) := by
    induction s using Finset.induction_on with
    | empty => exact (N.const c 1).congr (by intro x; simp)
    | @insert a s ha ih => exact ((h a).and ih).congr (by intro x; simp)
  exact (h' Finset.univ).congr (by intro x; simp)

theorem B.xor (h : B c f) (k : B c g) : B c (fun x => f x ^^ g x) :=
  (h.eq k).not.bool (by intro x; cases f x <;> cases g x <;> decide)
theorem B.and (h : B c f) (k : B c g) : B c (fun x => f x && g x) :=
  (h.isTrue.and k.isTrue).bool (by intro x; simp)
end Elementary
