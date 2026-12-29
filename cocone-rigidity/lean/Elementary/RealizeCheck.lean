module
public import Elementary.RealizeUse

/-! # Elementary verification of a finite transcript

A row of the witness table can be addressed uniformly, including under
the bounded quantifier that steps through the proposed chain of labels.
The two spare rows provide the unused inputs of the endpoint switches. -/
@[expose] public section
open OAI.TuringRigidity
open TT (ojoin)
namespace Elementary.Finite
open Decoder

variable {α : Type} {c : Ctx α} {i j m z : α → ℕ}
  {Y : α → Oracle} {f : Fin 3 → Oracle → Oracle}

def row (m z r : ℕ) : Oracle :=
  fun n => if n < m then z.testBit (n + m*r) else false

def table (i m z : ℕ) : Inputs i :=
  fun s => row m z (finSumFinEquiv s).val

theorem row_O (hm : N c m) (hz : N c z) (hr : N c j) :
    O c (fun x => row (m x) (z x) (j x)) :=
  ((N.snd c).lt hm.up).bite (hz.up.bit ((N.snd c).add (hm.up.mul hr.up))) (B.const _ false)

theorem aux_O (hi : N c i) (hm : N c m) (hz : N c z) (r : Fin 4) :
    O c (fun x => table (i x) (m x) (z x) (.inr r)) :=
  row_O hm hz ((hi.add (N.const _ 1)).add (N.const _ r.val))

theorem on_cylinder (h : O c Y) (b : List Bool) :
    EP c (fun x => Y x ∈ TT.Ncyl b) := by
  have ht : EP c (fun x => ∀ k : Fin b.length, Y x k.val = b[k.val]) :=
    EP.fixedAll fun k => (h.read (N.const _ k.val)).eq (B.const _ b[k.val])
  refine ht.congr fun x => ?_
  rw [TT.mem_Ncyl]
  exact ⟨fun h n hn => h ⟨n,hn⟩, fun h k => h k.val k.isLt⟩

theorem fits_EP (hi : N c i) (hm : N c m) (hz : N c z) (b : List Bool) :
    EP c (fun x => Fits b (table (i x) (m x) (z x))) := by
  let t := fun x => table (i x) (m x) (z x)
  have h₁ : EP c (fun x => ∀ k : Fin (i x+1), t x (.inl k) ∈ TT.Ncyl b) := by
    apply EP.allFin (hi.add (N.const _ 1))
    exact on_cylinder (row_O hm.weaken hz.weaken (N.finVal c _)) b
  have h₂ : EP c (fun x => ∀ k : Fin 4, t x (.inr k) ∈ TT.Ncyl b) :=
    EP.fixedAll fun k => on_cylinder (aux_O hi hm hz k) b
  exact (h₁.and h₂).congr fun _ =>
    ⟨fun h => Sum.rec h.1 h.2, fun h => ⟨fun k => h (.inl k),fun k => h (.inr k)⟩⟩

def run (f : Fin 3 → Oracle → Oracle) (Y : Oracle) : Gates :=
  fun a U => f a (ojoin Y (quadJoin U))

theorem gate_EP (hi : N c i) (hm : N c m) (hz : N c z) (hj : N c j)
    (hY : O c Y) (hf : ∀ a, EFun (f a)) (a : Fin 3)
    (r : ∀ x, Fin (i x + 1)) (s : ∀ x, Slots (i x))
    (hr : N c (fun x => (r x).val)) (hs : N c (fun x => (finSumFinEquiv (s x)).val)) :
    EP c (fun x => run f (Y x) a (table (i x) (m x) (z x) ∘ wiring (r x) (s x))
      (j x) = table (i x) (m x) (z x) second (j x)) :=
  ((hf a).evalAt (hY.join (((aux_O hi hm hz 0).join (aux_O hi hm hz 1)).join
    ((row_O hm hz hr).join (row_O hm hz hs)))) hj).eq ((aux_O hi hm hz 1).read hj)

theorem accept_EP (hi : N c i) (hm : N c m) (hz : N c z) (hj : N c j)
    (hY : O c Y) (hf : ∀ a, EFun (f a)) :
    EP c (fun x => Accept (run f (Y x)) (j x) (table (i x) (m x) (z x))) := by
  let t := fun x => table (i x) (m x) (z x)
  have h₁ : EP c (fun x => ∀ r : Fin (i x),
      run f (Y x) 1 (t x ∘ Decoder.next r) (j x) = t x second (j x)) := by
    apply EP.allFin hi
    have k := N.finVal c i
    exact gate_EP (c := c.fin i) (i := fun w => i w.1) (j := fun w => j w.1)
      (m := fun w => m w.1) (z := fun w => z w.1) (Y := fun w => Y w.1)
      hi.weaken hm.weaken hz.weaken hj.weaken hY.weaken hf 1
      (fun z => z.2.castSucc) (fun z => .inl z.2.succ) k (k.add (N.const _ 1))
  have l := hi.add (N.const c 1)
  exact (((aux_O hi hm hz 0).read hj).eq ((aux_O hi hm hz 1).read hj)).not.and
    ((gate_EP hi hm hz hj hY hf 0 (fun _ => 0) (fun _ => .inr 2)
      (N.const _ 0) (l.add (N.const _ 2))).and (h₁.and
    (gate_EP hi hm hz hj hY hf 2 (fun x => Fin.last (i x)) (fun _ => .inr 3)
      hi (l.add (N.const _ 3)))))

end Elementary.Finite
