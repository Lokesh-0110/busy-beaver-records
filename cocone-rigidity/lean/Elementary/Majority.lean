module
public import Elementary.Degrees
public import Elementary.Tables
public import Elementary.Fill

/-! # Taking a majority over the variable part of a finite random tape -/
@[expose] public section
open OAI.TuringRigidity
namespace Elementary
variable {α : Type} {c : Ctx α} {m : α → ℕ}

def Ctx.words (c : Ctx α) (m : α → ℕ) :=
  c.extend (V := fun x => Fin (m x) → Bool) (fun _ t => Interpolation.number t)

theorem N.sumWords {f : ∀ x, (Fin (m x) → Bool) → ℕ} (hm : N c m)
    (h : N (c.words m) (fun z => f z.1 z.2)) :
    N c (fun x => ∑ t, f x t) := by
  obtain ⟨a,ha⟩ := hm.pow2
  obtain ⟨b,hb⟩ := h
  refine ⟨.sum a b,fun x => ?_⟩
  rw [Prog.eval,ha]
  symm
  apply Fintype.sum_equiv (wordEquiv (m x))
  intro t
  exact (hb ⟨x,t⟩).symm

theorem O.fillWords (hm : N c m) {r : ℕ} (p : Fin r → Bool) :
    O (c.words m) (fun z => fill p z.2) := by
  let d := c.words m
  have he : N d (fun z => Interpolation.number z.2) := N.bound c _
  have hm' : N d (fun z => m z.1) := hm.weaken
  let j := N.snd d
  let k := j.sub (N.const _ r)
  refine ((j.lt (N.const _ r)).bite (j.finiteBit (Interpolation.extend p) r)
    ((k.lt hm'.up).bite (he.up.bit k) (B.const _ false))).congr ?_
  rintro ⟨z,n⟩
  by_cases hn : n < r
  · simp [fill,Interpolation.extend,hn]
  by_cases ht : n-r < m z.1
  · simp [fill,hn,ht]
    exact number_bit z.2 ⟨n-r,ht⟩
  · simp [fill,hn,ht]

theorem EFun.modulus {Φ : Oracle → Oracle} (hΦ : EFun Φ) :
    ∃ k : Clock, ∀ i n, i ≤ n → ∀ U V : Oracle, (∀ j < k.val n, U j = V j) →
      Φ U i = Φ V i := by
  obtain ⟨a,rfl⟩ := hΦ
  obtain ⟨k,hk⟩ := a.use_bound
  exact ⟨k,fun i n hi U V h => by simp only [Prog.output,hk i n hi U V h]⟩

theorem votes {Φ : Oracle → Oracle} (hΦ : EFun Φ) {r : ℕ} (p : Fin r → Bool)
    {X : α → Oracle} {i : α → ℕ} (hx : O c X) (hi : N c i) (hm : N c m) :
    N c (fun z => (Finset.univ.filter (fun t : Fin (m z) → Bool =>
      Φ (TT.ojoin (X z) (fill p t)) (i z) = true)).card) := by
  have h := hΦ.evalAt (hx.weaken.join (O.fillWords hm p)) hi.weaken
  refine (N.sumWords (f := fun z t => (Φ (TT.ojoin (X z) (fill p t)) (i z)).toNat)
    hm h.num).congr ?_
  intro z
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro j _
  simp [Bool.toNat]

theorem majority_red {Φ : Oracle → Oracle} (hΦ : EFun Φ) {r : ℕ} (p : Fin r → Bool)
    (A X : Oracle) (h : ∀ i m,
      (∀ U V : Oracle, (∀ j < m, U j = V j) → Φ U i = Φ V i) →
      (A i = true ↔ 2 * (Finset.univ.filter (fun t : Fin m → Bool =>
        Φ (TT.ojoin X (fill p t)) i = true)).card > 2^m)) : ERed A X := by
  obtain ⟨k,hk⟩ := hΦ.modulus
  let F : Oracle → Oracle := fun Y i => decide (2 ^ k.val i <
    2 * (Finset.univ.filter (fun t : Fin (k.val i) → Bool =>
        Φ (TT.ojoin Y (fill p t)) i = true)).card)
  refine ⟨F,ef_of_B ?_,?_⟩
  · have hm := (N.idx root).clock k
    refine (hm.pow2.lt ((N.const root 2).mul (votes hΦ p (O.base root) (N.idx root) hm))).bool ?_
    intro x
    exact decide_eq_true_iff
  · funext i
    apply Bool.eq_iff_iff.mpr
    exact decide_eq_true_iff.trans (h i _ (hk i i le_rfl)).symm
end Elementary
