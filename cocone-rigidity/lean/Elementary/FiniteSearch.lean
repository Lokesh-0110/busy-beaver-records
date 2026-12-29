module
public import Elementary.RealizeBound
public import Elementary.RealizeCheck
public import Elementary.Tables

/-! # The terminal search is an elementary oracle reduction

Both quantifiers in the search are bounded. One ranges over the
candidate positions, the other over tables of short binary strings.
The real parameter is used only by the three fixed switch programs.
-/
@[expose] public section
open OAI.TuringRigidity Filter
open TT (ojoin)
namespace Elementary
namespace Finite
open Decoder
open Interpolation (number)

theorem table_eq {i m : ℕ} (t : Fin (i+5) → Fin m → Bool) :
    table i m (number (flat t)) = Decoder.expand t := by
  funext s n
  by_cases h : n < m
  · simp only [table,row,Decoder.expand,h,ite_true,dite_true]
    exact flat_bit t ((finSumFinEquiv : Slots i ≃ Fin (i+1+4)) s) ⟨n,h⟩
  · simp [table,row,Decoder.expand,h]

variable {α : Type} {c : Ctx α} {i j m : α → ℕ} {Y : α → Oracle}
  {f : Fin 3 → Oracle → Oracle}

theorem tables_EP (hi : N c i) (hm : N c m) (hj : N c j)
    (hY : O c Y) (hf : ∀ a, EFun (f a)) (b : List Bool) :
    EP c (fun x => ∃ t : Fin (i x+5) → Fin (m x) → Bool,
      Fits b (expand t) ∧ Accept (run f (Y x)) (j x) (expand t)) := by
  apply EP.exTabs (hi.add (N.const c 5)) hm
  let d := c.tabs (fun x => i x + 5) m
  have hz : N d (fun z => number (flat z.2)) := N.bound c _
  have hi' : N d (fun z => i z.1) := hi.weaken
  have hm' : N d (fun z => m z.1) := hm.weaken
  have hj' : N d (fun z => j z.1) := hj.weaken
  have hY' : O d (fun z => Y z.1) := hY.weaken
  refine ((fits_EP hi' hm' hz b).and (accept_EP hi' hm' hz hj' hY' hf)).congr ?_
  intro z
  rw [table_eq]

theorem search_B (hi : N c i) (hm : N c m) (hY : O c Y)
    (hf : ∀ a, EFun (f a)) (b : List Bool) :
    B c (fun x => search (run f (Y x)) b (i x) (m x)) := by
  have hn : N c (fun x => Bound b (i x)) :=
    (N.const _ b.length).add (((N.const _ 2).mul hi).add (N.const _ 3))
  have hs : EP c (fun x => ∃ j : Fin (Bound b (i x)), ∃ t : Fin (i x+5) → Fin (m x) → Bool,
      Fits b (expand t) ∧ Accept (run f (Y x)) j.val (expand t)) := by
    apply EP.exFin hn
    exact tables_EP (c := c.fin (fun x => Bound b (i x)))
      (i := fun z => i z.1) (m := fun z => m z.1) (Y := fun z => Y z.1)
      hi.weaken hm.weaken (N.finVal c _) hY.weaken hf b
  refine hs.bool ?_
  intro x
  rw [search,decide_eq_true_iff]
  constructor
  · rintro ⟨⟨j,t⟩,h⟩
    exact ⟨j,t,(check_iff _ _ _).mp h⟩
  · rintro ⟨j,t,h⟩
    exact ⟨(j,t),(check_iff _ _ _).mpr h⟩

end Finite

/-- A single elementary oracle program repairs the finite initial
segment and runs the decoder for all remaining input indices. -/
theorem search_red {X Y : Oracle} {B : List Bool} {P : Decoder.Gates}
    (hp : ∀ a, ∃ f, EFun f ∧ ∀ U, P a U = f (ojoin Y (quadJoin U)))
    (h : ∀ᶠ i in atTop, ∀ m, Decoder.Use B i m P → Decoder.search P B i m = X i) : ERed X Y := by
  choose f hf he using hp
  obtain ⟨w,hw⟩ := Finite.use_clock hf he B
  obtain ⟨k,hk⟩ := eventually_atTop.mp h
  let F : Oracle → Oracle := fun D i =>
    if i < k then X i else Decoder.search (Finite.run f D) B i (w.val i)
  refine ⟨F,ef_of_B ?_,?_⟩
  · have i := N.idx root
    have hs := Finite.search_B i (i.clock w) (O.base root) hf B
    refine ((i.lt (N.const root k)).bite (i.finiteBit X k) hs).congr ?_
    rintro ⟨A,n⟩
    by_cases hn : n < k <;> simp [F,root,hn]
  · have e : Finite.run f Y = P := (funext fun a => funext (he a)).symm
    funext n
    by_cases hn : n < k
    · simp [F,hn]
    · simp only [F,hn,ite_false,e]
      exact hk n (Nat.le_of_not_lt hn) _ (hw n)

end Elementary
