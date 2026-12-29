module
public import Elementary.Prefix

/-! # Computing the four-linear operation in the source degree
The exhaustive parity sum is implemented by one finite numeric sum.
Only splits at or below the requested position matter.
-/
@[expose] public section
open OAI.TuringRigidity
open TT (pre)
namespace Elementary
open Decoder
variable {α : Type} {c : Ctx α} {X H Y : α → Oracle} {U D : α → Quad} {n l : α → ℕ}

theorem O.split (hx : O c X) (hy : O c Y) (hl : N c l) :
    EP c (fun z => Split id (X z) (Y z) (l z)) := by
  have h : EP c (fun z => ∀ j : Fin (l z), X z j.val = Y z j.val) := by
    apply EP.allFin hl
    exact (hx.weaken.read (N.finVal c l)).eq (hy.weaken.read (N.finVal c l))
  refine (h.and ((hx.read hl).eq (hy.read hl)).not).congr ?_
  intro z
  simp [Split,TT.pre_eq_iff,Fin.forall_iff]

theorem O.test {p q : α → ℕ} (hx : O c X) (a : Fin 3) (hp : N c p) (hq : N c q) :
    EP c (fun z => Decoder.test (X z) a (p z) (q z)) := by
  fin_cases a
  · exact hp.eq (N.const _ 0)
  · exact hq.eq (hp.add (N.const _ 1))
  · exact (hx.read hp).isTrue

def atSplit (H X : Oracle) (a : Fin 3) (U : Quad) (l : ℕ) :=
  Split id (U 0) (U 1) l ∧
  test X a (label H (pre (U 2) l)) (label H (pre (U 3) l))

theorem atSplit_ep (hh : O c H) (hx : O c X) (a : Fin 3)
    (hu : ∀ i, O c (fun z => U z i)) (hl : N c l) :
    EP c (fun z => atSplit (H z) (X z) a (U z) (l z)) :=
  ((hu 0).split (hu 1) hl).and
    (hx.test a (hh.label (hu 2) hl) (hh.label (hu 3) hl))

theorem displacement_iff (H X : Oracle) (a : Fin 3) (U : Quad) (n : ℕ) :
    displacement H X a U n = true ↔ U 0 n ≠ U 1 n ∧
      ∃ l : Fin (n+1), atSplit H X a U l := by
  by_cases h : pass id H X a U
  · have hb : branch id H X a U = 1 := by simp [branch,h]
    simp only [displacement,ox,hb]
    obtain ⟨l,hl,ht⟩ := h
    have hu (e : U 0 n ≠ U 1 n) : l < n+1 :=
      Nat.lt_succ_of_le (le_of_not_gt (fun hh => e (TT.pre_eq_iff.mp hl.1 n hh)))
    have he : (U 0 n ^^ U 1 n) = true ↔ U 0 n ≠ U 1 n := by
      cases U 0 n <;> cases U 1 n <;> decide
    exact he.trans ⟨fun e => ⟨e,⟨l,hu e⟩,hl,ht⟩,And.left⟩
  · have hb : branch id H X a U = 0 := by simp [branch,h]
    constructor
    · simp [displacement,hb,ox]
    · rintro ⟨_,l,hl⟩
      exact (h ⟨l,hl⟩).elim

theorem displacement_b (hh : O c H) (hx : O c X) (a : Fin 3)
    (hu : ∀ i, O c (fun z => U z i)) (hn : N c n) :
    B c (fun z => displacement (H z) (X z) a (U z) (n z)) := by
  have h : EP c (fun z => ∃ j : Fin (n z + 1), atSplit (H z) (X z) a (U z) j.val) := by
    apply EP.exFin (hn.add (N.const _ 1))
    let d := c.fin (fun z => n z + 1)
    have hu' (i : Fin 4) : O d (fun z => U z.1 i) := (hu i).weaken
    exact atSplit_ep (c := d) (U := fun z => U z.1) (H := fun z => H z.1)
      (X := fun z => X z.1) hh.weaken hx.weaken a hu' (N.finVal _ _)
  exact ((((hu 0).read hn).eq ((hu 1).read hn)).not.and h).bool
    (fun _ => displacement_iff _ _ _ _ _)

open Interpolation (Tuple total term table)
theorem total_mod {ι : Type} (f : ι → Bool) (s : List ι) :
    (total f s).toNat = (s.map (fun x => (f x).toNat)).sum % 2 := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rw [show total f (x :: s) = (f x ^^ total f s) from rfl, List.map_cons, List.sum_cons]
    cases hb : f x <;> cases hc : total f s <;> rw [hc] at ih <;> simp at ih ⊢ <;> omega

theorem total_sum {ι : Type} [Fintype ι] (f : ι → Bool) :
    (total f Finset.univ.toList).toNat = (∑ i, (f i).toNat) % 2 := by
  classical
  rw [total_mod,← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]

theorem table_entry (hh : O c H) (hx : O c X) (a : Fin 3)
    (hd : ∀ i, O c (fun z => D z i)) (hn : N c n) :
    B (c.tabs (fun _ => 4) (fun z => n z+1)) (fun z =>
      term (table (displacement (H z.1) (X z.1) a)) (n z.1) (D z.1) z.2) := by
  let m := fun z => n z+1
  let d := c.tabs (fun _ => 4) m
  have hu (i : Fin 4) : O d (fun z => Interpolation.extend (z.2 i)) := by
    refine (tab_oracle (N.const c 4) (hn.add (N.const _ 1)) (N.const _ i.val)).congr ?_
    intro z
    funext j
    simp [access,Interpolation.extend,i.isLt,m]
  have ht : B d (fun z => table (displacement (H z.1) (X z.1) a) (n z.1) z.2) :=
    displacement_b (c := d) (U := fun z => Interpolation.extend ∘ z.2)
      (H := fun z => H z.1) (X := fun z => X z.1) hh.weaken hx.weaken a hu hn.weaken
  have hw (i : Fin 4) : N d (fun z => Interpolation.number (z.2 i)) := by
    have hm : N d (fun z => m z.1) := (hn.add (N.const _ 1)).weaken
    refine ((hu i).number hm).congr ?_
    intro z
    congr 1
    funext j
    simp [Interpolation.extend,j.isLt]
  have he : EP d (fun z => ∀ i : Fin 4, D z.1 i (Interpolation.address (n z.1) (z.2 i)) = true) := by
    apply EP.fixedAll
    intro i
    have h : O d (fun z => D z.1 i) := (hd i).weaken
    exact (h.read (hn.weaken.pair (hw i))).isTrue
  unfold term
  exact ht.and (he.bool (fun _ => decide_eq_true_iff))

theorem array_compute (hh : O c H) (hx : O c X) (a : Fin 3)
    (hd : ∀ i, O c (fun z => D z i)) (hn : N c n) :
    B c (fun z => arrayMap (H z) (X z) a (D z) (n z)) := by
  have h := N.sumTabs
    (f := fun z t => (term (table (displacement (H z) (X z) a)) (n z) (D z) t).toNat)
    (N.const c 4) (hn.add (N.const _ 1)) (table_entry hh hx a hd hn).num
  refine (h.mod (N.const _ 2)).congr ?_
  intro z
  exact (total_sum _).symm

def unpackQuad (X : Oracle) : Quad :=
  ![TT.evens (TT.evens X),TT.odds (TT.evens X),TT.evens (TT.odds X),TT.odds (TT.odds X)]

theorem unpack_pack (D : Quad) : unpackQuad (quadJoin D) = D := by
  funext i
  fin_cases i <;> simp [unpackQuad,quadJoin,TT.evens_ojoin,TT.odds_ojoin]

theorem array_red (H X : Oracle) (a : Fin 3) (D : Quad) :
    ERed (arrayMap H X a D) (TT.ojoin (TT.ojoin X H) (quadJoin D)) := by
  let f := fun Y => arrayMap (TT.odds (TT.evens Y)) (TT.evens (TT.evens Y)) a (unpackQuad (TT.odds Y))
  refine ⟨f,ef_of_B ?_,?_⟩
  · apply array_compute (D := fun z => unpackQuad (TT.odds z.1))
      (O.base root).evens.odds (O.base root).evens.evens a _ (N.idx root)
    intro i
    fin_cases i
    · exact (O.base root).odds.evens.evens
    · exact (O.base root).odds.evens.odds
    · exact (O.base root).odds.odds.evens
    · exact (O.base root).odds.odds.odds
  · simp [f,TT.evens_ojoin,TT.odds_ojoin,unpack_pack]

end Elementary
