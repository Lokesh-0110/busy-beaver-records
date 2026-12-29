import Robust.WordsLoop
import Robust.Reduction
import Robust.Unbounded

/-!
# A search normal form using only word languages

A positive or negative answer is witnessed by acceptance of the input
paired with a unary string of some length. The two verifiers are ordinary
language reductions. This characterisation needs no adequacy hypothesis.
-/

namespace Robust

/-- Two polynomial-time oracle verifiers and unbounded unary witnesses. -/
def Search (L : Library) (X D : Lang) : Prop :=
  ∃ yes no : Lang, PRed L yes D ∧ PRed L no D ∧
    (∀ x, X x = true ↔ ∃ t, yes (encode x (List.replicate t false) 0) = true) ∧
    (∀ x, X x = false ↔ ∃ t, no (encode x (List.replicate t false) 0) = true)

variable {L : Library} {X D : Lang}

/-- Test the unary lengths present in the first few layers of the word tree.
The number of tests does not exceed n. -/
private def seen (v : Lang) (x : Word) (n : Nat) : Bool :=
  (words n).any (fun w => v (encode x (List.replicate w.length false) 0))

private theorem seen_fast {v : Lang} (hv : PRed L v D) :
    Fast L D (fun p : Word × Nat => seen v p.1 p.2) := by
  have enc : Fast L D (fun p : (Word × Nat) × Word =>
      encode p.1.1 (List.replicate p.2.length false) 0) :=
    .comp (.enc 0) (.pair (.comp .fst .fst) (.comp .pad (.comp .len .snd)))
  exact .anyW .snd (Fast.comp hv enc)

private theorem seen_mono {v : Lang} {x : Word} {t n : Nat}
    (h : t ≤ n) (witness : seen v x t = true) : seen v x n = true := by
  obtain ⟨w, hw, ok⟩ := List.any_eq_true.mp witness
  have small := (Nat.le_log2 (Nat.succ_ne_zero t)).mp ((mem_shortWords w _).mp hw)
  have mem : w ∈ words n := (mem_shortWords _ _).mpr
    ((Nat.le_log2 (Nat.succ_ne_zero n)).mpr (Nat.le_trans small (Nat.succ_le_succ h)))
  exact List.any_eq_true.mpr ⟨w, mem, ok⟩

private theorem seen_iff (v : Lang) (x : Word) :
    (∃ n, seen v x n = true) ↔ ∃ t, v (encode x (List.replicate t false) 0) = true := by
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨w,_,ok⟩ := List.any_eq_true.mp h
    exact ⟨w.length, ok⟩
  · rintro ⟨t,ok⟩
    obtain ⟨n,hn⟩ := words_cover (List.replicate t false)
    refine ⟨n, List.any_eq_true.mpr ⟨_, hn n (Nat.le_refl n), ?_⟩⟩
    simpa only [List.length_replicate] using ok

private theorem of_search (h : Search L X D) : TRed L X D := by
  obtain ⟨yes,no,fy,fn,hy,hn⟩ := h
  have y (x : Word) : X x = true ↔ ∃ n, seen yes x n = true :=
    (hy x).trans (seen_iff yes x).symm
  have n (x : Word) : X x = false ↔ ∃ n, seen no x n = true :=
    (hn x).trans (seen_iff no x).symm
  have disjoint (x : Word) (t u : Nat) (neg : seen no x t = true) :
      seen yes x u ≠ true := by
    intro pos
    exact Bool.noConfusion (((n x).mpr ⟨t,neg⟩).symm.trans ((y x).mpr ⟨u,pos⟩))
  let c : Cert := fun x t => if seen yes x t then some true else
    if seen no x t then some false else none
  refine ⟨c, Fast.cond (seen_fast fy) (.const _) (.cond (seen_fast fn) (.const _) (.const _)),
    ?_, ?_, ?_⟩
  · intro x t b h
    unfold c at h
    split at h
    · rename_i pos
      exact (Option.some.inj h).symm.trans ((y x).mpr ⟨t,pos⟩).symm
    · split at h
      · rename_i neg
        exact (Option.some.inj h).symm.trans ((n x).mpr ⟨t,neg⟩).symm
      · contradiction
  · intro x t u b le h
    unfold c at h ⊢
    split at h
    · rename_i pos
      rw [if_pos (seen_mono le pos)]
      exact h
    · split at h
      · rename_i neg
        rw [if_neg (disjoint x t u neg), if_pos (seen_mono le neg)]
        exact h
      · contradiction
  · intro x
    cases bit : X x with
    | true =>
      obtain ⟨t, pos⟩ := (y x).mp bit
      exact ⟨t, fun _ le => if_pos (seen_mono le pos)⟩
    | false =>
      obtain ⟨t, neg⟩ := (n x).mp bit
      refine ⟨t, fun u le => ?_⟩
      exact (if_neg (disjoint x t u neg)).trans (if_pos (seen_mono le neg))

/-- The verifier for b tests whether the certificate has returned b by
the budget specified by the second word. -/
private def verifier (c : Cert) (b : Bool) : Lang := fun w =>
  match c (left w) (right w).length with
  | none => false
  | some a => if a then b else !b

private theorem verifier_fast {c : Cert} (fc : Fast L D (fun p : Word × Nat => c p.1 p.2))
    (b : Bool) : PRed L (verifier c b) D :=
  Fast.optCase (p := fun w => c (left w) (right w).length)
    (g := fun q => if q.2 then b else !b)
    (fc.comp (.pair .leftW (.comp .len .rightW))) (.const false)
    (.cond .snd (.const b) (.const (!b)))

private theorem verifier_yes (c : Cert) (b : Bool) (x : Word) (t : Nat) :
    verifier c b (encode x (List.replicate t false) 0) = true ↔ c x t = some b := by
  simp only [verifier, left_encode, right_encode, List.length_replicate]
  cases c x t with
  | none => simp
  | some a => cases a <;> cases b <;> decide

private theorem to_search (h : TRed L X D) : Search L X D := by
  obtain ⟨c,fc,sound,_,settles⟩ := h
  have correct (b : Bool) (x : Word) :
      X x = b ↔ ∃ t, verifier c b (encode x (List.replicate t false) 0) = true := by
    simp only [verifier_yes]
    constructor
    · intro hb
      obtain ⟨t,ht⟩ := settles x
      exact ⟨t,(ht t (Nat.le_refl t)).trans (congrArg some hb)⟩
    · rintro ⟨t,he⟩
      exact (sound x t b he).symm
  exact ⟨_, _, verifier_fast fc true, verifier_fast fc false, correct true, correct false⟩

theorem search_iff (L : Library) (X D : Lang) : Search L X D ↔ TRed L X D :=
  ⟨of_search, to_search⟩

end Robust
