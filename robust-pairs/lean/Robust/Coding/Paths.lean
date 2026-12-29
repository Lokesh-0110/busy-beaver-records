import Robust.Coding.Base

/-!
# Prefix paths for coding an antichain

A path records finite tables for two languages. The first table is always
from column zero, with its size parameter equal to the chosen column index.
The second comes from the chosen column. An infinite enumerable set of
path locations therefore reveals one of the languages, even when it visits
infinitely many different columns only once each.
-/

namespace Robust.Coding

private def field (A : Lang) (n : Nat) : Word :=
  encode (List.replicate n false) ((words n).map A) 0

private def location (A : Nat → Lang) (i n : Nat) : Word :=
  encode (field (A 0) i) (field (A i) n) 0

def path (A : Nat → Lang) (i : Nat) (w : Word) : Word :=
  location A i w.length

theorem path_long (A : Nat → Lang) (i n : Nat) : ∃ w, n ≤ (path A i w).length := by
  refine ⟨List.replicate n false, ?_⟩
  simp only [path, location, field, encode_length, List.length_replicate]
  omega

/-- Work backwards through the finite list, prepending one bit per step. -/
private def collectStep (A : Lang) (z : Nat × Nat × Nat × Word) :
    Bool × Word × Nat × Word :=
  let j := z.2.2.1.pred
  (false, [], j, A ((words z.1).getD j []) :: z.2.2.2)

private theorem collect_eq (A : Lang) (n t k : Nat) (w : Word) (h : k ≤ (words n).length) :
    loopRun (collectStep A) (fun z => z.2.2) n t (k,w) k =
    ((words n).take k).map A ++ w := by
  induction k generalizing t w with
  | zero => rfl
  | succ k ih =>
    change loopRun (collectStep A) (fun z => z.2.2) n (t+1)
      (k, A ((words n).getD k []) :: w) k = _
    have hk : k < (words n).length := h
    rw [ih _ _ (by omega), List.take_succ_eq_append_getElem hk]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append]

private theorem fast_field {A Y : Lang} (a : F Y A) : F Y (field A) := by
  have j : F Y (fun z : Nat × Nat × Nat × Word => z.2.2.1.pred) :=
    Fast.pred.comp (.comp .fst (.comp .snd .snd))
  have step : F Y (collectStep A) :=
    .pair (.const false) (.pair (.const [])
      (.pair j (Fast.cons.comp (.pair (a.comp (Fast.wordAt.comp (.pair .fst j)))
        (.comp .snd (.comp .snd .snd))))))
  have run := Fast.loop step (out := fun z => z.2.2) (Fast.snd.comp .snd)
    (start := fun n => ((words n).length, [])) (.pair .wordCount (.const [])) .wordCount (by
      rintro n i ⟨k,w⟩ _
      simp [collectStep]
      omega)
  have bits : F Y (fun n => (words n).map A) := by
    refine run.congrFn ?_
    funext n
    simp [collect_eq]
  exact (Fast.enc 0).comp (.pair .pad bits)

theorem path_read (A : Nat → Lang) (i : Nat) (G : Lang) :
    R (fun w => G (path A i w)) (sumL (A i) G) := by
  apply TRed.of_PRed
  exact (fast_right (A i) G).comp ((Fast.enc 0).comp
    (.pair (.const (field (A 0) i)) ((fast_field (fast_left (A i) G)).comp .len)))

private theorem fast_bit {Y : Lang} :
    F Y (fun p : Word × Nat => p.1.getD p.2 false) := by
  have tail : F Y (fun w : Word => w.tail) := by
    have h := Fast.wordCase (Fast.ident (L := VM.library) (D := Y) (α := Word))
      (.const ([] : Word)) (Fast.snd.comp .snd)
    exact h.congrFn (by funext w; cases w <;> rfl)
  have head : F Y (fun w : Word => w.head?.getD false) := by
    have h := Fast.wordCase (Fast.ident (L := VM.library) (D := Y) (α := Word))
      (.const false) (Fast.fst.comp .snd)
    exact h.congrFn (by funext w; cases w <;> rfl)
  let step := fun z : (Word × Nat) × Nat × Word => (false,false,z.2.2.tail)
  have fs : F Y step :=
    .pair (.const false) (.pair (.const false) (tail.comp (.comp .snd .snd)))
  have run := Fast.loop fs (out := fun z => z.2.head?.getD false) (head.comp .snd)
    .fst .snd (by intro a i s _; simp [step]; omega)
  have aux (p : Word × Nat) (t k : Nat) (w : Word) :
      loopRun step (fun z => z.2.head?.getD false) p t w k = (w.drop k).head?.getD false := by
    induction k generalizing t w with
    | zero => rfl
    | succ k ih =>
      change loopRun step _ p (t+1) w.tail k = _
      rw [ih, List.drop_tail]
  exact run.congrFn (by funext p; rw [aux, List.head?_drop, List.getD_eq_getElem?_getD])

/-- Check a proposed row number in a field against its word and bit. -/
private def checkRow (b : Bool) (z : Word × Word × Nat) : Bool :=
  let n := (left z.2.1).length
  let j := z.2.2
  if decide (j+1 ≤ (words n).length) then
    if decide ((words n).getD j [] = z.1) then
      if (right z.2.1).getD j false then b else !b
    else false
  else false

private theorem fast_checkRow {Y : Lang} (b : Bool) : F Y (checkRow b) := by
  have key : F Y (fun z : Word × Word × Nat => z.2.1) := .comp .fst .snd
  have n := Fast.len.comp (Fast.leftW.comp key)
  have j : F Y (fun z : Word × Word × Nat => z.2.2) := .comp .snd .snd
  exact .cond (Fast.le.comp (.pair (Fast.add.comp (.pair j (.const 1))) (.comp .wordCount n)))
    (.cond (Fast.eqW.comp (.pair (Fast.wordAt.comp (.pair n j)) .fst))
      (.cond (fast_bit.comp (.pair (.comp .rightW key) j)) (.const b) (.const (!b)))
      (.const false)) (.const false)

private theorem checkRow_spec (A : Lang) (x : Word) (b : Bool) (n j : Nat) :
    checkRow b (x,field A n,j) = true ↔
      ∃ h : j < (words n).length, (words n)[j] = x ∧ A x = b := by
  simp only [checkRow, field, left_encode, right_encode, List.length_replicate,
    decide_eq_true_eq]
  by_cases h : j < (words n).length
  · have hm : j < ((words n).map A).length := by simpa using h
    simp only [if_pos (show j+1 ≤ (words n).length from h), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h, List.getElem?_eq_getElem hm, Option.getD_some,
      List.getElem_map]
    by_cases hx : (words n)[j] = x
    · subst x
      cases he : A (words n)[j] <;> cases b <;> simp [h, he]
    · simp [hx]
  · simp [show ¬j+1 ≤ (words n).length from h, h]

private theorem read_fields {Y A : Lang} {P : Word → Prop} (ce : CE Y P)
    {read : Word → Word} (fr : F Y read)
    (good : ∀ p, P p → ∃ n, read p = field A n)
    (big : ∀ t, ∃ p n, P p ∧ t ≤ n ∧ read p = field A n) :
    R A Y := by
  obtain ⟨v, fv, spec⟩ := ce
  apply of_ce
  intro b
  let test := fun z : Word × Word =>
    let p := left z.2
    let s := left (right z.2)
    let j := (right (right z.2)).length
    if v (p,s) then checkRow b (z.1,read p,j) else false
  have fp : F Y (fun z : Word × Word => left z.2) := .comp .leftW .snd
  have rest : F Y (fun z : Word × Word => right z.2) := .comp .rightW .snd
  refine ⟨test, .cond (fv.comp (.pair fp (.comp .leftW rest)))
      ((fast_checkRow b).comp (.pair .fst (.pair (fr.comp fp)
        (.comp .len (.comp .rightW rest))))) (.const false), ?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨t,ht⟩ := words_cover x
    obtain ⟨p,n,hp,le,eq⟩ := big t
    obtain ⟨s,hs⟩ := (spec p).mp hp
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp (ht n le)
    refine ⟨encode p (encode s (List.replicate j false) 0) 0, ?_⟩
    simp only [test,left_encode,right_encode,hs,if_true,List.length_replicate,eq]
    exact (checkRow_spec A x b n j).mpr ⟨hj,he,hx⟩
  · rintro ⟨u,hu⟩
    simp only [test] at hu
    split at hu
    · rename_i hv
      obtain ⟨n,hn⟩ := good (left u) ((spec _).mpr ⟨_,hv⟩)
      rw [hn,checkRow_spec] at hu
      exact hu.choose_spec.2
    · contradiction

private theorem filter_column {Y : Lang} {P : Word → Prop} (ce : CE Y P) (i : Nat) :
    CE Y (fun p => P p ∧ (left (left p)).length = i) := by
  obtain ⟨v,fv,hv⟩ := ce
  refine ⟨fun z => if decide ((left (left z.1)).length = i) then v z else false,
    .cond (Fast.eqN.comp (.pair (.comp .len (.comp .leftW (.comp .leftW .fst)))
      (.const i))) fv (.const false), ?_⟩
  intro p
  by_cases e : (left (left p)).length = i <;> simp [e,hv]

private theorem pigeon (Q : Nat → Nat → Prop) (k : Nat)
    (h : ∀ t, ∃ i m, i < k ∧ t ≤ m ∧ Q i m) : ∃ i, ∀ t, ∃ m, t ≤ m ∧ Q i m := by
  induction k with
  | zero =>
    obtain ⟨i,_,hi,_⟩ := h 0
    omega
  | succ k ih =>
    by_cases eq : ∀ t, ∃ m, t ≤ m ∧ Q k m
    · exact ⟨k,eq⟩
    obtain ⟨s,hs⟩ := Classical.not_forall.mp eq
    apply ih
    intro t
    obtain ⟨i,m,hi,hm,hq⟩ := h (s+t)
    have ne : i ≠ k := by
      rintro rfl
      exact hs ⟨m,by omega,hq⟩
    exact ⟨i,m,by omega,by omega,hq⟩

/-- In the unbounded-column case the first fields suffice. Otherwise
some fixed column has arbitrarily large second fields. -/
theorem path_recover {A : Nat → Lang} {Y : Lang} {P : Word → Prop}
    (ce : CE Y P) (big : ∀ n, ∃ w : Word, n ≤ w.length ∧ P w)
    (sub : ∀ w, P w → ∃ i x, path A i x = w) : ∃ i, R (A i) Y := by
  let Q := fun i n => P (location A i n)
  by_cases unbounded : ∀ t, ∃ i n, t ≤ i ∧ Q i n
  · refine ⟨0,read_fields ce .leftW ?_ ?_⟩
    · intro p hp
      obtain ⟨i,x,rfl⟩ := sub p hp
      exact ⟨i,left_encode _ _ _⟩
    · intro t
      obtain ⟨i,n,hi,hq⟩ := unbounded t
      exact ⟨location A i n,i,hq,hi,left_encode _ _ _⟩
  obtain ⟨k,bound⟩ := Classical.not_forall.mp unbounded
  have many : ∀ t, ∃ i m, i < k ∧ t ≤ m ∧ Q i m := by
    intro t
    obtain ⟨p,hp,hq⟩ := big (8*(k+t)+11)
    obtain ⟨i,x,rfl⟩ := sub p hq
    have hi : i < k := Nat.lt_of_not_ge (fun h => bound ⟨i,x.length,h,hq⟩)
    refine ⟨i,x.length,hi,?_,hq⟩
    simp only [path,location,field,encode_length,List.length_map,List.length_replicate] at hp
    have := words_length i
    have := words_length x.length
    omega
  obtain ⟨i,hi⟩ := pigeon Q k many
  refine ⟨i,read_fields (filter_column ce i) .rightW ?_ ?_⟩
  · rintro p ⟨hp,he⟩
    obtain ⟨j,x,rfl⟩ := sub p hp
    simp only [path,location,field,left_encode,List.length_replicate] at he
    subst j
    exact ⟨x.length,right_encode _ _ _⟩
  · intro t
    obtain ⟨n,hn,hq⟩ := hi t
    exact ⟨location A i n,n,⟨hq,by simp [location,field]⟩,hn,right_encode _ _ _⟩

end Robust.Coding
