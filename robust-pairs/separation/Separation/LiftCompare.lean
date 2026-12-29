import Separation.LiftMeet

/-!
# Comparing two lists

A label is a whole real with the discrete topology. Labels are used in
the Baire argument only. The eventual category quantifier ranges over
sequences of reals with their ordinary topology.
-/
namespace Sep.Lifting

structure Label where
  val : Real

instance : Space Label := discrete Label
abbrev Labels := Nat → Label
abbrev Point := Seq × Labels

def translated (p : Point) : Seq := fun i => add (p.1 i) (p.2 (i/2)).val

def twist (j : Nat) (x : Real) (u : Seq) : Seq := fun i =>
  if i/2 = j then add (u i) x else u i

def retag (j : Nat) (x : Real) (p : Point) : Point :=
  (twist j x p.1, fun i => if i = j then ⟨add (p.2 i).val x⟩ else p.2 i)

def rowMeet (M : Model) (i : Nat) (u v : Seq) (x : Real) : Prop :=
  M.Meet (join (u (2*i)) (v (2*i))) (join (u (2*i+1)) (v (2*i+1))) x

theorem labelCont (i : Nat) (f : Real → Real) :
    Cont (fun p : Point => f (p.2 i).val) := by
  intro p n
  refine ⟨i+1,fun q hq => ?_⟩
  have e : p.2 i = q.2 i := hq.2 _ (by omega)
  simp only [e]
  exact ag_refl _

theorem fstSpreads {α β : Type} [Space α] [Space β] : Spreads (fun p : α × β => p.1) :=
  fun p n => ⟨n,fun y hy => ⟨(y,p.2),⟨hy,ag_refl _⟩,rfl⟩⟩

theorem twistCont (i : Nat) : Cont (fun p : Real × Seq => twist i p.1 p.2) := by
  intro p n
  refine ⟨n, fun q h l hl => ?_⟩
  by_cases e : l/2 = i
  · simpa [twist,e] using ag_add (h.2 _ hl) h.1
  · simpa [twist,e] using h.2 _ hl

theorem agTranslated {n : Nat} {p q : Point} (h : ag n p q) :
    ag n (translated p) (translated q) := by
  intro l hl
  have e : p.2 (l/2) = q.2 (l/2) := h.2 _ (by omega)
  unfold translated
  rw [e]
  exact ag_add (h.1 _ hl) (ag_refl _)

theorem translatedCont : Cont translated := fun _ n => ⟨n,fun _ h => agTranslated h⟩

theorem translatedSpreads : Spreads translated := by
  intro p n
  refine ⟨n, fun u hu => ⟨(translated (u,p.2),p.2), ?_, ?_⟩⟩
  · have e : translated (translated p,p.2) = p.1 := by
      funext i
      exact xor_cancel' _ _
    have t := agTranslated (n := n) (p := (translated p,p.2))
      (q := (u,p.2)) ⟨hu,ag_refl _⟩
    exact ⟨e ▸ t, ag_refl _⟩
  · funext i
    exact xor_cancel' _ _

theorem agRetag {n : Nat} {p q : Point} (j : Nat) (x : Real) (h : ag n p q) :
    ag n (retag j x p) (retag j x q) := by
  constructor
  · intro l hl
    by_cases e : l/2 = j
    · simpa [retag,twist,e] using ag_add (h.1 _ hl) (ag_refl (n := n) x)
    · simpa [retag,twist,e] using h.1 _ hl
  · intro l hl
    have e : p.2 l = q.2 l := h.2 _ hl
    simp only [retag,e]
    exact ag_refl _

theorem retagCont (j : Nat) (x : Real) : Cont (retag j x) :=
  fun _ n => ⟨n,fun _ h => agRetag _ _ h⟩

theorem retagTwice (j : Nat) (x : Real) (p : Point) :
    retag j x (retag j x p) = p := by
  apply Prod.ext <;> funext i
  · by_cases e : i/2 = j <;> simp [retag,twist,e,xor_cancel']
  · by_cases e : i = j <;> simp [retag,e,xor_cancel']

theorem retagSpreads (j : Nat) (x : Real) : Spreads (retag j x) := by
  intro p n
  refine ⟨n, fun q h => ⟨retag j x q, ?_, retagTwice _ _ _⟩⟩
  simpa [retagTwice] using agRetag j x h

theorem retagLocal {n j : Nat} (h : n ≤ j) (x : Real) (p : Point) :
    ag n p (retag j x p) := by
  constructor
  · intro i hi
    have e : i/2 ≠ j := by omega
    simp only [retag,twist,if_neg e]
    exact ag_refl _
  · intro i hi
    have e : i ≠ j := by omega
    simp only [retag,if_neg e]
    exact ag_refl _

theorem retagPreserves (j : Nat) (x : Real) (p : Point) :
    translated (retag j x p) = translated p := by
  funext i l
  by_cases e : i/2 = j
  · simp only [translated,retag,twist,e,if_pos,add]
    cases p.1 i l <;> cases (p.2 j).val l <;> cases x l <;> rfl
  · simp [translated,retag,twist,e]

/-- Either entry and its translate recover the label. To force an upper
bound for the meet, truncate the first entry while leaving the second
entry and the label fixed. -/
theorem rowComparison (M : Model) (i : Nat) :
    Generic (fun p : Point => rowMeet M i p.1 (translated p) (p.2 i).val) := by
  have even : 2*i/2=i := by omega
  have odd : (2*i+1)/2=i := by omega
  have below (p : Point) (k : Nat) (e : k/2=i) :
      M.le (p.2 i).val (join (p.1 k) (translated p k)) := by
    have h := M.add (p.1 k) (translated p k)
    unfold translated at *
    rw [e,xor_cancel] at h
    rw [e]
    exact h
  refine perturbMeet (C := fun p : Point => (p.2 i).val)
    (joinCont ((cont_eval (2*i)).comp cont_fst) ((cont_eval (2*i)).comp translatedCont))
    (joinCont ((cont_eval (2*i+1)).comp cont_fst) ((cont_eval (2*i+1)).comp translatedCont))
    (fun p => ⟨below p _ even,below p _ odd⟩) ?_
  intro p n
  let f : Real := fun l => if l < n then p.1 (2*i) l else false
  let q : Point := (fun k => if k = 2*i then f else p.1 k,p.2)
  refine ⟨q,⟨?_,ag_refl _⟩,?_,?_⟩
  · intro k _ l hl
    change p.1 k l = q.1 k l
    by_cases e : k = 2*i <;> simp [q,e,f,hl]
  · simp [q,translated]
  · have fin : M.le f (p.2 i).val :=
      M.finite ⟨n, fun l hl => if_neg (by omega)⟩ _
    simpa [q,translated,even] using M.lub fin (addBelow M fin (M.refl _))

end Sep.Lifting
