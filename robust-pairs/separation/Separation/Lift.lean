import Separation.LiftCompare
import Separation.LiftGuess

/-!
# Lifting an arbitrary degree isomorphism to a Borel map

We use the countable family of guesses twice. First, on generic pairs of
lists, we can fix the guesses on a smaller open box. A free row then lets
us compare a list to its translate, for any prescribed real. Second, we
test the original single-real guesses against this comparison. Only the
second step uses a category quantifier with parameters.
-/
namespace Sep
namespace Lifting

variable {α : Type} [Space α] {E P : Model}

theorem borelEquiv (P : Model) {f g : α → Real} (hf : Meas f) (hg : Meas g) :
    Borel (fun u => P.Equiv (f u) (g u)) :=
  (Meas.le P hf hg).and (Meas.le P hg hf)

theorem borelRow (P : Model) (i : Nat) {f g : α → Seq} {h : α → Real}
    (hf : MeasSeq f) (hg : MeasSeq g) (hh : Meas h) :
    Borel (fun u => rowMeet P i (f u) (g u) (h u)) :=
  borelMeet P ((hf _).join (hg _)) ((hf _).join (hg _)) hh

theorem MeasSeq.comp {β : Type} [Space β] {f : α → Seq} {g : β → α}
    (hf : MeasSeq f) (hg : Cont g) : MeasSeq (fun x => f (g x)) :=
  fun i => (hf i).comp hg.meas

/-- The meet test reads the image of a label. At a zero label the two
lists agree in the row, so we also require that the two candidate lists
agree there up to mutual reducibility. -/
def test (iso : Iso E P) (A B : Seq → Seq) (p : Point) : Prop :=
  ∀ i, rowMeet P i (A p.1) (B (translated p)) (iso.f (p.2 i).val) ∧
    ((p.2 i).val = (fun _ => false) → ∀ k, k/2 = i →
      P.Equiv (A p.1 k) (B (translated p) k))

theorem borelTest (iso : Iso E P) {A B : Seq → Seq} (ha : MeasSeq A) (hb : MeasSeq B) :
    Borel (test iso A B) := by
  have h : MeasSeq (fun p : Point => A p.1) := ha.comp cont_fst
  have g := hb.comp translatedCont
  exact Borel.all fun i =>
    (borelRow P i h g (labelCont i iso.f).meas).and
      ((Borel.eq (labelCont i id) (cont_const (fun _ => false : Real))).imp
        (Borel.all fun k => (Borel.const (k/2 = i)).imp (borelEquiv P (h k) (g k))))

theorem pass (iso : Iso E P) {A B : Seq → Seq} {p : Point}
    (ha : ∀ i, P.Equiv (A p.1 i) (iso.f (p.1 i)))
    (hb : ∀ i, P.Equiv (B (translated p) i) (iso.f (translated p i)))
    (hm : ∀ i, rowMeet E i p.1 (translated p) (p.2 i).val) :
    test iso A B p := by
  have h (k : Nat) :
      P.Equiv (iso.f (join (p.1 k) (translated p k))) (join (A p.1 k) (B (translated p) k)) :=
    eqTrans (iso.mapJoin _ _) (eqJoin (eqSymm (ha k)) (eqSymm (hb k)))
  intro i
  refine ⟨P.meet_congr (h _) (h _) (eqRefl P _) (iso.mapMeet (hm i)), ?_⟩
  intro he k hk
  have e : translated p k = p.1 k := by
    funext l
    simp [translated,add,hk,he]
  exact eqTrans (ha k) (eqSymm (by simpa only [e] using hb k))

theorem fixPair (iso : Iso E P) {G : Nat → Seq → Seq}
    (hm : ∀ j, MeasSeq (G j))
    (hg : Generic (fun u : Seq => ∃ j, ∀ i, P.Equiv (G j u i) (iso.f (u i)))) :
    ∃ A B p n, MeasSeq A ∧ Gen p n (test iso A B) := by
  have g : Generic (fun p : Point => ∃ j k, test iso (G j) (G k) p) := by
    have a := hg.pull (cont_fst (β := Labels)) fstSpreads
    have b := hg.pull translatedCont translatedSpreads
    refine ((a.and b).and (Generic.all (rowComparison E))).mono ?_
    rintro p ⟨⟨⟨j,hj⟩,⟨k,hk⟩⟩,h⟩
    exact ⟨j,k,pass iso hj hk h⟩
  let p₀ : Point := (fun _ _ => false,fun _ => ⟨fun _ => false⟩)
  obtain ⟨j,p,n,_,_,h⟩ := (g.atBall p₀ 0).cover
    (fun j => Borel.ex fun k => borelTest iso (hm j) (hm k))
  obtain ⟨k,q,m,_,_,h'⟩ := h.cover (fun k => borelTest iso (hm j) (hm k))
  exact ⟨G j,G k,q,m,hm j,h'⟩

/-- The label at position n is unrestricted in a box of depth n.
Retagging that position by XOR with its value changes the label to zero
and leaves the translated list unchanged. -/
private theorem compareOnSlice (iso : Iso E P) {A B : Seq → Seq}
    (n : Nat) (x : Real) (q : Point) (hx : (q.2 n).val = x)
    (first : test iso A B q) (second : test iso A B (retag n x q)) :
    rowMeet P n (A q.1) (A (twist n x q.1)) (iso.f x) := by
  have hz : ((retag n x q).2 n).val = (fun _ => false) := by
    funext l
    simp [retag,add,hx]
  have h (k : Nat) (hk : k/2 = n) :
      P.Equiv (B (translated q) k) (A (twist n x q.1) k) := by
    have h' := (second n).2 hz k hk
    rw [retagPreserves] at h'
    exact eqSymm h'
  have m := (first n).1
  rw [hx] at m
  exact P.meet_congr (eqJoin (eqRefl P _) (h (2*n) (by omega)))
    (eqJoin (eqRefl P _) (h (2*n+1) (by omega))) (eqRefl P _) m

/-- The assertion on the slice depends only on the first list.
A Borel failure on a nonmeager set of lists would persist generically
on a smaller box, contradicting the two tests there. -/
theorem readRow (iso : Iso E P) {A B : Seq → Seq} {p : Point} {n : Nat}
    (ha : MeasSeq A) (good : Gen p n (test iso A B)) (x : Real) :
    Gen p.1 n (fun u => rowMeet P n (A u) (A (twist n x u)) (iso.f x)) := by
  have b := borelRow P n ha (ha.comp ((twistCont n).comp ((cont_const x).pair cont_id)))
    (Meas.const (iso.f x))
  apply Classical.byContradiction
  intro h
  obtain ⟨v,m,hv,hn,bad⟩ := b.failure (x := p.1) (n := n) h
  let s : Labels := fun i => if i = n then ⟨x⟩ else p.2 i
  have hs : ag n p (v,s) := by
    refine ⟨hv, fun i hi => ?_⟩
    simp only [s,if_neg (show i ≠ n by omega)]
    exact ag_refl _
  have g := Generic.and good (Generic.pull good (retagCont n x) (retagSpreads n x))
  have d := Generic.pull bad (cont_fst (β := Labels)) fstSpreads
  obtain ⟨q,hq,⟨a,c⟩,e⟩ := ((g.and d).atBall (v,s) (m+1)).exists
  have hq' : ag n p q := ag_trans hs (ag_mono (by omega) hq)
  have he : s n = q.2 n := hq.2 n (by omega)
  have hx : (q.2 n).val = x := by rw [← he]; simp [s]
  exact e (ag_mono (by omega) hq.1)
    (compareOnSlice iso n x q hx (a hq') (c (ag_trans hq' (retagLocal (Nat.le_refl n) x q))))

end Lifting
open Lifting

/-- Every such degree isomorphism admits a Borel lifting. No measurability
hypothesis on the isomorphism or on its arbitrary representatives is used. -/
theorem Iso.lift {E P : Model} (iso : Iso E P) {a : Codec} (e : ArrayOps E a) (p : ArrayOps P a) :
    ∃ F : Real → Real, Meas F ∧ ∀ x, P.le (F x) (iso.f x) ∧ P.le (iso.f x) (F x) := by
  obtain ⟨f,hf,guess⟩ := guesses iso p
  obtain ⟨G,hG,hg⟩ := listGuesses iso e hf guess
  obtain ⟨A,B,q,n,ha,good⟩ := fixPair iso hG hg
  -- A correct guess passes on a comeager set by readRow. Conversely,
  -- if a guess passes on a comeager set, the two meets coincide on at
  -- least one list, which determines the image degree by uniqueness.
  let check := fun i (x : Real) =>
    Gen q.1 n (fun u => rowMeet P n (A u) (A (twist n x u)) (f i x))
  have hb (i : Nat) : Borel (check i) :=
    (borelRow P n (ha.comp cont_snd) (ha.comp (twistCont n))
      ((hf i).comp cont_fst.meas)).category q.1 n
  refine ⟨_,selectMeas hb hf,fun x => ?_⟩
  have h := readRow iso ha good x
  have ok : ∃ i, check i x := by
    obtain ⟨i,hi⟩ := guess x
    exact ⟨i,by unfold check; rw [hi]; exact h⟩
  have valid := pick_spec (p := fun i => check i x) ok
  obtain ⟨u,_,h₁,h₂⟩ := (Gen.and valid h).exists
  exact meetUnique P h₁ h₂

end Sep
