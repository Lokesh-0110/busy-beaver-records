import Separation.Dense
import Separation.LiftMeet

/-!
# Borel choices of representatives

The target's independent columns allow countably many Borel guesses for
the image of one source real. Five well-chosen guesses suffice to determine
an entire generic list in degree. We use one for the first entry and two for each
of the two alternating pairings.
-/
namespace Sep.Lifting

variable {α : Type} [Space α] {a : Codec} {E P : Model}

theorem selectMeas {p : Nat → α → Prop} {f : Nat → α → Real}
    (test : ∀ i, Borel (p i)) (val : ∀ i, Meas (f i)) :
    Meas (fun x => f (pick fun i => p i x) x) := by
  have hb (i : Nat) : Borel (fun x => pick (fun j => p j x) = i) := by
    exact (((test i).and (Borel.all fun j => (Borel.const (j < i)).imp (test j).neg)).or
      ((Borel.const (i = 0)).and (Borel.all fun j => (test j).neg))).congr
      (fun x => (pick_iff (p := fun j => p j x) (i := i)).symm)
  intro A hA
  apply (Borel.ex fun i => (hb i).and (val i hA)).congr
  intro x
  constructor
  · rintro ⟨i,hi,hh⟩
    simp only [hi]
    exact hh
  · exact fun h => ⟨_,rfl,h⟩

/-- A common lower bound is the output of a reduction from the first
argument. Testing those countably many outputs suffices to check whether
the proposed meet dominates every lower bound. -/
theorem borelMeet (M : Model) {x y z : α → Real} (hx : Meas x) (hy : Meas y) (hz : Meas z) :
    Borel (fun u => M.Meet (x u) (y u) (z u)) := by
  have hv (i : Nat) := (M.cont i).meas.comp hx
  apply ((Meas.le M hz hx).and ((Meas.le M hz hy).and (Borel.all fun i =>
    (Meas.le M (hv i) hy).imp (Meas.le M (hv i) hz)))).congr
  intro u
  constructor
  · rintro ⟨h,k,g⟩
    refine ⟨h,k,?_⟩
    rintro _ ⟨i,rfl⟩ hy'
    exact g i hy'
  · rintro ⟨h,k,g⟩
    exact ⟨h,k,fun i => g _ ⟨i,rfl⟩⟩

theorem meetUnique (M : Model) {x y z w : Real} (h : M.Meet x y z) (g : M.Meet x y w) :
    M.Equiv z w := ⟨g.2.2 _ h.1 h.2.1,h.2.2 _ g.1 g.2.1⟩

noncomputable def meetRep (M : Model) (x y : Real) :=
  M.run (pick fun i => M.Meet x y (M.run i x)) x

theorem meetRepMeas (M : Model) {x y : α → Real} (hx : Meas x) (hy : Meas y) :
    Meas (fun u => meetRep M (x u) (y u)) :=
  selectMeas (f := fun i u => M.run i (x u))
    (fun i => borelMeet M hx hy ((M.cont i).meas.comp hx))
    (fun i => (M.cont i).meas.comp hx)

theorem meetRepSpec (M : Model) {x y z : Real} (h : M.Meet x y z) :
    M.Equiv (meetRep M x y) z := by
  obtain ⟨i,hi⟩ := h.1
  apply meetUnique M _ h
  exact pick_spec (p := fun j => M.Meet x y (M.run j x)) ⟨i,by simpa only [hi] using h⟩

theorem eqRefl (M : Model) (x : Real) : M.Equiv x x := ⟨M.refl _,M.refl _⟩

theorem eqSymm {M : Model} {x y : Real} (h : M.Equiv x y) : M.Equiv y x :=
  ⟨h.2,h.1⟩

theorem eqTrans {M : Model} {x y z : Real} (h : M.Equiv x y) (k : M.Equiv y z) :
    M.Equiv x z := ⟨M.trans h.1 k.1,M.trans k.2 h.2⟩

theorem eqJoin {M : Model} {x y x' y' : Real} (h : M.Equiv x x') (k : M.Equiv y y') :
    M.Equiv (join x y) (join x' y') :=
  ⟨M.lub (M.trans h.1 (M.left _ _)) (M.trans k.1 (M.right _ _)),
    M.lub (M.trans h.2 (M.left _ _)) (M.trans k.2 (M.right _ _))⟩

/-- The same guessed index recovers every bit of an image real. -/
theorem guesses (iso : Iso E P) (p : ArrayOps P a) :
    ∃ f : Nat → Real → Real, (∀ i, Meas (f i)) ∧ ∀ x, ∃ i, f i x = iso.f x := by
  classical
  obtain ⟨r,hr⟩ := independent p
  obtain ⟨b,hb,kb⟩ := iso.onto r
  obtain ⟨A,hA⟩ := Classical.axiomOfChoice (fun i => iso.onto (column a r i))
  let f : Nat → Real → Real := fun e x i => decide (E.le (A i) (E.run e (join b x)))
  refine ⟨f,fun e => Meas.bits fun i => ?_,fun x => ?_⟩
  · exact (Meas.le E (Meas.const (A i))
      ((E.cont e).meas.comp ((Meas.const b).join cont_id.meas))).congr
      (fun _ => by simp [f])
  obtain ⟨w,hw,kw⟩ := iso.onto (mask a r (iso.f x))
  have le : E.le w (join b x) :=
    iso.iff.mp (P.trans hw (P.trans (p.mask r (iso.f x))
      (P.trans (eqJoin (M := P) ⟨kb,hb⟩ (eqRefl P (iso.f x))).1 (iso.mapJoin b x).2)))
  obtain ⟨e,he⟩ := le
  refine ⟨e, ?_⟩
  funext i
  have h : E.le (A i) w ↔ P.le (column a r i) (mask a r (iso.f x)) :=
    ⟨fun h => P.trans (hA i).2 (P.trans (iso.iff.mpr h) hw),
      fun h => iso.iff.mp (P.trans (hA i).1 (P.trans h kw))⟩
  apply Bool.eq_iff_iff.mpr
  simp only [f,he,decide_eq_true_eq]
  exact h.trans (hr _ _)

/-- One seed for the initial entry, two seeds for each parity. -/
private def seedD (a : Codec) (j q : Nat) :=
  a.fst (if q = 0 then a.fst (a.snd j) else a.snd (a.snd j))

private def seedH (a : Codec) (j q : Nat) :=
  a.snd (if q = 0 then a.fst (a.snd j) else a.snd (a.snd j))

private noncomputable def guessList (P : Model) (a : Codec) (f : Nat → Real → Real)
    (j : Nat) (u : Seq) : Seq
  | 0 => f (a.fst j) (u 0)
  | i + 1 => meetRep P
      (join (guessList P a f j u i) (f (seedD a j (i%2)) (D a (i%2) u)))
      (f (seedH a j (i%2)) (H a (i%2) u))

/-- Measurability is used coordinatewise, so no countability assumptions
about the domain of a subsequent substitution will be needed. -/
def MeasSeq (F : α → Seq) := ∀ i, Meas (fun x => F x i)

/-- On a comeager set of lists a single index gives the image degree
of every entry. This claim does not require any regularity of the map
that assigns the successful index to each list. -/
theorem listGuesses (iso : Iso E P) (e : ArrayOps E a)
    {f : Nat → Real → Real} (hf : ∀ j, Meas (f j)) (guess : ∀ x, ∃ j, f j x = iso.f x) :
    ∃ G : Nat → Seq → Seq, (∀ j, MeasSeq (G j)) ∧
      Generic (fun u : Seq => ∃ j, ∀ i, P.Equiv (G j u i) (iso.f (u i))) := by
  refine ⟨guessList P a f, ?_, ?_⟩
  · intro j i
    induction i with
    | zero => exact (hf _).comp (cont_eval 0).meas
    | succ i ih =>
      obtain ⟨hd,hh⟩ := packedCont a (i%2)
      exact meetRepMeas P (ih.join ((hf _).comp hd.meas)) ((hf _).comp hh.meas)
  refine (Generic.all (rowChain e)).mono fun u hu => ?_
  obtain ⟨k,hk⟩ := guess (u 0)
  obtain ⟨d₀,hd₀⟩ := guess (D a 0 u)
  obtain ⟨d₁,hd₁⟩ := guess (D a 1 u)
  obtain ⟨h₀,hh₀⟩ := guess (H a 0 u)
  obtain ⟨h₁,hh₁⟩ := guess (H a 1 u)
  let j := a.pair k (a.pair (a.pair d₀ h₀) (a.pair d₁ h₁))
  refine ⟨j,?_⟩
  intro i
  induction i with
  | zero =>
    simp only [guessList,j,a.left,hk]
    exact eqRefl P _
  | succ i ih =>
    have d : f (seedD a j (i%2)) (D a (i%2) u) = iso.f (D a (i%2) u) := by
      rcases (show i%2 = 0 ∨ i%2 = 1 by omega) with r | r <;>
        simp [seedD,j,r,a.left,a.right,hd₀,hd₁]
    have h : f (seedH a j (i%2)) (H a (i%2) u) = iso.f (H a (i%2) u) := by
      rcases (show i%2 = 0 ∨ i%2 = 1 by omega) with r | r <;>
        simp [seedH,j,r,a.left,a.right,hh₀,hh₁]
    rw [guessList,d,h]
    exact meetRepSpec P (P.meet_congr
      (eqTrans (iso.mapJoin _ _) (eqJoin (eqSymm ih) (eqRefl P _)))
      (eqRefl P _) (eqRefl P _) (iso.mapMeet (hu i)))

end Sep.Lifting
