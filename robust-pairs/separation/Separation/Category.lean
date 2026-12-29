import Separation.Space

/-!
# Category on spaces with agreement balls

We use the dense-open definition of comeagerness. Fusion and the Baire
property work even for uncountable alphabets. Only the category quantifier
uses a countable dense sequence in the space being quantified over.
-/
namespace Sep

variable {α β : Type} [Space α] [Space β]
variable {P Q : α → Prop} {x y : α} {n m : Nat}

/-- An open predicate meeting every ball. -/
def DenseOpen (P : α → Prop) : Prop := IsOpen P ∧ ∀ x n, ∃ y, ag n x y ∧ P y

/-- A predicate holding on a countable intersection of dense open sets. -/
def Generic (P : α → Prop) : Prop :=
  ∃ D : Nat → α → Prop, (∀ i, DenseOpen (D i)) ∧ ∀ y, (∀ i, D i y) → P y

/-- Comeager on the ball of points agreeing with `x` to depth `n`. -/
def Gen (x : α) (n : Nat) (P : α → Prop) : Prop :=
  Generic (fun y => ag n x y → P y)

section BorelOperations

theorem Borel.congr (h : Borel P) (e : ∀ x, P x ↔ Q x) : Borel Q :=
  (funext fun x => propext (e x) : P = Q) ▸ h

theorem Borel.or (h : Borel P) (k : Borel Q) : Borel (fun x => P x ∨ Q x) := by
  have b : ∀ i : Nat, Borel (if i = 0 then P else Q) := by
    intro i
    split <;> assumption
  refine (Borel.ex b).congr ?_
  intro x
  constructor
  · rintro ⟨i, hi⟩
    split at hi
    · exact .inl hi
    · exact .inr hi
  · rintro (hx | hx)
    · exact ⟨0, hx⟩
    · exact ⟨1, hx⟩

theorem Borel.and (h : Borel P) (k : Borel Q) : Borel (fun x => P x ∧ Q x) := by
  refine (h.neg.or k.neg).neg.congr ?_
  intro x
  simp

theorem Borel.imp (h : Borel P) (k : Borel Q) : Borel (fun x => P x → Q x) := by
  refine (h.and k.neg).neg.congr ?_
  intro x
  simp

theorem Borel.iff (h : Borel P) (k : Borel Q) : Borel (fun x => P x ↔ Q x) :=
  ((h.imp k).and (k.imp h)).congr fun _ => ⟨fun a => ⟨a.1, a.2⟩, fun a => ⟨a.1, a.2⟩⟩

theorem Borel.all {A : Nat → α → Prop} (h : ∀ i, Borel (A i)) :
    Borel (fun x => ∀ i, A i x) := by
  refine (Borel.ex (fun i => (h i).neg)).neg.congr ?_
  intro x
  simp

theorem Borel.const (p : Prop) : Borel (fun _ : α => p) :=
  .basic fun _ h => ⟨0, fun _ _ => h⟩

theorem Borel.preimage {f : β → α} (h : Borel P) (hf : Cont f) :
    Borel (fun y => P (f y)) := by
  induction h with
  | basic hp =>
    apply Borel.basic
    intro y hy
    obtain ⟨n, hn⟩ := hp (f y) hy
    obtain ⟨m, hm⟩ := hf y n
    exact ⟨m, fun z hz => hn (f z) (hm z hz)⟩
  | neg _ ih => exact ih.neg
  | ex _ ih => exact Borel.ex ih

theorem Borel.ball (x : α) (n : Nat) : Borel (fun y => ag n x y) :=
  .basic fun _ h => ⟨n, fun _ k => ag_trans h k⟩

private theorem open_ne {f g : α → β} (hf : Cont f) (hg : Cont g) :
    IsOpen (fun x => f x ≠ g x) := by
  intro x hx
  obtain ⟨n, hn⟩ := Classical.not_forall.mp (fun h => hx (ag_sep h))
  obtain ⟨a, ha⟩ := hf x n
  obtain ⟨b, hb⟩ := hg x n
  refine ⟨max a b, fun y hy e => hn ?_⟩
  have l := ha y (ag_mono (Nat.le_max_left a b) hy)
  have r := hb y (ag_mono (Nat.le_max_right a b) hy)
  rw [e] at l
  exact ag_trans l (ag_symm r)

theorem Borel.eq {f g : α → β} (hf : Cont f) (hg : Cont g) :
    Borel (fun x => f x = g x) :=
  (Borel.basic (open_ne hf hg)).neg.congr fun _ => Classical.not_not

end BorelOperations

theorem DenseOpen.and (h : DenseOpen P) (k : DenseOpen Q) :
    DenseOpen (fun x => P x ∧ Q x) := by
  constructor
  · intro x hx
    obtain ⟨a, ha⟩ := h.1 x hx.1
    obtain ⟨b, hb⟩ := k.1 x hx.2
    exact ⟨max a b, fun y hy => ⟨ha y (ag_mono (Nat.le_max_left a b) hy),
      hb y (ag_mono (Nat.le_max_right a b) hy)⟩⟩
  · intro x n
    obtain ⟨y, hy, py⟩ := h.2 x n
    obtain ⟨m, hm⟩ := h.1 y py
    obtain ⟨z, hz, qz⟩ := k.2 y (max n m)
    exact ⟨z, ag_trans hy (ag_mono (Nat.le_max_left n m) hz),
      hm z (ag_mono (Nat.le_max_right n m) hz), qz⟩

private theorem denseOpen_finite {D : Nat → α → Prop} (h : ∀ i, DenseOpen (D i)) (n : Nat) :
    DenseOpen (fun y => ∀ i, i ≤ n → D i y) := by
  induction n with
  | zero => simpa using h 0
  | succ n ih =>
    have e : (fun y => ∀ i, i ≤ n + 1 → D i y) =
        (fun y => (∀ i, i ≤ n → D i y) ∧ D (n + 1) y) := by
      funext y
      apply propext
      constructor
      · intro h
        exact ⟨fun i hi => h i (Nat.le_succ_of_le hi), h _ (Nat.le_refl _)⟩
      · intro h i hi
        rcases Nat.eq_or_lt_of_le hi with rfl | lt
        · exact h.2
        · exact h.1 i (Nat.le_of_lt_succ lt)
    rw [e]
    exact ih.and (h _)

theorem Generic.mono (h : Generic P) (k : ∀ y, P y → Q y) : Generic Q := by
  obtain ⟨D, hd, hp⟩ := h
  exact ⟨D, hd, fun x hx => k x (hp x hx)⟩

theorem DenseOpen.generic (h : DenseOpen P) : Generic P :=
  ⟨fun _ => P, fun _ => h, fun _ hp => hp 0⟩

theorem Generic.of_forall (h : ∀ x, P x) : Generic P := by
  have t : DenseOpen (fun _ : α => True) :=
    ⟨fun _ _ => ⟨0, fun _ _ => trivial⟩, fun x n => ⟨x, ag_refl x, trivial⟩⟩
  exact t.generic.mono fun x _ => h x

theorem Generic.and (h : Generic P) (k : Generic Q) : Generic (fun y => P y ∧ Q y) := by
  obtain ⟨D, hd, hp⟩ := h
  obtain ⟨E, he, hq⟩ := k
  exact ⟨fun i x => D i x ∧ E i x, fun i => (hd i).and (he i),
    fun x hx => ⟨hp x (fun i => (hx i).1), hq x (fun i => (hx i).2)⟩⟩

theorem Generic.all {A : Nat → α → Prop} (h : ∀ i, Generic (A i)) :
    Generic (fun x => ∀ i, A i x) := by
  unfold Generic at h
  obtain ⟨D, hd⟩ := Classical.axiomOfChoice h
  -- Intersect the finite diagonal of conditions with i + j = n at stage n.
  refine ⟨fun n x => ∀ i, i ≤ n → D i (n - i) x,
    fun n => denseOpen_finite (fun i => (hd i).1 (n - i)) n, ?_⟩
  intro x hx i
  apply (hd i).2 x
  intro j
  simpa using hx (j + i) i (Nat.le_add_left i j)

theorem Generic.atBall (h : Generic P) (x : α) (n : Nat) : Gen x n P :=
  h.mono (fun _ hp _ => hp)

private def interior (P : α → Prop) (x : α) := ∃ n, ∀ y, ag n x y → P y

private theorem open_interior (P : α → Prop) : IsOpen (interior P) := by
  rintro x ⟨n, hn⟩
  exact ⟨n, fun _ hy => ⟨n, fun z hz => hn z (ag_trans hy hz)⟩⟩

/-- A generic point of a closed set lies in its interior. -/
theorem Generic.persistence (h : IsOpen (fun x => ¬ P x)) :
    Generic (fun x => P x → ∃ n, ∀ y, ag n x y → P y) := by
  have d : DenseOpen (fun x => ¬ P x ∨ interior P x) := by
    constructor
    · rintro x (notp | intp)
      · obtain ⟨n, hn⟩ := h x notp
        exact ⟨n, fun y hy => .inl (hn y hy)⟩
      · obtain ⟨n, hn⟩ := open_interior P x intp
        exact ⟨n, fun y hy => .inr (hn y hy)⟩
    · intro x n
      by_cases h : ∃ y, ag n x y ∧ ¬ P y
      · obtain ⟨y, hy, hp⟩ := h
        exact ⟨y, hy, .inl hp⟩
      · exact ⟨x, ag_refl x, .inr ⟨n, fun y hy =>
          Classical.byContradiction fun np => h ⟨y, hy, np⟩⟩⟩
  exact d.generic.mono (fun _ h hp => h.resolve_left (fun np => np hp))

theorem Generic.eq_persists {f g : α → β} (hf : Cont f) (hg : Cont g) :
    Generic (fun x => f x = g x → ∃ n, ∀ y, ag n x y → f y = g y) :=
  persistence (open_ne hf hg)

theorem Gen.monoOn (h : Gen x n P) (k : ∀ y, ag n x y → P y → Q y) : Gen x n Q :=
  Generic.mono h (fun y hp hy => k y hy (hp hy))

theorem Gen.mono (h : Gen x n P) (k : ∀ y, P y → Q y) : Gen x n Q :=
  h.monoOn (fun y _ => k y)

theorem Gen.of_forall (h : ∀ y, ag n x y → P y) : Gen x n P :=
  Generic.of_forall h

theorem Gen.and (h : Gen x n P) (k : Gen x n Q) : Gen x n (fun y => P y ∧ Q y) :=
  Generic.mono (Generic.and h k) (fun _ hk hy => ⟨hk.1 hy, hk.2 hy⟩)

theorem Gen.all {A : Nat → α → Prop} (h : ∀ i, Gen x n (A i)) :
    Gen x n (fun y => ∀ i, A i y) :=
  Generic.mono (Generic.all h) (fun _ hall hy i => hall i hy)

theorem Gen.sub (h : Gen x n P) (e : ag n x y) (le : n ≤ m) : Gen y m P :=
  Generic.mono h (fun _ hp hz => hp (ag_trans e (ag_mono le hz)))

/-- Baire category by fusion. At stage i the next ball is chosen wholly inside
the ith open set, increasing depth by at least one. -/
private theorem fusion {D : Nat → α → Prop} (h : ∀ i, DenseOpen (D i)) (x : α) (n : Nat) :
    ∃ y, ag n x y ∧ ∀ i, D i y := by
  have step_ex (i : Nat) (s : Nat × α) : ∃ t : Nat × α,
      s.1 + 1 ≤ t.1 ∧ ag s.1 s.2 t.2 ∧ ∀ z, ag t.1 t.2 z → D i z := by
    obtain ⟨y, hy, dy⟩ := (h i).2 s.2 s.1
    obtain ⟨m, hm⟩ := (h i).1 y dy
    exact ⟨(max (s.1 + 1) m, y), Nat.le_max_left _ _, hy,
      fun z hz => hm z (ag_mono (Nat.le_max_right _ _) hz)⟩
  let f : Nat → Nat × α := Nat.rec (motive := fun _ => Nat × α)
    (n, x) (fun i s => Classical.choose (step_ex i s))
  have step (i : Nat) : (f i).1 + 1 ≤ (f (i+1)).1 ∧ ag (f i).1 (f i).2 (f (i+1)).2 ∧
      ∀ z, ag (f (i+1)).1 (f (i+1)).2 z → D i z :=
    Classical.choose_spec (step_ex i (f i))
  have depth (i : Nat) : i ≤ (f i).1 := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.le_trans (Nat.succ_le_succ ih) (step i).1
  have nested (i j : Nat) (hij : i ≤ j) :
      (f i).1 ≤ (f j).1 ∧ ag (f i).1 (f i).2 (f j).2 := by
    induction hij with
    | refl => exact ⟨Nat.le_refl _, ag_refl _⟩
    | @step j _ ih =>
      exact ⟨Nat.le_trans ih.1 (Nat.le_of_lt (step j).1),
        ag_trans ih.2 (ag_mono ih.1 (step j).2.1)⟩
  obtain ⟨y, hy⟩ := Space.complete (fun i => (f i).2)
    (fun i j hij => ag_mono (depth i) (nested i j hij).2)
  have mem (i : Nat) : ag (f i).1 (f i).2 y :=
    ag_trans (nested i (f i).1 (depth i)).2 (hy (f i).1)
  exact ⟨y, by simpa [f] using mem 0, fun i => (step i).2.2 y (mem (i+1))⟩

theorem Gen.exists (h : Gen x n P) : ∃ y, ag n x y ∧ P y := by
  obtain ⟨D, hd, hp⟩ := h
  obtain ⟨y, hy, dy⟩ := fusion hd x n
  exact ⟨y, hy, hp y dy hy⟩

private theorem Gen.consistent (h : Gen x n P) (g : Gen x n (fun y => ¬ P y)) : False := by
  obtain ⟨_, _, hp, hn⟩ := (h.and g).exists
  exact hn hp

/-- A Borel predicate agrees with an open one on a comeager set. -/
theorem Borel.baire (b : Borel P) :
    ∃ U, IsOpen U ∧ Generic (fun x => P x ↔ U x) := by
  induction b with
  | @basic P hp => exact ⟨P, hp, Generic.of_forall fun _ => Iff.rfl⟩
  | @neg P _ ih =>
    obtain ⟨U, hu, e⟩ := ih
    have hc : IsOpen (fun x => ¬ ¬ U x) := by
      intro x hx
      obtain ⟨n, hn⟩ := hu x (Classical.not_not.mp hx)
      exact ⟨n, fun y hy => Classical.not_not.mpr (hn y hy)⟩
    refine ⟨interior (fun x => ¬ U x), open_interior _, ?_⟩
    refine (e.and (Generic.persistence hc)).mono ?_
    intro x hx
    constructor
    · intro np
      exact hx.2 (fun u => np (hx.1.mpr u))
    · rintro ⟨_, hn⟩ p
      exact hn x (ag_refl _) (hx.1.mp p)
  | @ex A _ ih =>
    obtain ⟨U, hu⟩ := Classical.axiomOfChoice ih
    refine ⟨fun x => ∃ i, U i x, ?_, ?_⟩
    · rintro x ⟨i, hi⟩
      obtain ⟨n, hn⟩ := (hu i).1 x hi
      exact ⟨n, fun y hy => ⟨i, hn y hy⟩⟩
    · exact (Generic.all (fun i => (hu i).2)).mono fun _ e => exists_congr e

/-- A nonmeager Borel set is comeager in some smaller ball. -/
theorem Borel.regular (b : Borel P) (h : ¬ Gen x n (fun z => ¬ P z)) :
    ∃ y m, ag n x y ∧ n ≤ m ∧ Gen y m P := by
  obtain ⟨U, hu, e⟩ := b.baire
  have point : ∃ y, ag n x y ∧ U y := by
    apply Classical.byContradiction
    intro none
    exact h ((e.atBall x n).monoOn fun y hy eq hp => none ⟨y, hy, eq.mp hp⟩)
  obtain ⟨y, hy, uy⟩ := point
  obtain ⟨m, hm⟩ := hu y uy
  exact ⟨y, max n m, hy, Nat.le_max_left _ _,
    (e.atBall y _).monoOn fun z hz eq => eq.mpr (hm z (ag_mono (Nat.le_max_right _ _) hz))⟩

theorem Borel.failure (b : Borel P) (h : ¬ Gen x n P) :
    ∃ y m, ag n x y ∧ n ≤ m ∧ Gen y m (fun z => ¬ P z) :=
  b.neg.regular (fun hn => h (hn.mono fun _ => Classical.not_not.mp))

theorem Gen.cover {A : Nat → α → Prop} (h : Gen x n (fun z => ∃ i, A i z))
    (b : ∀ i, Borel (A i)) : ∃ i y m, ag n x y ∧ n ≤ m ∧ Gen y m (A i) := by
  apply Classical.byContradiction
  intro none
  have each (i : Nat) : Gen x n (fun z => ¬ A i z) :=
    Classical.byContradiction fun hn => none ⟨i, (b i).regular hn⟩
  exact h.consistent ((Gen.all each).mono fun _ e => not_exists.mpr e)

/-- Meagerness of a Borel section in a fixed ball is Borel in the parameter.
In the complement step a countable base suffices to detect a subball on
which the original section is meager. -/
private theorem borel_meager [DenseSeq β] {R : α × β → Prop}
    (h : Borel R) (y : β) (n : Nat) :
    Borel (fun x => Gen y n (fun z => ¬ R (x, z))) := by
  induction h generalizing y n with
  | @basic R hr =>
    have ho : IsOpen (fun x => ∃ z, ag n y z ∧ R (x, z)) := by
      rintro x ⟨z, hz, hrz⟩
      obtain ⟨m, hm⟩ := hr (x, z) hrz
      exact ⟨m, fun u hu => ⟨z, hz, hm (u, z) ⟨hu, ag_refl z⟩⟩⟩
    refine (Borel.basic ho).neg.congr ?_
    intro x
    constructor
    · intro none
      exact Gen.of_forall (fun z hz hrz => none ⟨z, hz, hrz⟩)
    · rintro g ⟨z, hz, hrz⟩
      obtain ⟨m, hm⟩ := hr (x, z) hrz
      obtain ⟨w, hw, hn⟩ := (g.sub hz (Nat.le_max_left n m)).exists
      exact hn (hm (x, w) ⟨ag_refl x, ag_mono (Nat.le_max_right n m) hw⟩)
  | @neg R b ih =>
    let s : Nat → β := DenseSeq.seq
    have key : Borel (fun x => ∃ m i, (n ≤ m ∧ ag n y (s i)) ∧
        Gen (s i) m (fun z => ¬ R (x, z))) :=
      Borel.ex fun m => Borel.ex fun i =>
        (Borel.const (n ≤ m ∧ ag n y (s i))).and (ih (s i) m)
    refine key.neg.congr ?_
    intro x
    have sec : Borel (fun z => R (x, z)) :=
      b.preimage (f := fun z => (x, z)) fun _ m => ⟨m, fun _ hu => ⟨ag_refl x, hu⟩⟩
    constructor
    · intro none
      have g : Gen y n (fun z => R (x, z)) := by
        apply Classical.byContradiction
        intro fail
        obtain ⟨w, m, hw, le, gw⟩ := sec.failure fail
        obtain ⟨i, hi⟩ := DenseSeq.dense w m
        exact none ⟨m, i, ⟨le, ag_trans hw (ag_mono le hi)⟩, gw.sub hi (Nat.le_refl m)⟩
      exact g.mono (fun _ => Classical.not_not.mpr)
    · rintro g ⟨m, i, ⟨le, hi⟩, gi⟩
      exact gi.consistent (g.sub hi le)
  | @ex A _ ih =>
    refine (Borel.all (fun i => ih i y n)).congr ?_
    intro x
    exact ⟨fun g => (Gen.all g).mono (fun _ => not_exists.mpr),
      fun g i => g.mono fun _ e => not_exists.mp e i⟩

/-- The category quantifier over a second-countable space preserves Borelness. -/
theorem Borel.category [DenseSeq β] {R : α × β → Prop} (h : Borel R) (y : β) (n : Nat) :
    Borel (fun x => Gen y n (fun z => R (x, z))) := by
  refine (borel_meager h.neg y n).congr ?_
  intro x
  exact ⟨fun g => g.mono fun _ => Classical.not_not.mp,
         fun g => g.mono fun _ => Classical.not_not.mpr⟩

end Sep
