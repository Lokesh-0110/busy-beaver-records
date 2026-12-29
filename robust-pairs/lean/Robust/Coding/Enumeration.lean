import Robust.Coding.Search
import Robust.Coding.Relations

/-!
# Countability and bounds

Numbered two-sided searches cover each principal ideal. Conversely a
single oracle can store the columns of a countable list of languages.
These two facts turn the countability condition for relation coding into
a condition on coordinate bounds, which may all be different.
-/

namespace Robust.Coding

/-- A cover of a principal ideal by a sequence. Programs failing to
decide a language may contribute arbitrary values to the sequence. -/
theorem enum_below (b : D) : ∃ E : Nat → D, ∀ x, le x b → ∃ i, E i = x := by
  obtain ⟨B,rfl⟩ := ord.exists_deg b
  refine ⟨fun e => deg (below B e), ?_⟩
  intro x h
  obtain ⟨X,rfl⟩ := ord.exists_deg x
  obtain ⟨e,he⟩ := below_surj (W := X) (B := B) h
  exact ⟨e, congrArg deg he⟩

/-- A fixed column can be read by a single query with the column number
hard-coded. -/
theorem bounds : Bounds := by
  intro a
  have reps : ∀ i, ∃ A, deg A = a i := fun i => ord.exists_deg (a i)
  let A := fun i => Classical.choose (reps i)
  let B : Lang := fun z => A (left z).length (right z)
  refine ⟨deg B, ?_⟩
  intro i
  have hi : deg (A i) = a i := Classical.choose_spec (reps i)
  rw [← hi]
  have h : F B (fun w => B (encode (List.replicate i false) w 0)) :=
    .comp .ask (.comp (g := fun w => (List.replicate i false,w)) (.enc 0) (.pair (.const _) .ident))
  have eq : A i = fun w => B (encode (List.replicate i false) w 0) := by
    funext w
    simp [B]
  exact TRed.of_PRed (h.congrFn eq)

/-- Any relation whose three projections are bounded is countable. -/
theorem bounded_countable (P : D → D → D → Prop) {a b c : D}
    (bound : ∀ x y z, P x y z → le x a ∧ le y b ∧ le z c) :
    CountableRelation P := by
  obtain ⟨A,ha⟩ := enum_below a
  obtain ⟨B,hb⟩ := enum_below b
  obtain ⟨C,hc⟩ := enum_below c
  refine ⟨fun n => A (unpair n).1, fun n => B (unpair (unpair n).2).1,
    fun n => C (unpair (unpair n).2).2, ?_⟩
  intro x y z h
  obtain ⟨hx,hy,hz⟩ := bound x y z h
  obtain ⟨i,rfl⟩ := ha _ hx
  obtain ⟨j,rfl⟩ := hb _ hy
  obtain ⟨k,rfl⟩ := hc _ hz
  exact ⟨joinNat i (joinNat j k), by simp⟩

section
variable (ac : ACodes) (markers : ∀ b, ∃ c, Markers b c)
include ac markers

/-- All and only countable ternary relations are decoded. -/
theorem countable_iff_coded (P : D → D → D → Prop) :
    CountableRelation P ↔
      ∃ p, ∀ x y z, ternaryFormula.Holds le (RelationFormula.bind p x y z) ↔ P x y z :=
  ternary_iff ac bounds markers enum_below P

/-- The three domains can be unrelated, as for a graph on two domains
whose values lie in a third one. -/
theorem bounded_ternary (P : D → D → D → Prop) {a b c : D}
    (bound : ∀ x y z, P x y z → le x a ∧ le y b ∧ le z c) :
    ∃ p, ∀ x y z, ternaryFormula.Holds le (RelationFormula.bind p x y z) ↔ P x y z :=
  (countable_iff_coded ac markers P).mp (bounded_countable P bound)

/-- Repeating the second argument gives a binary decoder. -/
theorem bounded_binary (P : D → D → Prop) {a b : D}
    (bound : ∀ x y, P x y → le x a ∧ le y b) :
    ∃ p, ∀ x y, ternaryFormula.Holds le (RelationFormula.bind p x y y) ↔ P x y := by
  obtain ⟨p,hp⟩ := bounded_ternary ac markers (a := a) (b := b) (c := b)
    (fun x y z => P x y ∧ y = z) (by
      rintro x y _ ⟨h,rfl⟩
      obtain ⟨hx,hy⟩ := bound x y h
      exact ⟨hx,hy,hy⟩)
  exact ⟨p, fun x y => (hp x y y).trans ⟨And.left, fun h => ⟨h,rfl⟩⟩⟩

/-- The diagonal gives a unary decoder for every subset of a bounded
domain, including noncomputable subsets. -/
theorem bounded_unary (P : D → Prop) {a : D}
    (bound : ∀ x, P x → le x a) :
    ∃ p, ∀ x, ternaryFormula.Holds le (RelationFormula.bind p x x x) ↔ P x := by
  obtain ⟨p,hp⟩ := bounded_binary ac markers (a := a) (b := a)
    (fun x y => P x ∧ x = y) (by
      rintro x _ ⟨h,rfl⟩
      exact ⟨bound x h,bound x h⟩)
  exact ⟨p, fun x => (hp x x).trans ⟨And.left, fun h => ⟨h,rfl⟩⟩⟩

/-- For a map defined on a bounded domain, even a bound on its range
can be obtained from the enumeration. -/
theorem bounded_graph (P : D → Prop) {a : D} (bound : ∀ x, P x → le x a)
    (f : D → D) :
    ∃ p, ∀ x y, ternaryFormula.Holds le (RelationFormula.bind p x y y) ↔
      P x ∧ f x = y := by
  obtain ⟨A,ha⟩ := enum_below a
  obtain ⟨b,hb⟩ := bounds (fun i => f (A i))
  apply bounded_binary ac markers (a := a) (b := b)
  rintro x _ ⟨hx,rfl⟩
  obtain ⟨i,rfl⟩ := ha _ (bound x hx)
  exact ⟨bound _ hx,hb i⟩

end
end Robust.Coding
