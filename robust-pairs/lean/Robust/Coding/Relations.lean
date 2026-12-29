import Robust.Coding.Base

/-!
# Coding countable ternary relations in the degree order

A row has three separately tagged entries.  Their join belongs to a fourth
antichain, and it bounds no tagged entry from any other row.  Taking a
greatest lower bound with the common base removes the tag.  Only the
greatest lower bounds used in decoding are required to exist.
-/

namespace Robust.Coding

/-- Thirteen parameters, one base and four antichain codes. -/
structure RelCode where
  base : D
  first : Code
  second : Code
  third : Code
  rows : Code

def IsMeet (b u x : D) : Prop :=
  le x b ∧ le x u ∧ ∀ z, le z b → le z u → le z x

/-- Decode with the pure order.  The strict exclusion of the first tag
from the base also permits an empty code. -/
def Reads (p : RelCode) (x y z : D) : Prop :=
  ∃ u v w t,
    Picks p.first u ∧ Picks p.second v ∧ Picks p.third w ∧ Picks p.rows t ∧
    ¬ le u p.base ∧ le u t ∧ le v t ∧ le w t ∧
    IsMeet p.base u x ∧ IsMeet p.base v y ∧ IsMeet p.base w z

private theorem lo (x y : D) : le x (sup x y) :=
  ((ord.sup_le x y _).mp (ord.le_refl _)).1

private theorem hi (x y : D) : le y (sup x y) :=
  ((ord.sup_le x y _).mp (ord.le_refl _)).2

private theorem unique_meet {b u x y : D} (h : IsMeet b u x) (k : IsMeet b u y) :
    x = y :=
  ord.le_antisymm (k.2.2 x h.1 h.2.1) (h.2.2 y k.1 k.2.1)

private theorem untag {b : D} {c : Nat → D} (mc : Markers b c)
    (n : Nat) {x : D} (hx : le x b) : IsMeet b (sup x (c n)) x :=
  ⟨hx, lo _ _, fun w => mc.2 n x w hx⟩

private theorem index_unique {a T : Nat → D}
    (inside : ∀ i, le (a i) (T i)) (isolated : ∀ i j, le (a i) (T j) → i = j)
    (i j : Nat) (h : le (a i) (a j)) : a i = a j :=
  congrArg a (isolated i j (ord.le_trans h (inside j)))

private theorem isolate {b : D} {c : Nat → D} (mc : Markers b c)
    {T : Nat → D}
    (bound : ∀ j, le (T j) (sup b (sup (c (3*j)) (sup (c (3*j+1)) (c (3*j+2))))))
    {a : Nat → D} (r : Nat) (hr : r < 3)
    (tag : ∀ i, le (c (3*i+r)) (a i)) (i j : Nat) (h : le (a i) (T j)) :
    i = j := by
  apply Classical.byContradiction
  intro hne
  exact mc.1 (3*i+r) (3*j) (3*j+1) (3*j+2) (by omega) (by omega) (by omega)
    (ord.le_trans (tag i) (ord.le_trans h (bound j)))

/-- A single decoder works for the range of any three sequences, with
repetitions in any of the coordinates or even among the triples. -/
theorem code_triples (ac : ACodes) (bounds : Bounds)
    (markers : ∀ b, ∃ c, Markers b c) (X Y Z : Nat → D) :
    ∃ p, ∀ x y z, Reads p x y z ↔ ∃ i, X i = x ∧ Y i = y ∧ Z i = z := by
  obtain ⟨b,hb⟩ := bounds (fun i => sup (X i) (sup (Y i) (Z i)))
  have bx (i) := ((ord.sup_le _ _ _).mp (hb i)).1
  have byz (i) := (ord.sup_le _ _ _).mp ((ord.sup_le _ _ _).mp (hb i)).2
  obtain ⟨c,mc⟩ := markers b
  let A := fun i => sup (X i) (c (3*i))
  let B := fun i => sup (Y i) (c (3*i+1))
  let C := fun i => sup (Z i) (c (3*i+2))
  let T := fun i => sup (A i) (sup (B i) (C i))
  have at₁ (i) : le (A i) (T i) := lo _ _
  have at₂ (i) : le (B i) (T i) := ord.le_trans (lo _ _) (hi _ _)
  have at₃ (i) : le (C i) (T i) := ord.le_trans (hi _ _) (hi _ _)
  have bound (j) : le (T j) (sup b (sup (c (3*j)) (sup (c (3*j+1)) (c (3*j+2))))) := by
    have up := hi b (sup (c (3*j)) (sup (c (3*j+1)) (c (3*j+2))))
    have right := ord.le_trans (hi _ _) up
    refine (ord.sup_le _ _ _).mpr ⟨(ord.sup_le _ _ _).mpr ?_, (ord.sup_le _ _ _).mpr
      ⟨(ord.sup_le _ _ _).mpr ?_, (ord.sup_le _ _ _).mpr ?_⟩⟩
    · exact ⟨ord.le_trans (bx j) (lo _ _), ord.le_trans (lo _ _) up⟩
    · exact ⟨ord.le_trans (byz j).1 (lo _ _), ord.le_trans (lo _ _) right⟩
    · exact ⟨ord.le_trans (byz j).2 (lo _ _), ord.le_trans (hi _ _) right⟩
  have ia := isolate mc bound (a := A) 0 (by decide) (fun _ => hi _ _)
  have ib := isolate mc bound (a := B) 1 (by decide) (fun _ => hi _ _)
  have ic := isolate mc bound (a := C) 2 (by decide) (fun _ => hi _ _)
  obtain ⟨p,hp⟩ := ac A (index_unique at₁ ia)
  obtain ⟨q,hq⟩ := ac B (index_unique at₂ ib)
  obtain ⟨r,hr⟩ := ac C (index_unique at₃ ic)
  obtain ⟨s,hs⟩ := ac T (fun i j h => congrArg T (ia i j (ord.le_trans (at₁ i) h)))
  refine ⟨⟨b,p,q,r,s⟩, ?_⟩
  intro x y z
  constructor
  · rintro ⟨u,v,w,t,hu,hv,hw,ht,_,hut,hvt,hwt,hx,hy,hz⟩
    obtain ⟨i,rfl⟩ := (hp _).mp hu
    obtain ⟨j,rfl⟩ := (hq _).mp hv
    obtain ⟨k,rfl⟩ := (hr _).mp hw
    obtain ⟨l,rfl⟩ := (hs _).mp ht
    have ei := ia i l hut
    have ej := ib j l hvt
    have ek := ic k l hwt
    subst i j k
    exact ⟨l, unique_meet (untag mc _ (bx l)) hx,
      unique_meet (untag mc _ (byz l).1) hy, unique_meet (untag mc _ (byz l).2) hz⟩
  · rintro ⟨i,rfl,rfl,rfl⟩
    refine ⟨A i,B i,C i,T i,(hp _).mpr ⟨i,rfl⟩,(hq _).mpr ⟨i,rfl⟩,
      (hr _).mpr ⟨i,rfl⟩,(hs _).mpr ⟨i,rfl⟩,?_,at₁ i,at₂ i,at₃ i,
      untag mc _ (bx i), untag mc _ (byz i).1, untag mc _ (byz i).2⟩
    intro h
    exact mc.1 (3*i) (3*i+1) (3*i+1) (3*i+1) (by omega) (by omega) (by omega)
      (ord.le_trans (hi _ _) (ord.le_trans h (lo _ _)))

/-- A cover, allowing output triples outside the relation and allowing
the empty relation. -/
def CountableRelation (P : D → D → D → Prop) : Prop :=
  ∃ X Y Z : Nat → D, ∀ x y z, P x y z → ∃ i, X i = x ∧ Y i = y ∧ Z i = z

/-- All countable relations, including the empty one. -/
theorem code_relation (ac : ACodes) (bounds : Bounds)
    (markers : ∀ b, ∃ c, Markers b c) (P : D → D → D → Prop)
    (cnt : CountableRelation P) :
    ∃ p, ∀ x y z, Reads p x y z ↔ P x y z := by
  classical
  obtain ⟨X,Y,Z,h⟩ := cnt
  by_cases hP : ∃ x y z, P x y z
  · obtain ⟨x₀,y₀,z₀,h₀⟩ := hP
    let keep := fun i => P (X i) (Y i) (Z i)
    obtain ⟨p,hp⟩ := code_triples ac bounds markers
      (fun i => if keep i then X i else x₀)
      (fun i => if keep i then Y i else y₀)
      (fun i => if keep i then Z i else z₀)
    refine ⟨p, ?_⟩
    intro x y z
    rw [hp]
    constructor
    · rintro ⟨i,rfl,rfl,rfl⟩
      by_cases k : keep i
      · simpa only [if_pos k] using (show P (X i) (Y i) (Z i) from k)
      · simpa only [if_neg k] using h₀
    · intro hp'
      obtain ⟨i,rfl,rfl,rfl⟩ := h _ _ _ hp'
      exact ⟨i, if_pos hp', if_pos hp', if_pos hp'⟩
  · let p : Code := ⟨X 0, X 0, X 0⟩
    refine ⟨⟨X 0,p,p,p,p⟩, ?_⟩
    intro x y z
    constructor
    · rintro ⟨u,_,_,_,hu,_,_,_,hnu,_⟩
      exact False.elim (hnu hu.1)
    · exact fun hp => False.elim (hP ⟨x,y,z,hp⟩)

namespace RelationFormula

variable {ι : Type}

private def extend (v : ι → D) (a : D) : Option ι → D
  | none => a
  | some i => v i

private def below (w x y : ι) : Formula ι :=
  .all (.imp (.le (some x) none) (.imp (.le (some y) none) (.le (some w) none)))

private theorem below_spec (v : ι → D) (w x y : ι) :
    (below w x y).Holds le v ↔ le (v w) (sup (v x) (v y)) := by
  change (∀ t, le (v x) t → le (v y) t → le (v w) t) ↔ _
  exact ⟨fun h => h _ (lo _ _) (hi _ _),
    fun h t hx hy => ord.le_trans h ((ord.sup_le _ _ _).mpr ⟨hx,hy⟩)⟩

private def hit (g h x : ι) : Formula ι :=
  .ex (.conj (below none (some x) (some g))
    (.conj (below none (some x) (some h)) (.neg (.le none (some x)))))

private theorem hit_spec (v : ι → D) (g h x : ι) :
    (hit g h x).Holds le v ↔ Hit (v g) (v h) (v x) := by
  change (∃ w, (below none (some x) (some g)).Holds le (extend v w) ∧
    (below none (some x) (some h)).Holds le (extend v w) ∧ ¬ le w (v x)) ↔ _
  simp only [below_spec, extend, Hit]

/-- The minimal-hit formula with three parameter variables. -/
def picks (b g h x : ι) : Formula ι :=
  .conj (.le x b) (.conj (hit g h x)
    (.all (.imp (.le none (some x))
      (.imp (hit (some g) (some h) none) (.le (some x) none)))))

theorem picks_spec (v : ι → D) (b g h x : ι) :
    (picks b g h x).Holds le v ↔ Picks ⟨v b,v g,v h⟩ (v x) := by
  change (le (v x) (v b) ∧ (hit g h x).Holds le v ∧
    ∀ y, le y (v x) → (hit (some g) (some h) none).Holds le (extend v y) →
      le (v x) y) ↔ _
  simp only [hit_spec, extend, Picks]

private def meet (b u x : ι) : Formula ι :=
  .conj (.le x b) (.conj (.le x u) (.all (.imp (.le none (some b))
    (.imp (.le none (some u)) (.le none (some x))))))

private theorem meet_spec (v : ι → D) (b u x : ι) :
    (meet b u x).Holds le v ↔ IsMeet (v b) (v u) (v x) := Iff.rfl

/-- The first thirteen variables are the parameters. The final three
are the triple under consideration. -/
def bind (p : RelCode) (x y z : D) (i : Fin 16) : D :=
  match i.val with
  | 0 => p.base
  | 1 => p.first.b
  | 2 => p.first.g
  | 3 => p.first.h
  | 4 => p.second.b
  | 5 => p.second.g
  | 6 => p.second.h
  | 7 => p.third.b
  | 8 => p.third.g
  | 9 => p.third.h
  | 10 => p.rows.b
  | 11 => p.rows.g
  | 12 => p.rows.h
  | 13 => x
  | 14 => y
  | _ => z

private def matrix (f : Fin 16 → ι) (u v w t : ι) : Formula ι :=
  .conj (picks (f 1) (f 2) (f 3) u)
  (.conj (picks (f 4) (f 5) (f 6) v)
  (.conj (picks (f 7) (f 8) (f 9) w)
  (.conj (picks (f 10) (f 11) (f 12) t)
  (.conj (.neg (.le u (f 0)))
  (.conj (.le u t) (.conj (.le v t) (.conj (.le w t)
  (.conj (meet (f 0) u (f 13))
  (.conj (meet (f 0) v (f 14)) (meet (f 0) w (f 15)))))))))))

private def lift4 (i : ι) := some (some (some (some i)))

/-- Pure order syntax, allowing substitution of all sixteen variables. -/
def read (f : Fin 16 → ι) : Formula ι :=
  .ex (.ex (.ex (.ex (matrix (fun i => lift4 (f i))
    (some (some (some none))) (some (some none)) (some none) none))))

theorem read_spec (a : ι → D) (f : Fin 16 → ι) :
    (read f).Holds le a ↔
      Reads ⟨a (f 0), ⟨a (f 1), a (f 2), a (f 3)⟩,
        ⟨a (f 4), a (f 5), a (f 6)⟩, ⟨a (f 7), a (f 8), a (f 9)⟩,
        ⟨a (f 10), a (f 11), a (f 12)⟩⟩ (a (f 13)) (a (f 14)) (a (f 15)) := by
  change (∃ u v w t, (matrix (fun i => lift4 (f i))
    (some (some (some none))) (some (some none)) (some none) none).Holds le
    (extend (extend (extend (extend a u) v) w) t)) ↔ _
  simp only [matrix, Formula.Holds, picks_spec, meet_spec, extend, lift4, Reads]

end RelationFormula

/-- One fixed formula with thirteen order parameters. -/
def ternaryFormula : Formula (Fin 16) := RelationFormula.read id

theorem ternaryFormula_spec (p : RelCode) (x y z : D) :
    ternaryFormula.Holds le (RelationFormula.bind p x y z) ↔ Reads p x y z :=
  RelationFormula.read_spec _ id

theorem ternary_coding (ac : ACodes) (bounds : Bounds)
    (markers : ∀ b, ∃ c, Markers b c) (P : D → D → D → Prop)
    (cnt : CountableRelation P) :
    ∃ p, ∀ x y z, ternaryFormula.Holds le (RelationFormula.bind p x y z) ↔ P x y z := by
  obtain ⟨p,hp⟩ := code_relation ac bounds markers P cnt
  exact ⟨p, fun x y z => (ternaryFormula_spec p x y z).trans (hp x y z)⟩

/-- The converse uses countability of principal ideals. Even parameters
chosen arbitrarily, without the intended construction, can only decode
triples lying below the given base in all three coordinates. -/
theorem ternary_iff (ac : ACodes) (bounds : Bounds)
    (markers : ∀ b, ∃ c, Markers b c)
    (enum : ∀ b : D, ∃ E : Nat → D, ∀ x, le x b → ∃ i, E i = x)
    (P : D → D → D → Prop) :
    CountableRelation P ↔
      ∃ p, ∀ x y z, ternaryFormula.Holds le (RelationFormula.bind p x y z) ↔ P x y z := by
  refine ⟨ternary_coding ac bounds markers P, ?_⟩
  rintro ⟨p,hp⟩
  obtain ⟨E,he⟩ := enum p.base
  refine ⟨fun n => E (unpair n).1, fun n => E (unpair (unpair n).2).1,
    fun n => E (unpair (unpair n).2).2, ?_⟩
  intro x y z h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hx,hy,hz⟩ :=
    (ternaryFormula_spec p x y z).mp ((hp x y z).mpr h)
  obtain ⟨i,rfl⟩ := he _ hx.1
  obtain ⟨j,rfl⟩ := he _ hy.1
  obtain ⟨k,rfl⟩ := he _ hz.1
  exact ⟨joinNat i (joinNat j k), by simp⟩

end Robust.Coding
