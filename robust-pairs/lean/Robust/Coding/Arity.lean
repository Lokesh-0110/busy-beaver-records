import Robust.Coding.Enumeration
import Robust.Coding.Coupled
import Robust.Coding.Markers

/-!
# One order formula for each finite arity

For every selected row `i`, store a diagonal fact `(rᵢ,rᵢ,rᵢ)` and one
fact `(rᵢ,tⱼ,Xᵢ(j))` per coordinate. Row names and coordinate tags come
from disjoint subsequences of independent markers. The diagonal fact
handles arity zero too, where the empty tuple may or may not be selected.

The order formula uses thirteen parameters for this ternary table and
one parameter per coordinate for its tag. Row names never appear as
parameters. A single existential quantifier chooses the row.
-/

namespace Robust.Coding

variable {n : Nat}

/-- A sequence covers all the tuples in the relation. Its other entries
are unrestricted, so the empty relation is included. -/
def CountableArity (P : (Fin n → D) → Prop) : Prop :=
  ∃ X : Nat → Fin n → D, ∀ x, P x → ∃ i, X i = x

abbrev ArityVars (n : Nat) := Fin (13 + n) ⊕ Fin n

/-- Combine the table parameters, coordinate tags and queried tuple.
The same binding works for values and for variable substitutions. -/
def bindArity {α : Type} (p : Fin 13 → α) (t x : Fin n → α) : ArityVars n → α :=
  Sum.elim (Fin.addCases (motive := fun _ => α) p t) x

namespace Arity

variable {ι : Type}

/-- Recover the four antichain codes and their common base. -/
def unpack (p : Fin 13 → D) : RelCode :=
  ⟨p 0, ⟨p 1,p 2,p 3⟩, ⟨p 4,p 5,p 6⟩, ⟨p 7,p 8,p 9⟩, ⟨p 10,p 11,p 12⟩⟩

def pack (p : RelCode) (i : Fin 13) : D :=
  RelationFormula.bind p p.base p.base p.base (Fin.castLE (by decide) i)

@[simp] theorem unpack_pack (p : RelCode) : unpack (pack p) = p := rfl

private def slots (p : Fin 13 → ι) (r t x : ι) (i : Fin 16) : ι :=
  if h : i.val < 13 then p ⟨i.val,h⟩ else if i.val = 13 then r else if i.val = 14 then t else x

private theorem slots_spec (v : ι → D) (p : Fin 13 → ι) (r t x : ι) :
    (RelationFormula.read (slots p r t x)).Holds le v ↔
      Reads (unpack (fun i => v (p i))) (v r) (v t) (v x) :=
  RelationFormula.read_spec _ _

/-- Finite conjunction, with a reflexive comparison for the empty case. -/
private def every (r : ι) : (m : Nat) → (Fin m → Formula ι) → Formula ι
  | 0, _ => .le r r
  | m+1, f => .conj (f 0) (every r m (fun j => f j.succ))

private theorem every_spec (v : ι → D) (r : ι) (f : Fin n → Formula ι) :
    (every r n f).Holds le v ↔ ∀ j, (f j).Holds le v := by
  induction n with
  | zero => exact ⟨fun _ j => Fin.elim0 j, fun _ => ord.le_refl _⟩
  | succ n ih =>
    rw [every, Formula.Holds, ih]
    exact (Fin.forall_fin_succ (P := fun i => (f i).Holds le v)).symm

private def matrix (p : Fin 13 → ι) (t x : Fin n → ι) (r : ι) : Formula ι :=
  .conj (RelationFormula.read (slots p r r r))
    (every r n (fun j => RelationFormula.read (slots p r (t j) (x j))))

private theorem matrix_spec (v : ι → D) (p : Fin 13 → ι) (t x : Fin n → ι) (r : ι) :
    (matrix p t x r).Holds le v ↔
      Reads (unpack (fun i => v (p i))) (v r) (v r) (v r) ∧
      ∀ j, Reads (unpack (fun i => v (p i))) (v r) (v (t j)) (v (x j)) := by
  simp only [matrix, Formula.Holds, every_spec, slots_spec]

private def extend (v : ι → D) (r : D) : Option ι → D
  | none => r
  | some i => v i

/-- Formula with arbitrary variable substitutions. -/
def read (p : Fin 13 → ι) (t x : Fin n → ι) : Formula ι :=
  .ex (matrix (fun i => some (p i)) (fun j => some (t j)) (fun j => some (x j)) none)

theorem read_spec (v : ι → D) (p : Fin 13 → ι) (t x : Fin n → ι) :
    (read p t x).Holds le v ↔ ∃ r,
      Reads (unpack (fun i => v (p i))) r r r ∧
      ∀ j, Reads (unpack (fun i => v (p i))) r (v (t j)) (v (x j)) := by
  change (∃ r, (matrix (fun i => some (p i)) (fun j => some (t j))
    (fun j => some (x j)) none).Holds le (extend v r)) ↔ _
  simp only [matrix_spec, extend]

end Arity

/-- Exactly 13 + n parameter variables and n argument variables. -/
def arityFormula (n : Nat) : Formula (ArityVars n) :=
  Arity.read (fun i => .inl (Fin.castAdd n i)) (fun j : Fin n => .inl (Fin.natAdd 13 j)) Sum.inr

theorem arityFormula_spec (p : Fin 13 → D) (t x : Fin n → D) :
    (arityFormula n).Holds le (bindArity p t x) ↔ ∃ r,
      Reads (Arity.unpack p) r r r ∧ ∀ j, Reads (Arity.unpack p) r (t j) (x j) := by
  simp only [arityFormula, Arity.read_spec, bindArity, Sum.elim_inl, Sum.elim_inr,
    Fin.addCases_left, Fin.addCases_right]

namespace Arity

/-- The table has one diagonal record for each selected row. -/
private def Table (P : (Fin n → D) → Prop) (X : Nat → Fin n → D)
    (r : Nat → D) (t : Fin n → D) (u v w : D) : Prop :=
  ∃ i, P (X i) ∧ r i = u ∧
    ((v = r i ∧ w = r i) ∨ ∃ j, t j = v ∧ X i j = w)

private theorem table_countable (P : (Fin n → D) → Prop) (X : Nat → Fin n → D)
    (r : Nat → D) (t : Fin n → D) : CountableRelation (Table P X r t) := by
  let E (m : Nat) : D × D × D :=
    let i := (unpair m).1
    let k := (unpair m).2
    if h : k < n then (r i,t ⟨k,h⟩,X i ⟨k,h⟩) else (r i,r i,r i)
  refine ⟨fun m => (E m).1, fun m => (E m).2.1, fun m => (E m).2.2, ?_⟩
  rintro _ _ _ ⟨i,_,rfl,⟨rfl,rfl⟩ | ⟨j,rfl,rfl⟩⟩
  · exact ⟨joinNat i n, by simp [E]⟩
  · exact ⟨joinNat i j.val, by simp [E,j.isLt]⟩

private theorem names :
    ∃ c : Nat → D, ∀ i j, c i = c j → i = j := by
  obtain ⟨c,h⟩ := markers (deg (fun _ => false))
  refine ⟨c, ?_⟩
  intro i j e
  apply Classical.byContradiction
  intro ne
  apply h.1 i j j j ne ne ne
  rw [e]
  have right (x y : D) := ((ord.sup_le x y _).mp (ord.le_refl _)).2
  exact ord.le_trans (right _ _) (ord.le_trans (right _ _) (right _ _))

private theorem table_correct (P : (Fin n → D) → Prop) (X : Nat → Fin n → D)
    (cover : ∀ x, P x → ∃ i, X i = x) (r : Nat → D) (t : Fin n → D)
    (rows : ∀ i k, r i = r k → i = k) (tags : ∀ j k, t j = t k → j = k)
    (apart : ∀ i j, t j ≠ r i) (x : Fin n → D) :
    (∃ u, Table P X r t u u u ∧ ∀ j, Table P X r t u (t j) (x j)) ↔ P x := by
  constructor
  · rintro ⟨_,⟨i,hi,rfl,_⟩,h⟩
    have e : X i = x := by
      funext j
      obtain ⟨k,_,hk,hw⟩ := h j
      have eq := rows _ _ hk
      subst k
      rcases hw with hd | ⟨l,hl,hx⟩
      · exact False.elim (apart i j hd.1)
      · have eq' := tags _ _ hl
        subst l
        exact hx
    exact e ▸ hi
  · intro hx
    obtain ⟨i,rfl⟩ := cover x hx
    exact ⟨r i, ⟨i,hx,rfl,.inl ⟨rfl,rfl⟩⟩, fun j =>
      ⟨i,hx,rfl,.inr ⟨j,rfl,rfl⟩⟩⟩

end Arity

/-- One first-order decoder for every countable relation of arity n.
This includes the empty relation and both nullary relations. -/
theorem arity_coding (P : (Fin n → D) → Prop) (cnt : CountableArity P) :
    ∃ p : Fin 13 → D, ∃ t : Fin n → D,
      ∀ x, (arityFormula n).Holds le (bindArity p t x) ↔ P x := by
  obtain ⟨X,cover⟩ := cnt
  obtain ⟨c,hc⟩ := Arity.names
  let r := fun i => c (2*i)
  let t := fun j : Fin n => c (2*j.val+1)
  have rows (i k : Nat) (h : r i = r k) : i = k := by
    have := hc _ _ h
    omega
  have tags (j k : Fin n) (h : t j = t k) : j = k := by
    have := hc _ _ h
    exact Fin.ext (by omega)
  have apart (i : Nat) (j : Fin n) : t j ≠ r i := by
    intro h
    have := hc _ _ h
    omega
  obtain ⟨p,hp⟩ := (countable_iff_coded (antichains bounds) markers _).mp
    (Arity.table_countable P X r t)
  have table (u v w) : Reads p u v w ↔ Arity.Table P X r t u v w :=
    (ternaryFormula_spec p u v w).symm.trans (hp u v w)
  refine ⟨Arity.pack p,t,?_⟩
  intro x
  simp only [arityFormula_spec, Arity.unpack_pack, table]
  exact Arity.table_correct P X cover r t rows tags apart x

/-- Products of finitely many bounded domains are countable. The upper
bounds in different coordinates may be unrelated. -/
private theorem product_cover (b : Fin n → D) :
    ∃ X : Nat → Fin n → D, ∀ x : Fin n → D, (∀ j, le (x j) (b j)) → ∃ i, X i = x := by
  induction n with
  | zero =>
    exact ⟨fun _ j => Fin.elim0 j, fun _ _ => ⟨0,funext fun j => Fin.elim0 j⟩⟩
  | succ n ih =>
    obtain ⟨A,ha⟩ := enum_below (b 0)
    obtain ⟨B,hb⟩ := ih (fun j => b j.succ)
    refine ⟨fun i => Fin.cases (motive := fun _ => D)
      (A (unpair i).1) (B (unpair i).2), ?_⟩
    intro x h
    obtain ⟨k,hk⟩ := ha _ (h 0)
    obtain ⟨l,hl⟩ := hb (fun j => x j.succ) (fun j => h j.succ)
    refine ⟨joinNat k l, ?_⟩
    funext j
    cases j using Fin.cases with
    | zero => simp only [unpair_joinNat, Fin.cases_zero, hk]
    | succ i => simp only [unpair_joinNat, Fin.cases_succ, hl]

theorem countable_arity_of_bounded (P : (Fin n → D) → Prop) {b : Fin n → D}
    (bound : ∀ x, P x → ∀ j, le (x j) (b j)) : CountableArity P := by
  obtain ⟨X,h⟩ := product_cover b
  exact ⟨X, fun x hx => h x (bound x hx)⟩

/-- With all parameters in one block, the range of the decoding map is
exactly the countable relations. -/
theorem arity_iff (P : (Fin n → D) → Prop) :
    CountableArity P ↔ ∃ p : Fin (13+n) → D,
      ∀ x, (arityFormula n).Holds le (Sum.elim p x) ↔ P x := by
  constructor
  · intro h
    obtain ⟨p,t,hp⟩ := arity_coding P h
    exact ⟨Fin.addCases (motive := fun _ => D) p t, hp⟩
  · rintro ⟨p,hp⟩
    let q := Arity.unpack (fun i => p (Fin.castAdd n i))
    apply countable_arity_of_bounded P (b := fun _ => q.base)
    intro x hx j
    have h := (hp x).mpr hx
    rw [arityFormula, Arity.read_spec] at h
    obtain ⟨_,_,hr⟩ := h
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hz⟩ := hr j
    exact hz.1

/-- No countability hypothesis is needed for relations on bounded
domains, even when each coordinate has its own domain. -/
theorem bounded_arity (P : (Fin n → D) → Prop) {b : Fin n → D}
    (bound : ∀ x, P x → ∀ j, le (x j) (b j)) :
    ∃ p : Fin (13+n) → D, ∀ x, (arityFormula n).Holds le (Sum.elim p x) ↔ P x :=
  (arity_iff P).mp (countable_arity_of_bounded P bound)

end Robust.Coding
