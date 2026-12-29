module
public import Elementary.Resource
public import Elementary.Expressions
public import Elementary.Enumeration
@[expose] public section
open OAI.TuringRigidity
namespace Elementary

def quadJoin (D : Quad) := TT.ojoin (TT.ojoin (D 0) (D 1)) (TT.ojoin (D 2) (D 3))

theorem EFun.comp {f g} (hf : EFun f) (hg : EFun g) : EFun (f ∘ g) :=
  ef_of_B (hf.evalAt (O.apply hg (O.base root)) (N.idx root))
theorem EFun.join {f g} (hf : EFun f) (hg : EFun g) :
    EFun (fun X => TT.ojoin (f X) (g X)) :=
  ef_of_B (((O.apply hf (O.base root)).join (O.apply hg (O.base root))).read (N.idx root))
theorem ef_id : EFun id := ef_of_B (N.idx root).ask
theorem ef_evens : EFun TT.evens := ef_of_B ((O.base root).evens.read (N.idx root))
theorem ef_odds : EFun TT.odds := ef_of_B ((O.base root).odds.read (N.idx root))

def ERed (A B : Oracle) : Prop := ∃ f, EFun f ∧ f B = A

theorem ERed.refl (A : Oracle) : ERed A A := ⟨id, ef_id, rfl⟩

theorem ERed.trans {A B C : Oracle} (h : ERed A B) (k : ERed B C) : ERed A C := by
  obtain ⟨f,hf,rfl⟩ := h
  obtain ⟨g,hg,rfl⟩ := k
  exact ⟨_,hf.comp hg,rfl⟩

instance : IsPreorder Oracle ERed where
  refl := ERed.refl
  trans _ _ _ := ERed.trans

def EDegree := Antisymmetrization Oracle ERed
instance : PartialOrder EDegree :=
  @instPartialOrderAntisymmetrization Oracle
    { le := ERed
      lt A B := ERed A B ∧ ¬ ERed B A
      lt_iff_le_not_ge _ _ := Iff.rfl
      le_refl := ERed.refl
      le_trans _ _ _ := ERed.trans }

def deg (X : Oracle) : EDegree := toAntisymmetrization ERed X

theorem deg_le {X Y : Oracle} : deg X ≤ deg Y ↔ ERed X Y := Iff.rfl

theorem deg_surjective : Function.Surjective deg := by
  intro a
  induction a using Quotient.inductionOn' with
  | h X => exact ⟨X,rfl⟩

theorem join_le (A B : Oracle) (d : EDegree) :
    deg (TT.ojoin A B) ≤ d ↔ deg A ≤ d ∧ deg B ≤ d := by
  obtain ⟨X,rfl⟩ := deg_surjective d
  simp only [deg_le]
  constructor
  · intro h
    exact ⟨ERed.trans ⟨_,ef_evens,TT.evens_ojoin A B⟩ h,
      ERed.trans ⟨_,ef_odds,TT.odds_ojoin A B⟩ h⟩
  · rintro ⟨⟨f,hf,rfl⟩,⟨g,hg,rfl⟩⟩
    exact ⟨_,hf.join hg,rfl⟩

noncomputable def representative (a : EDegree) := (deg_surjective a).choose

theorem join_spec (a b c : EDegree) :
    deg (TT.ojoin (representative a) (representative b)) ≤ c ↔ a ≤ c ∧ b ≤ c := by
  rw [join_le,representative,representative,(deg_surjective a).choose_spec,(deg_surjective b).choose_spec]

noncomputable instance : SemilatticeSup EDegree where
  sup a b := deg (TT.ojoin (representative a) (representative b))
  le_sup_left {a b} := ((join_spec a b _).mp le_rfl).1
  le_sup_right {a b} := ((join_spec a b _).mp le_rfl).2
  sup_le {a b c} h k := (join_spec a b c).mpr ⟨h,k⟩

theorem deg_join (X Y : Oracle) : deg (TT.ojoin X Y) = deg X ⊔ deg Y := by
  apply eq_of_forall_ge_iff
  intro d
  rw [join_le, sup_le_iff]

theorem enum : ∃ f : ℕ → Oracle → Oracle, (∀ n, Continuous (f n)) ∧
    (∀ n X, deg (f n X) ≤ deg X) ∧ ∀ X Y, deg Y ≤ deg X → ∃ n, f n X = Y := by
  let _ : Nonempty {f // EFun f} := ⟨⟨_,ef_id⟩⟩
  obtain ⟨e,he⟩ := exists_surjective_nat {f // EFun f}
  refine ⟨fun n => (e n).val, fun n => (e n).property.continuous, fun n X => ?_,?_⟩
  · exact deg_le.mpr ⟨_,(e n).property,rfl⟩
  intro X Y h
  obtain ⟨f,hf,rfl⟩ := deg_le.mp h
  obtain ⟨n,hn⟩ := he ⟨f,hf⟩
  exact ⟨n,by simp [hn]⟩

theorem N.finiteBit {α : Type} {c : Ctx α} {i : α → ℕ} (hi : N c i)
    (X : Oracle) (k : ℕ) :
    B c (fun x => if i x < k then X (i x) else false) := by
  induction k with
  | zero => simpa using B.const c false
  | succ k ih =>
    refine (((hi.eq (N.const c k)).bite (B.const _ (X k)) ih)).congr ?_
    intro x
    by_cases e : i x = k
    · simp [e]
    · simp [e, show i x < k + 1 ↔ i x < k by omega]

theorem deg_prep (p : List Bool) (A : Oracle) : deg (TT.prep p TT.zzero) ≤ deg A := by
  let F : Oracle → Oracle := fun _ => TT.prep p TT.zzero
  refine deg_le.mpr ⟨F,ef_of_B ?_,rfl⟩
  refine ((N.idx root).finiteBit (TT.prep p TT.zzero) p.length).congr ?_
  intro z
  simp only [F,root,TT.prep,TT.zzero]
  by_cases h : z.2 < p.length <;> simp [h]

theorem deg_col (i : ℕ) (X : Oracle) : deg (TT.Rigidity.col i X) ≤ deg X :=
  deg_le.mpr ⟨TT.Rigidity.col i,ef_of_B ((N.const root i).pair (N.idx root)).ask,rfl⟩

theorem deg_mask (X Y : Oracle) : deg (TT.Rigidity.mask X Y) ≤ deg X ⊔ deg Y := by
  rw [← deg_join]
  refine deg_le.mpr ⟨fun Z => TT.Rigidity.mask (TT.evens Z) (TT.odds Z),ef_of_B ?_,?_⟩
  · exact ((O.base root).evens.read (N.idx root)).and
      ((O.base root).odds.read (N.idx root).left)
  · simp only [TT.evens_ojoin,TT.odds_ojoin]

theorem deg_ox (X Y : Oracle) : deg (ox X Y) ≤ deg X ⊔ deg Y := by
  rw [← deg_join]
  refine deg_le.mpr ⟨fun Z => ox (TT.evens Z) (TT.odds Z),ef_of_B ?_,?_⟩
  · exact ((O.base root).evens.read (N.idx root)).xor
      ((O.base root).odds.read (N.idx root))
  · simp only [TT.evens_ojoin,TT.odds_ojoin]

end Elementary
