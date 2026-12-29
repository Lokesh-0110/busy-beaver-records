module
public import Elementary.ConeBase
public import Elementary.Rigidity

/-! # Realizing switch equations over principal upper cones

The inverse lift followed by the forward lift adjoins the target base.
The first argument of each binary program already computes that base.
Consequently those programs can use the original test oracle. -/
@[expose] public section
open OAI.TuringRigidity
open TT (ojoin)
namespace Elementary.Cone
open Realize

variable {a b : EDegree} {e : Set.Ici a ≃o Set.Ici b} {F I : Oracle → Oracle}

theorem map_aux (hf : ∀ A, deg (F A) = up e (deg A)) (X H : Oracle) (p : Aux) :
    deg (ojoin (params F X H) (auxJoin (SwitchPrograms.images F p))) =
      up e (deg (ojoin (ojoin X H) (auxJoin p))) := by
  simp only [params,auxJoin,SwitchPrograms.images,quadJoin,Function.comp_apply,
    deg_join,hf,up_sup]

private theorem join_inverse (hi : ∀ U, deg (I U) = up e.symm (deg U))
    (x : EDegree) (U : Oracle) :
    up e (x ⊔ deg (I U)) = up e x ⊔ deg U := by
  have h : up e (up e.symm (deg U)) = b ⊔ deg U := up_symm e.symm _
  rw [hi,up_sup,h]
  rw [← sup_assoc,sup_eq_left.mpr (base_le _ _)]

private theorem pair_available {A B C : Oracle} (h : deg A ≤ deg B ⊔ deg C) :
    ∃ f : Op, pair f B C = A := by
  obtain ⟨f,hf,hg⟩ := deg_le.mp (show deg A ≤ deg (ojoin B C) by rwa [deg_join])
  exact ⟨⟨f,hf⟩,hg⟩

private theorem array_available (hf : ∀ A, deg (F A) = up e (deg A))
    {A X H : Oracle} {D : Quad}
    (h : deg A ≤ deg (ojoin (ojoin X H) (quadJoin D))) (L : Oracle) :
    ∃ f : Op, array (params F X H) f (F L) (F ∘ D) = F (ox L A) := by
  have h' : deg (ox L A) ≤ deg (ojoin (ojoin X H) (auxJoin (L,D))) := by
    refine (deg_ox L A).trans ?_
    simp only [auxJoin,deg_join]
    simp only [deg_join] at h
    exact sup_le (le_sup_left.trans le_sup_right)
      (h.trans (sup_le le_sup_left (le_sup_right.trans le_sup_right)))
  have h'' : deg (F (ox L A)) ≤
      deg (ojoin (params F X H) (auxJoin (SwitchPrograms.images F (L,D)))) := by
    rw [hf,map_aux hf]
    exact up_mono e h'
  obtain ⟨f,hf',he⟩ := deg_le.mp h''
  exact ⟨⟨f,hf'⟩,he⟩

private theorem binary_available (hf : ∀ A, deg (F A) = up e (deg A))
    (hi : ∀ U, deg (I U) = up e.symm (deg U)) (L U : Oracle) :
    ∃ f g : Op, pair f (F L) (F (ox L (I U))) = U ∧ pair g (F L) U = F (ox L (I U)) := by
  have h : deg L ⊔ deg (I U) ≤ deg L ⊔ deg (ox L (I U)) := by
    refine sup_le le_sup_left ?_
    simpa only [ox_left] using deg_ox L (ox L (I U))
  obtain ⟨f,hf'⟩ := pair_available (A := U) (B := F L) (C := F (ox L (I U))) (by
    rw [hf,hf,← up_sup]
    have he := up_mono e h
    rw [join_inverse hi] at he
    exact le_sup_right.trans he)
  obtain ⟨g,hg⟩ := pair_available (A := F (ox L (I U))) (B := F L) (C := U) (by
    rw [hf,hf,← join_inverse hi]
    exact up_mono e (deg_ox _ _))
  exact ⟨f,g,hf',hg⟩

theorem base_at (hf : ∀ A, deg (F A) = up e (deg A)) (hi : ∀ U, deg (I U) = up e.symm (deg U))
    (X H : Oracle) (z : Oracle × Aux) :
    ∃ f : Program, Decoder.BaseAt (repertoire (params F X H) f) F I H X z := by
  obtain ⟨s,t,hs,ht⟩ := binary_available hf hi z.2.1 z.1
  have h (j : Fin 3) : ∃ g k : Op,
      array (params F X H) g (F z.2.1) (F ∘ z.2.2) =
        F (ox z.2.1 (Decoder.arrayMap H X j z.2.2)) ∧
      array (params F X H) k (F (ox z.2.1 (Decoder.arrayMap H X j z.2.2))) (F ∘ z.2.2) =
        F z.2.1 := by
    have ha := deg_le.mpr (array_red H X j z.2.2)
    obtain ⟨g,hg⟩ := array_available hf ha z.2.1
    obtain ⟨k,hk⟩ := array_available hf ha (ox z.2.1 (Decoder.arrayMap H X j z.2.2))
    exact ⟨g,k,hg,by rwa [ox_cancel] at hk⟩
  choose g k hgk using h
  exact ⟨fun j => (g j,k j,s,t,fun _ => s),fun j => ⟨hgk j,hs,ht⟩⟩

theorem shift_at (hf : ∀ A, deg (F A) = up e (deg A)) (hi : ∀ U, deg (I U) = up e.symm (deg U))
    (W : Oracle) (k : ℕ) (z : Oracle × Aux) :
    ∃ f : Program, Decoder.ShiftAt (repertoire W f) F I k z := by
  have h (D : Oracle) : ∃ f : Op, pair f (F D) z.1 = F (ox D (Interpolation.code k (I z.1))) := by
    apply pair_available
    rw [hf,hf,← join_inverse hi]
    exact up_mono e ((deg_ox _ _).trans (sup_le_sup_left (deg_le.mpr (code_red k _)) _))
  choose g hg using h
  let d : Op := ⟨_,ef_id⟩
  exact ⟨fun _ => (d,d,d,d,fun i => g (z.2.2 i)),fun _ i => hg _⟩

end Elementary.Cone
