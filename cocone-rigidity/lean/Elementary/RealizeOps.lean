module
public import Elementary.RealizePrograms

/-! # Order-theoretic realization of the switches

For a fixed tuple of arguments, the order isomorphism preserves every
finite join. The countable repertoire therefore supplies the required
target equations at that tuple. The operator indices are allowed to
depend on the tuple at this stage. -/
@[expose] public section
open OAI.TuringRigidity
open TT (ojoin)
namespace Elementary.Realize

variable {e : EDegree ≃o EDegree} {F I : Oracle → Oracle}

/-- Interleave the two target parameters independent of the five
auxiliaries in the switch programs. -/
def params (F : Oracle → Oracle) (X H : Oracle) := ojoin (F X) (F H)

theorem map_aux (hf : ∀ A, deg (F A) = e (deg A)) (X H : Oracle) (p : Aux) :
    deg (ojoin (params F X H) (auxJoin (SwitchPrograms.images F p))) =
      e (deg (ojoin (ojoin X H) (auxJoin p))) := by
  simp only [params,auxJoin,SwitchPrograms.images,quadJoin,Function.comp_apply,
    deg_join,hf,e.map_sup]

private theorem pair_available {A B C : Oracle} (h : deg A ≤ deg B ⊔ deg C) :
    ∃ f : Op, pair f B C = A := by
  obtain ⟨f,hf,hg⟩ := deg_le.mp (show deg A ≤ deg (ojoin B C) by rwa [deg_join])
  exact ⟨⟨f,hf⟩,hg⟩

private theorem array_available (hf : ∀ A, deg (F A) = e (deg A))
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
    exact e.monotone h'
  obtain ⟨f,hf',he⟩ := deg_le.mp h''
  exact ⟨⟨f,hf'⟩,he⟩

private theorem binary_available (hf : ∀ A, deg (F A) = e (deg A))
    (hi : ∀ U, deg (I U) = e.symm (deg U)) (L U : Oracle) :
    ∃ f g : Op, pair f (F L) (F (ox L (I U))) = U ∧ pair g (F L) U = F (ox L (I U)) := by
  have hu : e (deg (I U)) = deg U := by rw [hi,e.apply_symm_apply]
  have h : deg (I U) ≤ deg L ⊔ deg (ox L (I U)) := by
    simpa only [ox_left] using deg_ox L (ox L (I U))
  obtain ⟨f,hf'⟩ := pair_available (A := U) (B := F L) (C := F (ox L (I U))) (by
    rw [hf,hf, ← e.map_sup, ← hu]
    exact e.monotone h)
  obtain ⟨g,hg⟩ := pair_available (A := F (ox L (I U))) (B := F L) (C := U) (by
    rw [hf,hf, ← hu, ← e.map_sup]
    exact e.monotone (deg_ox _ _))
  exact ⟨f,g,hf',hg⟩

theorem base_at (hf : ∀ A, deg (F A) = e (deg A)) (hi : ∀ U, deg (I U) = e.symm (deg U))
    (X H : Oracle) (z : Oracle × Aux)
    (hm : ∀ a D, ERed (Decoder.arrayMap H X a D) (ojoin (ojoin X H) (quadJoin D))) :
    ∃ f : Program, Decoder.BaseAt (repertoire (params F X H) f) F I H X z := by
  obtain ⟨s,t,hs,ht⟩ := binary_available hf hi z.2.1 z.1
  have h (a : Fin 3) : ∃ b c : Op,
      array (params F X H) b (F z.2.1) (F ∘ z.2.2) =
        F (ox z.2.1 (Decoder.arrayMap H X a z.2.2)) ∧
      array (params F X H) c (F (ox z.2.1 (Decoder.arrayMap H X a z.2.2))) (F ∘ z.2.2) =
        F z.2.1 := by
    have ha := deg_le.mpr (hm a z.2.2)
    obtain ⟨b,hb⟩ := array_available hf ha z.2.1
    obtain ⟨c,hc⟩ := array_available hf ha (ox z.2.1 (Decoder.arrayMap H X a z.2.2))
    exact ⟨b,c,hb,by rwa [ox_cancel] at hc⟩
  choose b c hbc using h
  exact ⟨fun a => (b a,c a,s,t,fun _ => s),fun a => ⟨hbc a,hs,ht⟩⟩

theorem shift_at (hf : ∀ A, deg (F A) = e (deg A)) (hi : ∀ U, deg (I U) = e.symm (deg U))
    (W : Oracle) (k : ℕ) (z : Oracle × Aux)
    (hc : ∀ A, ERed (Interpolation.code k A) A) :
    ∃ f : Program, Decoder.ShiftAt (repertoire W f) F I k z := by
  have hu : e (deg (I z.1)) = deg z.1 := by rw [hi,e.apply_symm_apply]
  have h (D : Oracle) : ∃ f : Op, pair f (F D) z.1 = F (ox D (Interpolation.code k (I z.1))) := by
    apply pair_available
    rw [hf,hf,← hu,← e.map_sup]
    exact e.monotone ((deg_ox _ _).trans (sup_le_sup_left (deg_le.mpr (hc _)) _))
  choose g hg using h
  let d : Op := ⟨_,ef_id⟩
  exact ⟨fun _ => (d,d,d,d,fun i => g (z.2.2 i)),fun _ i => hg _⟩

end Elementary.Realize
