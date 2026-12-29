import Separation.Translations

/-! # Fixing oracle programs by the category theorem -/
namespace Sep
variable {E P : Model}

def FirstLaw (F p : Real → Real) (g : Duo) :=
  F (mix g) = p (join (F g.1) (F g.2))
def SecondLaw (F q : Real → Real) (g : Duo) :=
  F g.1 = q (join (F (mix g)) (F (key g)))

private theorem fixProgram {α : Type} [Space α] (P : Model) {f g : α → Real}
    (hf : Meas f) (hg : Meas g) (h : ∀ x, P.le (f x) (g x)) (x : α) (n : Nat) :
    ∃ i y m, ag n x y ∧ n ≤ m ∧ Gen y m (fun z => f z = P.run i (g z)) := by
  apply Gen.cover (A := fun i z => f z = P.run i (g z))
  · apply Gen.of_forall
    intro z _
    obtain ⟨i,hi⟩ := h z
    exact ⟨i,hi.symm⟩
  · exact fun i => hf.eq ((P.cont i).meas.comp hg)

theorem laws (iso : Iso E P) (hf : Meas iso.f) (e : Rich E) :
    ∃ i l x k, Gen x k (FirstLaw iso.f (P.run i)) ∧
      Gen x k (SecondLaw iso.f (P.run l)) := by
  have first (g : Duo) : P.le (iso.f (mix g)) (join (iso.f g.1) (iso.f g.2)) := by
    apply P.trans _ (iso.mapJoin _ _).1
    apply iso.iff.mpr
    exact E.trans (E.add _ _) (E.lub (E.trans (e.sh _) (E.left _ _)) (E.right _ _))
  have second (g : Duo) : P.le (iso.f g.1) (join (iso.f (mix g)) (iso.f (key g))) := by
    apply P.trans _ (iso.mapJoin _ _).1
    apply iso.iff.mpr
    have eq : add (mix g) (key g) = g.1 := by
      funext i
      simp only [add,key]
      cases mix g i <;> cases g.1 i <;> rfl
    exact eq ▸ E.add (mix g) (key g)
  have f1 : Meas (fun g : Duo => iso.f g.1) := hf.comp cont_fst.meas
  have f2 : Meas (fun g : Duo => iso.f g.2) := hf.comp cont_snd.meas
  have fm := hf.comp cont_mix.meas
  obtain ⟨i,x,k,_,_,hx⟩ := fixProgram P fm (f1.join f2) first (zero,zero) 0
  obtain ⟨l,y,m,hy,le,hh⟩ := fixProgram P f1 (fm.join (hf.comp cont_key.meas)) second x k
  exact ⟨i,l,y,m,hx.sub hy le,hh⟩

theorem initProgram (iso : Iso E P) (hf : Meas iso.f) (e : Rich E)
    {r : Nat} (hr : 0 < r) (δ : Real) (x : World) :
    ∃ i y m, ag r x y ∧ r ≤ m ∧ Gen y m (Init iso.f (P.run i) r δ) := by
  let z := fun s : Duo => enc r δ (query s.1 s.2)
  have cz : Cont z := (cont_enc r δ).comp cont_query
  have ct : Cont (fun w : World => add w.1.1 (z w.2)) :=
    (cont_fst.comp cont_fst).add (cz.comp cont_snd)
  have h (w : World) : P.le (iso.f (add w.1.1 (z w.2)))
      (join (iso.f w.1.1) (join (iso.f w.2.1) (iso.f w.2.2))) := by
    apply P.trans _ (P.lub (P.left _ _) (P.trans (P.trans
      (iso.iff.mpr (show E.le (z w.2) (join w.2.1 w.2.2) from e.ask r hr δ _ _))
      (iso.mapJoin _ _).1) (P.right _ _)))
    exact P.trans (iso.iff.mpr (E.add _ _)) (iso.mapJoin _ _).1
  exact fixProgram P (hf.comp ct.meas)
    ((hf.comp (cont_fst.comp cont_fst).meas).join
      ((hf.comp (cont_fst.comp cont_snd).meas).join
      (hf.comp (cont_snd.comp cont_snd).meas))) h x r
end Sep
