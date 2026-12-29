import Separation.Operators
import Separation.Expose

/-! # Transporting a perturbation through a putative isomorphism -/
namespace Sep

variable {F p q : Real → Real} {g : Duo} {k : Nat}

private theorem cancel (g : Duo) (T v : Real)
    (hp : FirstLaw F p (translate g T v))
    (hq : SecondLaw F q
      (translate g (add (shift T) v) (add (add (shift T) v) (shift (add (shift T) v))))) :
    Move F p q g T v := by
  let W := add (shift T) v
  let b := translate g W (add W (shift W))
  have h1 : mix (translate g T v) = add (mix g) W := by
    funext i
    simp only [mix, translate, add, shift, W]
    cases g.1 (i+1) <;> cases T (i+1) <;> cases g.2 i <;> cases v i <;> rfl
  have h2 : mix b = add (mix g) W := by
    funext i
    change ((g.1 (i+1) ^^ W (i+1)) ^^ (g.2 i ^^ (W i ^^ W (i+1)))) =
      ((g.1 (i+1) ^^ g.2 i) ^^ W i)
    cases W (i+1) <;> cases g.1 (i+1) <;> cases g.2 i <;> cases W i <;> rfl
  have h3 : key b = key g := by
    unfold key
    rw [h2]
    funext i
    change ((g.1 i ^^ W i) ^^ (mix g i ^^ W i)) = (g.1 i ^^ mix g i)
    cases g.1 i <;> cases W i <;> cases mix g i <;> rfl
  change SecondLaw F q b at hq
  unfold FirstLaw at hp
  unfold SecondLaw at hq
  rw [h2,h3,← h1,hp] at hq
  exact hq

theorem moveGeneric (hp : Gen g k (FirstLaw F p)) (hq : Gen g k (SecondLaw F q))
    {T v : Duo → Real} (ct : Cont T) (cv : Cont v)
    (ht : ∀ s, Quiet (k+2) (T s)) (hv : ∀ s, Quiet (k+2) (v s))
    {x : World} {r : Nat} (hx : ag k g x.1) (le : k ≤ r) :
    Gen x r (fun w => Move F p q w.1 (T w.2) (v w.2)) := by
  let W (s : Duo) := add (shift (T s)) (v s)
  have cw : Cont W := (cont_shift.comp ct).add cv
  have hw (s) : Quiet (k+1) (W s) := (ht s).shift.add ((hv s).mono (by omega))
  have left := pullTranslate hp ct cv
  have right := pullTranslate hq cw (cw.add (cont_shift.comp cw))
  apply ((left.and right).atBall x r).monoOn
  intro w h h'
  have base : ag k g w.1 := ag_trans hx (ag_mono le h.1)
  refine cancel _ _ _ (h'.1 (ag_trans base ?_)) (h'.2 (ag_trans base ?_))
  · exact ⟨((ht _).mono (by omega)).agree _, ((hv _).mono (by omega)).agree _⟩
  · have z := (hw w.2).mono (Nat.le_succ _)
    exact ⟨z.agree _, (z.add (hw w.2).shift).agree _⟩

def delta (r : Nat) (u v : Real) : Real := fun i => if i < r then u i ^^ v i else false

theorem delta_quiet {r : Nat} {u v : Real} (h : ag k u v) :
    Quiet k (delta r u v) := by
  intro i hi
  simp [delta,show u i = v i from h i hi]

theorem readGeneric {j r : Nat} {u v : Real}
    (hu : Gen u r (fun z => F z j = false)) (hv : Gen v r (fun z => F z j = true))
    (t : Real) {Z : Duo → Real} (cz : Cont Z) :
    Gen ((u,t),zero,zero) r (fun w =>
      F (add w.1.1 (enc r (delta r u v) (Z w.2))) j = Z w.2 0) := by
  have ce := (cont_enc r (delta r u v)).comp cz
  have both := (pullAdd hu ce).and (pullAdd hv ce)
  apply (both.atBall _ _).monoOn
  intro w h hs
  cases e : Z w.2 0 with
  | false =>
    apply hs.1
    intro i hi
    have hu' : u i = w.1.1 i := h.1.1 i hi
    change u i = add _ _ i
    simp [add,enc, Nat.div_eq_of_lt hi,e,hu']
  | true =>
    apply hs.2
    intro i hi
    have hu' : u i = w.1.1 i := h.1.1 i hi
    change v i = add _ _ i
    simp [add,enc, Nat.div_eq_of_lt hi,Nat.mod_eq_of_lt hi,e,delta,hi,← hu',
      ← Bool.xor_assoc]

theorem workGeneric (hp : Gen g k (FirstLaw F p)) (hq : Gen g k (SecondLaw F q))
    {j r : Nat} {u v : Real} (le : k+3 ≤ r) (h : ag (k+3) g.1 u) (h' : ag (k+3) g.1 v)
    (hu : Gen u r (fun z => F z j = false)) (hv : Gen v r (fun z => F z j = true))
    {Z : Duo → Real} (cz : Cont Z) :
    Gen ((u,g.2),zero,zero) r (fun w => Works F p q r j (delta r u v) w.1 (Z w.2)) := by
  let d := delta r u v
  have hd : Quiet (k+3) d := delta_quiet (ag_trans (ag_symm h) h')
  have hh : ag k g (u,g.2) := ⟨ag_mono (by omega) h, ag_refl _⟩
  refine (readGeneric hu hv g.2 cz).and (Gen.and ?_ (Gen.all fun l => ?_))
  · exact moveGeneric hp hq ((cont_enc r d).comp cz)
      ((cont_vote d).comp ((cont_eval 0).comp cz))
      (fun _ => ((hd.enc le _).mono (by omega))) (fun _ => hd.vote _) hh (by omega)
  · exact moveGeneric hp hq ((cont_pad (l+1)).comp
      ((cont_enc r d).comp (cont_shift.comp cz))) (cont_const zero)
      (fun _ => ((hd.enc le _).pad _).mono (by omega)) (fun _ _ _ => rfl) hh (by omega)

end Sep
