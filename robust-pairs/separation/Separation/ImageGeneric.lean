import Separation.ImageBound

/-!
# The image on representatives

The range of the lift itself is countable. Its greatest output degree is
attained on a comeager set of inputs. The actual output real can vary there.
-/

namespace Sep.Image

variable {E P : Model} {F : Real → Real}

/-- A Borel map into a single lower cone has a constant fibre comeager
on a subcylinder of every cylinder. Transport forces that fibre to give
the greatest output degree. -/
theorem genericMaximum (mf : Meas F) (h : Transport E P F)
    {a : Real} (top : ∀ y, P.le (F y) (F a)) :
    Generic (fun y => P.Equiv (F y) (F a)) := by
  have dom : Gen zero 0 (fun y => P.le (F a) (F y)) := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨u,n,_,_,fail⟩ := (Meas.le P (Meas.const (F a)) mf).failure bad
    have cover : Gen u n (fun y => ∃ i, F y = P.run i (F a)) := by
      apply Gen.of_forall
      intro y _
      obtain ⟨i,hi⟩ := top y
      exact ⟨i,hi.symm⟩
    obtain ⟨i,v,m,hu,le,fibre⟩ := cover.cover (fun i => mf.eq (Meas.const (P.run i (F a))))
    obtain ⟨y,_,hy,neg⟩ := (fibre.and (fail.sub hu le)).exists
    apply neg
    rw [hy]
    exact greatest_of_generic h fibre a
  exact Generic.mono dom fun y hy => ⟨top y, hy (fun _ hi => (Nat.not_lt_zero _ hi).elim)⟩

/-- The greatest image degree is attained for comeagerly many oracles. -/
theorem comeagerMaximum (h : Degree E → Degree P) (hj : PreservesJoins h)
    (hb : HasBorelLift h) {a : Degree E} (top : ∀ y, h y ≤ h a) :
    Generic (fun y => h (degree E y) = h a) := by
  obtain ⟨F,mf,hl⟩ := hb
  obtain ⟨x,rfl⟩ := Quotient.exists_rep (s := E.setoid) a
  have ht : Transport E P F := fun _ y z e =>
    P.trans (lift_mono hj hl e) (lift_join hj hl y z)
  have maximal (y : Real) : P.le (F y) (F x) := by
    rw [← degree_le, hl, hl]
    exact top _
  apply (genericMaximum mf ht maximal).mono
  intro y hy
  change h (degree E y) = h (degree E x)
  rw [← hl, ← hl]
  exact degree_eq.mpr hy

end Sep.Image
