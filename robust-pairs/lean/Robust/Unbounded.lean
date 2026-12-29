import Robust.Loops

/-!
# Closure of reductions with unbounded time

To run a clocked strategy using an oracle decided by an unbounded search,
give each oracle call the same tentative budget. A single unanswered call
suspends the run. Increasing that budget preserves completed runs, and on
each input a finite budget eventually answers every call on the true path.
-/

namespace Robust

theorem TRed.of_PRed {L : Library} {A B : Lang} (h : PRed L A B) : TRed L A B := by
  refine ⟨fun w _ => some (A w), Fast.someB.comp (Fast.comp h .fst), ?_, ?_, ?_⟩
  · exact fun _ _ _ he => (Option.some.inj he).symm
  · exact fun _ _ _ _ _ he => he
  · exact fun _ => ⟨0, fun _ _ => rfl⟩

theorem TRed.sum {L : Library} {X Y D : Lang} (hx : TRed L X D) (hy : TRed L Y D) :
    TRed L (sumL X Y) D := by
  obtain ⟨cx, fx, sx, mx, ex⟩ := hx
  obtain ⟨cy, fy, sy, my, ey⟩ := hy
  let c : Cert := fun w t => match w with
    | [] => some false
    | b :: u => if b then cy u t else cx u t
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · have args : Fast L D (fun q : (Word × Nat) × Bool × Word => (q.2.2,q.1.2)) :=
      .pair (.comp .snd .snd) (.comp .snd .fst)
    exact Fast.wordCase (p := @Prod.fst Word Nat)
      (f := fun _ => some false)
      (g := fun q => if q.2.1 then cy q.2.2 q.1.2 else cx q.2.2 q.1.2)
      .fst (.const _) (.cond (.comp .fst .snd) (fy.comp args) (fx.comp args))
  · intro w t a
    match w with
    | [] => exact fun he => (Option.some.inj he).symm
    | false :: u => exact sx u t a
    | true :: u => exact sy u t a
  · intro w t n a h
    match w with
    | [] => exact fun he => he
    | false :: u => exact mx u t n a h
    | true :: u => exact my u t n a h
  · intro w
    match w with
    | [] => exact ⟨0, fun _ _ => rfl⟩
    | false :: u => exact ex u
    | true :: u => exact ey u

/-- Oracle extensions cannot invalidate a completed partial run. -/
theorem partialPlay_mono (S : Strategy) {O O' : Word → Option Bool}
    (extendsO : ∀ q b, O q = some b → O' q = some b)
    (x h : Word) (k : Nat) (a : Bool) :
    partialPlay S O x h k = some a → partialPlay S O' x h k = some a := by
  induction k generalizing h with
  | zero => exact fun he => he
  | succ k ih =>
    simp only [partialPlay]
    split
    · exact fun he => he
    · cases he : O (S x h).2 with
      | none => simp
      | some b =>
        rw [extendsO _ b he]
        exact ih (b :: h)

/-- Follow the actual transcript. For an oracle query, take the maximum of
its settling budget and the budget for the rest of this particular run. -/
theorem partialPlay_eventual (S : Strategy) (O : Lang) (c : Cert)
    (settles : ∀ q, ∃ t, ∀ u, t ≤ u → c q u = some (O q))
    (x h : Word) (k : Nat) :
    ∃ t, ∀ u, t ≤ u → partialPlay S (fun q => c q u) x h k = some (play S O x h k) := by
  induction k generalizing h with
  | zero => exact ⟨0, fun _ _ => rfl⟩
  | succ k ih =>
    by_cases stop : (S x h).1 = true
    · exact ⟨0, fun _ _ => by simp [partialPlay, play, stop]⟩
    obtain ⟨m, hm⟩ := settles (S x h).2
    obtain ⟨n, hn⟩ := ih (O (S x h).2 :: h)
    refine ⟨max m n, ?_⟩
    intro u hu
    simp only [partialPlay, play, if_neg stop, hm u (by omega)]
    exact hn u (by omega)

theorem TRed.pre {L : Library} {X Y D : Lang} (hL : Adequate L)
    (hx : PRed L X Y) (hy : TRed L Y D) : TRed L X D := by
  obtain ⟨e, rfl⟩ := hL.complete hx
  obtain ⟨c, fc, _, mc, ec⟩ := hy
  let C : Cert := fun w t => partialPlay (L.strategy e) (fun q => c q t)
    w [] (clock (L.exponent e) w)
  have mono : ∀ w t n b, t ≤ n → C w t = some b → C w n = some b :=
    fun w t n b le => partialPlay_mono _ (O := fun q => c q t) (O' := fun q => c q n)
      (fun q a => mc q t n a le) w [] _ b
  have settles : ∀ w, ∃ t, ∀ u, t ≤ u → C w u = some (L.run e Y w) :=
    fun w => partialPlay_eventual (L.strategy e) Y c ec w [] (clock (L.exponent e) w)
  refine ⟨C, Fast.partialRun (.next e) fc (.pow (L.exponent e)), ?_, mono, settles⟩
  intro w t b he
  obtain ⟨n, hn⟩ := settles w
  have hv := mono w t (max t n) b (Nat.le_max_left _ _) he
  exact Option.some.inj (hv.symm.trans (hn _ (Nat.le_max_right _ _)))

end Robust
