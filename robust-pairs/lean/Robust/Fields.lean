import Robust.FPTactic

namespace Robust.Low.FP
variable {D : Lang}

theorem marked : FP D (fun p : Word × Word => Robust.marked p.1 p.2) := FP.wire

private def consume (p : Word × Word) : Word × Word :=
  if p.1.headD false then
    if p.1.tail.isEmpty then p else
      (p.1.tail.tail, p.1.tail.headD false :: p.2)
  else p

private theorem fp_consume : FP D consume :=
  .cond (head.comp .fst) (.cond (empty.comp (tail.comp .fst)) .ident
    (.pair (tail.comp (tail.comp .fst))
      (cons.comp (.pair (head.comp (tail.comp .fst)) .snd)))) .ident

private def readTo (p : Word × Word) : Nat → Word × Word
  | 0 => p
  | n+1 => consume (readTo p n)

private theorem read_more (p : Word × Word) (n : Nat) :
    readTo p (n+1) = readTo (consume p) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [readTo, ih, ← readTo]

private theorem read_fixed (p : Word × Word) (n : Nat) (h : consume p = p) :
    readTo p n = p := by
  induction n with
  | zero => rfl
  | succ n ih => rw [readTo, ih, h]

private theorem read_small (p : Word × Word) (n : Nat) :
    size (readTo p n) ≤ size p := by
  suffices q : ∀ z, size (consume z) ≤ size z by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih => exact Nat.le_trans (q _) ih
  rintro ⟨w,t⟩
  simp only [consume]
  split
  · split
    · exact Nat.le_refl _
    · rename_i h
      simp at h
      have : w.tail.length ≠ 0 := fun e => h (List.length_eq_zero_iff.mp e)
      simp; simp at this; omega
  · exact Nat.le_refl _

private theorem read_result (n : Nat) (w acc : Word) (h : w.length ≤ n) :
    let p := readTo (w,acc) n
    (p.2.reverse,p.1.tail) = (acc.reverse ++ (Robust.splitMark w).1,(Robust.splitMark w).2) := by
  induction n generalizing w acc with
  | zero =>
    have : w = [] := by simpa using h
    subst w
    simp [readTo, Robust.splitMark]
  | succ n ih =>
    cases w with
    | nil => simp [read_fixed ([],acc) _ (by rfl), Robust.splitMark]
    | cons b t =>
      cases b with
      | false => simp [read_fixed (false :: t,acc) _ (by rfl), Robust.splitMark]
      | true =>
        cases t with
        | nil => simp [read_fixed ([true],acc) _ (by rfl), Robust.splitMark]
        | cons c t =>
          simp only [List.length_cons] at h
          rw [read_more]
          simpa [consume, Robust.splitMark] using ih t (c::acc) (by omega)

theorem splitMark : FP D Robust.splitMark := by
  have run : FP D (fun w : Word => readTo (w,[]) w.length) := by
    apply FP.iter (s := fun w i => readTo (w,[]) i) .len (.pair .ident (.const [])) fp_consume
    · intros; rfl
    · refine ⟨.add (.mul (.fixed 2) .arg) (.fixed 1), fun w i _ => ?_⟩
      simpa [Budget.eval] using read_small (w,[]) i
  refine (FP.pair (reverse.comp (.comp .snd run)) (tail.comp (.comp .fst run))).congr ?_
  intro w
  simpa only [List.reverse_nil,List.nil_append] using read_result w.length w [] (Nat.le_refl _)

end Robust.Low.FP
