import Robust.Programs

/-!
# Boolean quantifiers over short words

The loop counter indexes the list of words. A successful test exits
immediately. The stored bit stays unchanged throughout the search.
-/

namespace Robust

variable {L : Library} {D : Lang} {α : Type}

private def testWord (n : α → Nat) (p : α × Word → Bool) (z : α × Nat × Bool) :
    Bool × Bool × Bool :=
  (p (z.1, (words (n z.1)).getD z.2.1 []), true, z.2.2)

private theorem testWord_suffix (n : α → Nat) (p : α × Word → Bool) (x : α)
    (i k : Nat) (hk : i + k = (words (n x)).length) :
    loopRun (testWord n p) (fun _ => false) x i false k =
      ((words (n x)).drop i).any (fun w => p (x,w)) := by
  induction k generalizing i with
  | zero =>
    rw [List.drop_eq_nil_of_le (by omega)]
    rfl
  | succ k ih =>
    have hi : i < (words (n x)).length := by omega
    rw [List.drop_eq_getElem_cons hi, List.any_cons, loopRun]
    simp only [testWord, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi, Option.getD_some]
    cases p (x,(words (n x))[i]) with
    | true => rfl
    | false => exact ih (i+1) (by omega)

theorem Fast.anyW [Data α] {n : α → Nat} {p : α × Word → Bool}
    (hn : Fast L D n) (hp : Fast L D p) :
    Fast L D (fun x => (words (n x)).any (fun w => p (x,w))) := by
  have step : Fast L D (testWord n p) :=
    .pair (hp.comp (.pair .fst (.comp .wordAt (.pair (hn.comp .fst) (.comp .fst .snd)))))
      (.pair (.const true) (.comp .snd .snd))
  have eq : (fun x => (words (n x)).any (fun w => p (x,w))) =
      (fun x => loopRun (testWord n p) (fun _ => false) x 0 false (words (n x)).length) := by
    funext x
    exact (testWord_suffix n p x 0 _ (Nat.zero_add _)).symm
  rw [eq]
  refine .loop step (.const false) (.const false) (Fast.wordCount.comp hn) ?_
  intro a i s _
  simp only [testWord]
  omega

private theorem negated [Data α] {p : α → Bool} (hp : Fast L D p) :
    Fast L D (fun a => !p a) := by
  have eq : (fun a => !p a) = (fun a => if p a then false else true) := by
    funext a
    cases p a <;> rfl
  rw [eq]
  exact .cond hp (.const false) (.const true)

theorem Fast.allW [Data α] {n : α → Nat} {p : α × Word → Bool}
    (hn : Fast L D n) (hp : Fast L D p) :
    Fast L D (fun x => (words (n x)).all (fun w => p (x,w))) := by
  simp only [List.all_eq_not_any_not]
  exact negated (hn.anyW (negated hp))

end Robust

