import Robust.Fields
import Robust.Value
import Robust.Fuel

/-!
# Sampling and indexing the finite word pool

To extract the i-th word, descend the tree of layers by comparing its
index against the length of the left subtree. No intermediate list of
words is needed. The same bounded transducer also decodes word literals.
-/

namespace Robust.Low.FP

variable {D : Lang} {α : Type} [Wire α]

/-- A true first field emits the bit in the second field and continues
with the remainder. A false first field terminates the output. -/
private def collect (read : α → Bool × Bool × α) (x : α) : Nat → Word
  | 0 => []
  | n+1 => if (read x).1 then (read x).2.1 :: collect read (read x).2.2 n else []

private def bump (read : α → Bool × Bool × α) (p : α × Word) : α × Word :=
  if (read p.1).1 then ((read p.1).2.2, (read p.1).2.1 :: p.2) else p

private def orbit (read : α → Bool × Bool × α) (p : α × Word) : Nat → α × Word
  | 0 => p
  | i+1 => bump read (orbit read p i)

omit [Wire α] in
private theorem orbit_succ (read : α → Bool × Bool × α) (p : α × Word) (i : Nat) :
    orbit read p (i+1) = orbit read (bump read p) i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (bump read) ih

private theorem orbit_bound {read : α → Bool × Bool × α}
    (small : ∀ x, size (read x).2.2 ≤ size x) (p : α × Word) (i : Nat) :
    size (orbit read p i) ≤ size p + i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [orbit]
    generalize orbit read p i = v at *
    obtain ⟨x,w⟩ := v
    have hx := small x
    simp only [bump,size_pair,size_word] at ih ⊢
    split <;> simp only [size_pair,size_word,List.length_cons] <;> omega

omit [Wire α] in
private theorem orbit_collect (read : α → Bool × Bool × α) (x : α) (w : Word) (n : Nat) :
    (orbit read (x,w) n).2 = (collect read x n).reverse ++ w := by
  induction n generalizing x w with
  | zero => rfl
  | succ n ih =>
    rw [orbit_succ, collect]
    simp only [bump]
    split
    · rw [ih]; simp
    · rename_i off
      rw [ih]
      cases n with
      | zero => rfl
      | succ k => simp [collect, off]

private theorem fp_collect {read : α → Bool × Bool × α}
    (hr : FP D read) (small : ∀ x, size (read x).2.2 ≤ size x) :
    FP D (fun p : α × Nat => collect read p.1 p.2) := by
  have step : FP D (bump read) := by
    exact .cond (hr.comp .fst).getL
      (.pair (hr.comp .fst).getR.getR ((hr.comp .fst).getR.getL.prepend .snd)) .ident
  have run : FP D (fun p : α × Nat => orbit read (p.1, []) p.2) := by
    refine .iter (s := fun p i => orbit read (p.1,[]) i) .snd (.pair .fst (.const []))
      step (by intros; rfl) ⟨.arg, ?_⟩
    rintro ⟨x,n⟩ i hi
    have hb := orbit_bound small (x,[]) i
    simp only [size_pair,size_word,List.length_nil,size_nat,Budget.eval] at hb ⊢
    omega
  exact (reverse.comp run.getR).congr (by intro p; simp [orbit_collect])

theorem share : FP D VM.share := by
  let step := fun p : Nat × Nat =>
    (p.1+1, if VM.charge (p.2+1) ≤ p.1+1 then p.2+1 else p.2)
  have sf : FP D step := by
    unfold step VM.charge
    all_goals repeat' fp_base
  have prog : FP D (fun n : Nat => (n, VM.share n)) := by
    refine .iter (s := fun _ i => (i,VM.share i)) .ident (.const _) sf ?_
      ⟨.add (.mul (.fixed 3) .arg) (.fixed 1), ?_⟩
    · intro n i hi; simp only [VM.share, step]
    · intro n i hi
      have bound : VM.share i ≤ i := by
        cases i with
        | zero => decide
        | succ i => exact Nat.le_of_lt (VM.share_lt (Nat.succ_pos _))
      simp only [size_pair,size_nat,Budget.eval]
      omega
  exact prog.getR

private def readDigit (n : Nat) : Bool × Bool × Nat :=
  (decide (1 ≤ n), decide ((n-1)%2 = 1), (n-1)/2)

private theorem decode_digits (n k : Nat) (h : n ≤ k) :
    VM.wordCode (collect readDigit n k) = n := by
  induction k generalizing n with
  | zero => simp [show n = 0 by omega,collect,VM.wordCode]
  | succ k ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [collect, readDigit, Nat.succ_sub_one, Nat.succ_pos, decide_true, if_true]
      rw [if_pos (by simp),VM.wordCode, ih _ (by omega)]
      unfold VM.bitCode
      split <;> simp_all <;> omega

theorem decodeWord : FP D VM.decodeWord := by
  have dig : FP D readDigit :=
    .pair ((FP.const 1).atMost .ident)
      (.pair ((mod2.comp (.minus .ident (.const 1))).equal (.const 1))
        (half.comp (.minus .ident (.const 1))))
  have h := (fp_collect dig (by intro x; simp [readDigit]; omega)).comp (.pair .ident .ident)
  refine h.congr ?_
  intro n
  exact (VM.decodeWord_wordCode _).symm.trans
    (congrArg VM.decodeWord (decode_digits n n (Nat.le_refl _)))

theorem wordCount : FP D (fun n : Nat => (words n).length) := by
  have count := capPow.comp (.pair (.const 2) (.pair (lg.comp (succ (D := D))) succ))
  refine (pred.comp count).congr ?_
  intro n
  dsimp only
  rw [capPow_eq,Nat.min_eq_right (Nat.log2_self_le (Nat.succ_ne_zero n)),
    ← shortWords_length]
  rfl

private def descend (p : Nat × Nat) : Bool × Bool × Nat × Nat :=
  let half := p.1 / 2
  (if p.2 = 0 then false else decide (p.2+1 ≤ p.1),
   decide (half+1 ≤ p.2),
   half,
   if p.2 ≤ half then p.2-1 else p.2-1-half)

private theorem descend_small (p : Nat × Nat) :
    size (descend p).2.2 ≤ size p := by
  rcases p with ⟨n,i⟩
  simp only [descend,size_pair,size_nat]
  split <;> omega

private theorem fp_descend : FP D descend := by
  have half' : FP D (fun p : Nat × Nat => p.1 / 2) := half.comp .fst
  have cond : FP D (fun p : Nat × Nat =>
      if p.2 = 0 then false else decide (p.2+1 ≤ p.1)) := by repeat' fp_base
  have bit := (half'.plus (.const 1)).atMost .snd
  have ix : FP D (fun p : Nat × Nat =>
      if p.2 ≤ p.1/2 then p.2-1 else p.2-1-p.1/2) :=
    testLe .snd half' (.minus .snd (.const 1)) (.minus (.minus .snd (.const 1)) half')
  exact .pair cond (.pair bit (.pair half' ix))

private theorem collect_at (s i : Nat) :
    collect descend ((shortWords s).length,i) s = (shortWords s).getD i [] := by
  induction s generalizing i with
  | zero => simp [shortWords,collect]
  | succ s ih =>
    cases i with
    | zero => rfl
    | succ i =>
      let w := shortWords s
      have len : (shortWords (s+1)).length = 2*w.length+1 := by
        simp [shortWords, w, Nat.two_mul]
      rw [collect,len]
      have half : (2*w.length+1)/2 = w.length := by omega
      simp only [descend,half,Nat.succ_ne_zero,if_false,decide_eq_true_eq,Nat.succ_sub_one]
      rw [shortWords, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
      by_cases h : i < w.length
      · rw [if_pos (by omega), if_pos (by omega), ih,
          List.getElem?_append_left (by simpa [w] using h)]
        simp [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem,
          show i < (shortWords s).length from h, show ¬w.length+1 ≤ i.succ by omega]
      · rw [List.getElem?_append_right (by simpa [w] using Nat.le_of_not_lt h),
          List.length_map]
        by_cases h' : i-w.length < w.length
        · rw [if_pos (by omega), if_neg (by omega), ih]
          simp [w, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem,
            show i-(shortWords s).length < (shortWords s).length from h',
            show (shortWords s).length ≤ i from Nat.le_of_not_lt h]
        · rw [if_neg (by omega), List.getElem?_eq_none (by simp only [List.length_map]
                                                           exact Nat.le_of_not_lt h')]
          rfl

theorem wordAt : FP D (fun p : Nat × Nat => (words p.1).getD p.2 []) := by
  have idx : FP D (fun p : Nat × Nat => (((words p.1).length,p.2),(p.1+1).log2)) :=
    .pair (.pair (wordCount.comp .fst) .snd) (lg.comp (succ.comp .fst))
  exact ((fp_collect fp_descend descend_small).comp idx).congr fun p =>
    collect_at (p.1+1).log2 p.2

end Robust.Low.FP
