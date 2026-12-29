import Robust.BlockCodeWords

/-! # Decoding a marked product on binary stacks -/

namespace Robust.Low

variable {D : Lang} {s : Store} {i j k : Nat} {v w z : Word}

private def readBody (i j k : Nat) : Cmd :=
  .ifOne i
    (.seq (.pop i) (.seq (.ifOne i (.push j true) (.push j false)) (.pop i)))
    (.pop k)

private theorem read_loop (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hi : s i = marked w z) (hj : s j = v) (hk : s k = [true]) :
    Runs D (.whileNonempty k (readBody i j k)) s
      (put (put (put s k []) i (false::z)) j (w.reverse ++ v)) (9*w.length+6) := by
  induction w generalizing s v with
  | nil =>
    have step : Runs D (readBody i j k) s (put s k []) 3 :=
      .zero (by rw [hi]; rfl) (Runs.pop.after (by rw [hk]; rfl))
    have fin := Runs.more (by simp [hk]) step (.done (put_same _ _ _))
    simp only [List.reverse_nil,List.nil_append]
    refine fin.after ?_
    have pi : put s k [] i = false::z := by rw [put_other ik,hi]; rfl
    have pj : put s k [] j = v := by rw [put_other jk,hj]
    rw [← pi,put_self,← pj,put_self]
  | cons a w ih =>
    have pop1 : Runs D (.pop i) s (put s i (a::marked w z)) 1 :=
      Runs.pop.after (by rw [hi]; rfl)
    have branch : Runs D (.ifOne i (.push j true) (.push j false))
        (put s i (a::marked w z)) (put (put s i (a::marked w z)) j (a::v)) 3 := by
      have push : Runs D (.push j a) (put s i (a::marked w z))
          (put (put s i (a::marked w z)) j (a::v)) 1 :=
        Runs.push.after (by rw [put_other (Ne.symm ij),hj])
      cases a
      · exact .zero (by rw [put_same]; rfl) push
      · exact .one (by rw [put_same]; rfl) push
    have pop2 : Runs D (.pop i) (put (put s i (a::marked w z)) j (a::v))
        (put (put s i (marked w z)) j (a::v)) 1 :=
      Runs.pop.after (by rw [put_other ij, put_same,put_comm ij,put_overwrite]; rfl)
    have step : Runs D (readBody i j k) s (put (put s i (marked w z)) j (a::v)) 7 :=
      .one (by rw [hi]; rfl) (.seq pop1 (.seq branch pop2))
    have rem := ih (s := put (put s i (marked w z)) j (a::v)) (v := a::v)
      (by simp [ij]) (by simp) (by simp [Ne.symm ik, Ne.symm jk, hk])
    rw [put_comm (Ne.symm jk) _ _ ([] : Word),put_comm (Ne.symm ik) _ _ ([] : Word),
      put_comm ij _ _ (false::z),put_overwrite,put_overwrite] at rem
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    exact (Runs.more (by simp [hk]) step rem).weaken (by simp; omega)

def separate (i j k : Nat) : Cmd :=
  .seq (.push k true) (.seq (.whileNonempty k (readBody i j k)) (.pop i))

theorem run_separate (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hi : s i = marked w z) (hj : s j = []) (hk : s k = []) :
    Runs D (separate i j k) s (put (put s i z) j w.reverse) (9*w.length+8) := by
  have push : Runs D (.push k true) s (put s k [true]) 1 := Runs.push.after (by rw [hk])
  have loop := read_loop (D := D) (s := put s k [true]) ij ik jk
    (w := w) (z := z) (v := []) (by simp [ik, hi]) (by simp [jk,hj]) (by simp)
  rw [put_overwrite, show put s k [] = s by rw [← hk,put_self], List.append_nil] at loop
  have last : Runs D (.pop i) (put (put s i (false::z)) j w.reverse)
      (put (put s i z) j w.reverse) 1 :=
    Runs.pop.after (by rw [put_other ij, put_same,put_comm ij,put_overwrite]; rfl)
  exact (push.seq (loop.seq last)).weaken (by omega)

def selectLeft (i j k : Nat) : Cmd :=
  .seq (separate i j k) (.seq (clear i) (move j i))

def selectRight (i j k : Nat) : Cmd :=
  .seq (separate i j k) (clear j)

theorem run_left (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hi : s i = marked w z) (hj : s j = []) (hk : s k = []) :
    Runs D (selectLeft i j k) s (put s i w) (16*w.length+3*z.length+10) := by
  have split := run_separate (D := D) ij ik jk hi hj hk
  have zap := run_clear (D := D) (show put (put s i z) j w.reverse i = z by simp [ij])
  rw [put_comm ij _ _ ([] : Word),put_overwrite] at zap
  have rev := run_move (D := D) (Ne.symm ij) (put_same (put s i []) j w.reverse)
    (show put (put s i []) j w.reverse i = [] by simp [ij])
  refine ((split.seq (zap.seq rev)).weaken ?_).after ?_
  · simp; omega
  · rw [put_overwrite, put_comm ij _ _ (w.reverse.reverse ++ []),
      put_overwrite, List.reverse_reverse, List.append_nil, ← hj, put_comm (Ne.symm ij), put_self]

theorem run_right (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hi : s i = marked w z) (hj : s j = []) (hk : s k = []) :
    Runs D (selectRight i j k) s (put s i z) (12*w.length+9) := by
  have split := run_separate (D := D) ij ik jk hi hj hk
  have zap := run_clear (D := D) (put_same (put s i z) j w.reverse)
  refine ((split.seq zap).weaken ?_).after ?_
  · simp; omega
  · rw [put_overwrite, ← hj, put_comm (Ne.symm ij), put_self]

def setConst (i : Nat) (v : Word) : Cmd := .seq (clear i) (write i v)

theorem run_const (hi : s i = w) (v : Word) :
    Runs D (setConst i v) s (put s i v) (3*w.length+1+v.length) := by
  exact ((run_clear hi).seq (run_write (put_same s i []) v)).after (by simp)

def top (i : Nat) : Cmd := .ifOne i (setConst i [true]) (setConst i [false])

theorem run_top (hi : s i = w) :
    Runs D (top i) s (put s i [w.headD false]) (3*w.length+4) := by
  cases e : w.headD false
  · exact .zero (by rw [hi,e]) (run_const hi _)
  · exact .one (by rw [hi,e]) (run_const hi _)

def testEmpty (i : Nat) : Cmd := .ifEmpty i (setConst i [true]) (setConst i [false])

theorem run_isEmpty (hi : s i = w) :
    Runs D (testEmpty i) s (put s i [w.isEmpty]) (3*w.length+4) := by
  cases w with
  | nil => exact .empty hi (run_const hi [true])
  | cons b w => exact .nonempty (by simp [hi]) (run_const hi [false])

def ask (i : Nat) : Cmd := .seq (.query i i) (top i)

theorem run_ask (hi : s i = w) :
    Runs D (ask i) s (put s i [D w]) (3*w.length+8) := by
  have req : Runs D (.query i i) s (put s i (D w :: w)) 1 := Runs.query.after (by rw [hi])
  have last := run_top (D := D) (put_same s i (D w::w))
  rw [put_overwrite] at last
  exact (req.seq last).weaken (by simp; omega)

end Robust.Low
