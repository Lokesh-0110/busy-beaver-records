import Robust.BlockCode
import Robust.Feasible

/-!
# Word operations on a constant number of stacks

Each transfer specifies both the input and the resulting contents of every
stack, allowing the work stacks to be reused after the operation.
-/

namespace Robust.Low

variable {D : Lang} {s t u : Store} {i j k : Nat} {v w : Word} {b : Bool} {c : Cmd} {n : Nat}

theorem Runs.after (h : Runs D c s t n) (eq : t = u) : Runs D c s u n :=
  eq ▸ h

theorem Runs.before (h : Runs D c s t n) (eq : s = u) : Runs D c u t n :=
  eq ▸ h

def clear (i : Nat) : Cmd := .whileNonempty i (.pop i)

theorem run_clear (hi : s i = w) : Runs D (clear i) s (put s i []) (3*w.length+1) := by
  induction w generalizing s with
  | nil =>
    rw [show put s i [] = s by rw [← hi,put_self]]
    exact .done hi
  | cons a w ih =>
    have step : Runs D (.pop i) s (put s i w) 1 :=
      Runs.pop.after (by rw [hi]; rfl)
    have rem := ih (s := put s i w) (put_same _ _ _)
    rw [put_overwrite] at rem
    exact (Runs.more (by simp [hi]) step rem).weaken (by simp; omega)

def write (i : Nat) : Word → Cmd
  | [] => .skip
  | a::w => .seq (write i w) (.push i a)

theorem run_write (hi : s i = w) (z : Word) :
    Runs D (write i z) s (put s i (z ++ w)) z.length := by
  induction z with
  | nil =>
    simp only [List.nil_append, ← hi, put_self]
    exact .skip
  | cons a z ih =>
    exact (Runs.seq ih (Runs.push (b := a) (i := i))).after (by simp)

def drain (i j : Nat) (f : Bool → Word) : Cmd :=
  .whileNonempty i (.seq (.ifOne i (write j (f true)) (write j (f false))) (.pop i))

def send (f : Bool → Word) : Word → Word → Word
  | [], v => v
  | a::w, v => send f w (f a ++ v)

theorem run_drain (ij : i ≠ j) (hi : s i = w) (hj : s j = v)
    (f : Bool → Word) (bound : ∀ b, (f b).length ≤ 2) :
    Runs D (drain i j f) s (put (put s i []) j (send f w v)) (7*w.length+1) := by
  induction w generalizing s v with
  | nil =>
    have eq : put (put s i []) j v = s := by rw [← hi,put_self,← hj,put_self]
    rw [send, eq]
    exact .done hi
  | cons a w ih =>
    have step : Runs D (.ifOne i (write j (f true)) (write j (f false))) s
        (put s j (f a ++ v)) 4 := by
      cases a
      · exact .zero (by rw [hi]; rfl) ((run_write hj _).weaken (bound _))
      · exact .one (by rw [hi]; rfl) ((run_write hj _).weaken (bound _))
    have pop : Runs D (.pop i) (put s j (f a ++ v)) (put (put s i w) j (f a ++ v)) 1 :=
      Runs.pop.after (by rw [put_other ij, hi, put_comm ij]; rfl)
    have rem := ih (s := put (put s i w) j (f a ++ v)) (v := f a ++ v)
      (by simp [ij]) (by simp)
    rw [put_comm ij _ _ ([] : Word), put_overwrite, put_overwrite] at rem
    exact (Runs.more (by simp [hi]) (.seq step pop) rem).weaken (by simp; omega)

def move (i j : Nat) : Cmd := drain i j (fun b => [b])

private theorem send_reverse (w v : Word) :
    send (fun b => [b]) w v = w.reverse ++ v := by
  induction w generalizing v <;> simp [send, *]

theorem run_move (ij : i ≠ j) (hi : s i = w) (hj : s j = v) :
    Runs D (move i j) s (put (put s i []) j (w.reverse ++ v)) (7*w.length+1) := by
  rw [← send_reverse]
  exact run_drain ij hi hj _ (fun _ => by simp)

private theorem send_zeros (w v : Word) :
    send (fun _ => [false]) w v = List.replicate w.length false ++ v := by
  induction w generalizing v with
  | nil => simp [send]
  | cons _ _ ih => simp [send, ih, List.replicate_succ']

def count (i j : Nat) : Cmd := .seq (drain i j (fun _ => [false])) (move j i)

theorem run_count (ij : i ≠ j) (hi : s i = w) (hj : s j = []) :
    Runs D (count i j) s (put s i (pack w.length)) (14*w.length+2) := by
  have fst := run_drain (D := D) ij hi hj (fun _ => [false]) (fun _ => by simp)
  rw [send_zeros,List.append_nil] at fst
  have snd := run_move (D := D) (Ne.symm ij)
    (put_same (put s i []) j (List.replicate w.length false))
    (show put (put s i []) j (List.replicate w.length false) i = [] by simp [ij])
  refine ((fst.seq snd).weaken ?_).after ?_
  · simp; omega
  · rw [put_overwrite,put_comm ij,put_overwrite,List.append_nil,List.reverse_replicate]
    exact (show put (put s i (pack w.length)) j [] = put s i (pack w.length) by
      rw [← hj,put_comm (Ne.symm ij),put_self])


private theorem send_marked (w x v : Word) :
    send (fun b => [true,b]) w (marked x v) = marked (w.reverse ++ x) v := by
  induction w generalizing x with
  | nil => simp [send]
  | cons a w ih =>
    rw [send]
    change send _ w (marked (a::x) v) = _
    rw [ih]
    simp

/-- Prepend the marked version of register j to i. Use k to reverse j. -/
def join (i j k : Nat) : Cmd :=
  .seq (move j k) (.seq (.push i false) (drain k i (fun b => [true,b])))

theorem run_join (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hi : s i = w) (hj : s j = v) (hk : s k = []) :
    Runs D (join i j k) s (put (put s j []) i (marked v w)) (14*v.length+3) := by
  have fst := run_move (D := D) jk hj hk
  rw [List.append_nil] at fst
  let u := put (put s j []) k v.reverse
  have push : Runs D (.push i false) u (put u i (marked [] w)) 1 :=
    Runs.push.after (by simp [u,ij,ik,hi,marked])
  have snd := run_drain (D := D) (Ne.symm ik)
    (show put u i (marked [] w) k = v.reverse by simp [u, Ne.symm ik])
    (put_same u i (marked [] w)) (fun b => [true,b]) (fun _ => by simp)
  rw [send_marked, List.reverse_reverse, List.append_nil] at snd
  refine ((fst.seq (push.seq snd)).weaken ?_).after ?_
  · simp; omega
  · unfold u
    rw [put_comm (Ne.symm ik) _ _ ([] : Word),put_overwrite,put_overwrite,
      show put (put s j []) k [] = put s j [] by rw [← hk,put_comm (Ne.symm jk),put_self]]

/-- Duplicate the reversal of stack i onto stacks j and k. -/
def twins (i j k : Nat) : Cmd :=
  .whileNonempty i (.seq (.ifOne i (.seq (.push j true) (.push k true))
    (.seq (.push j false) (.push k false))) (.pop i))

theorem run_twins (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hi : s i = w) (hj : s j = v) {z : Word} (hk : s k = z) :
    Runs D (twins i j k) s
      (put (put (put s i []) j (w.reverse ++ v)) k (w.reverse ++ z)) (7*w.length+1) := by
  induction w generalizing s v z with
  | nil =>
    simp only [List.reverse_nil, List.nil_append]
    have q : put (put (put s i []) j v) k z = s := by
      rw [← hi,put_self,← hj,put_self,← hk,put_self]
    rw [q]
    exact .done hi
  | cons a w ih =>
    have step : Runs D (.ifOne i (.seq (.push j true) (.push k true))
          (.seq (.push j false) (.push k false))) s
          (put (put s j (a::v)) k (a::z)) 4 := by
      have mid : Runs D (.seq (.push j a) (.push k a)) s
          (put (put s j (a::v)) k (a::z)) 2 :=
        (Runs.seq (Runs.push (s := s) (i := j) (b := a))
          (Runs.push (i := k) (b := a))).after (by rw [hj, put_other (Ne.symm jk), hk])
      cases a
      · exact .zero (by rw [hi]; rfl) mid
      · exact .one (by rw [hi]; rfl) mid
    have pop : Runs D (.pop i) (put (put s j (a::v)) k (a::z))
        (put (put (put s i w) j (a::v)) k (a::z)) 1 :=
      Runs.pop.after (by rw [put_other ik, put_other ij, hi, put_comm ik, put_comm ij]; rfl)
    have rem := ih (s := put (put (put s i w) j (a::v)) k (a::z)) (v := a::v) (z := a::z)
      (by simp [ik,ij]) (by simp [jk]) (by simp)
    rw [put_comm ik _ _ ([] : Word), put_comm ij _ _ ([] : Word), put_overwrite,
      put_comm jk _ _ (w.reverse ++ a::v), put_overwrite, put_overwrite] at rem
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    exact (Runs.more (by simp [hi]) (.seq step pop) rem).weaken (by simp; omega)

def copy (i j k : Nat) : Cmd := .seq (move i k) (twins k i j)

theorem run_copy (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hi : s i = w) (hj : s j = []) (hk : s k = []) :
    Runs D (copy i j k) s (put s j w) (14*w.length+2) := by
  have fst := run_move (D := D) ik hi hk
  rw [List.append_nil] at fst
  have snd := run_twins (D := D) (Ne.symm ik) (Ne.symm jk) ij
    (put_same (put s i []) k w.reverse) (v := []) (z := []) (by simp [ik])
    (by simp [jk, Ne.symm ij, hj])
  refine ((fst.seq snd).weaken ?_).after ?_
  · simp; omega
  · simp only [List.reverse_reverse, List.append_nil]
    rw [put_overwrite, put_comm ik _ _ w, put_overwrite, ← hi, put_self, ← hk, put_self]

end Robust.Low
