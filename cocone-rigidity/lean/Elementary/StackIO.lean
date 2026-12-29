module
public import Elementary.StackToken

/-!
# Converting between binary input and unary work values

For the input we repeatedly subtract one in binary. In the other direction
each unary mark triggers a binary increment on the query stack. Both routines
save the length of a carry or borrow on another stack. A shared description
of consecutive words handles the change in word length at an overflow.
-/
@[expose] public section
open OAI.TuringRigidity

namespace Elementary.Stack
namespace IOCode
open Flow

def tick (d : Move) : Flow := atomic (fun _ => d)

private theorem tick_does (d : Move) (X : Oracle) (u : Work) :
    (tick d).Does X u (u.act d) 1 := one _ _ _

private theorem walk {X : Oracle} {b : View → Bool} {p : Flow}
    (w : ℕ → ℕ → Work) (n c : ℕ)
    (hz : b ((w 0 n).peek X) = false)
    (hs : ∀ j k, j + 1 + k = n → b ((w (j+1) k).peek X) = true ∧
      p.Does X (w (j+1) k) (w j (k+1)) c) :
    (loop b p).Does X (w n 0) (w 0 n) (n * (c+1) + 1) := by
  suffices ∀ j k, j + k = n →
      (loop b p).Does X (w j k) (w 0 n) (j * (c+1) + 1) from this n 0 rfl
  intro j
  induction j with
  | zero =>
    intro k hk
    rw [show k = n by omega, Nat.zero_mul]
    exact stop hz
  | succ j ih =>
    intro k hk
    obtain ⟨h, d⟩ := hs j k hk
    exact (again h d (ih (k+1) (by omega))).mono (by rw [Nat.succ_mul]; omega)

private theorem walk_tick {X : Oracle} {b : View → Bool} {d : Move}
    (w : ℕ → ℕ → Work) (n : ℕ)
    (hz : b ((w 0 n).peek X) = false)
    (hs : ∀ j k, b ((w (j+1) k).peek X) = true ∧ (w (j+1) k).act d = w j (k+1)) :
    (loop b (tick d)).Does X (w n 0) (w 0 n) (2*n+1) := by
  rw [Nat.mul_comm 2 n]
  apply walk w n 1 hz
  intro j k _
  refine ⟨(hs j k).1, ?_⟩
  rw [← (hs j k).2]
  exact tick_does _ _ _

private inductive Next : Tape → Tape → Prop
  | longer : Next [] [false]
  | same (w : Tape) : Next (false :: w) (true :: w)

private theorem consecutive (w : Tape) : ∃ m s t, m ≤ index w ∧
    w = List.replicate m true ++ s ∧
    input (index w + 1) = List.replicate m false ++ t ∧ Next s t := by
  induction w with
  | nil =>
    refine ⟨0, [], [false], le_rfl, rfl, ?_, .longer⟩
    change input 1 = [false]
    rw [input, show 0/2 = 0 by rfl, input]
    rfl
  | cons b w ih =>
    cases b with
    | false =>
      refine ⟨0, false :: w, true :: w, Nat.zero_le _, rfl, ?_, .same w⟩
      rw [show index (false :: w) + 1 = index (true :: w) by simp [index], input_index]
      rfl
    | true =>
      obtain ⟨m,s,t,hm,hw,ht,hst⟩ := ih
      refine ⟨m+1, s, t, ?_, ?_, ?_, hst⟩
      · rw [index]; omega
      · rw [List.replicate_succ, List.cons_append, ← hw]
      · rw [show index (true :: w) + 1 = index (false :: input (index w + 1)) by
              simp only [index, Bool.toNat_true, Bool.toNat_false, index_input]; omega,
            input_index, ht, List.replicate_succ, List.cons_append]

private theorem neighbors (n : ℕ) : ∃ m s t, m ≤ n ∧
    input n = List.replicate m true ++ s ∧
    input (n+1) = List.replicate m false ++ t ∧ Next s t := by
  simpa only [index_input] using consecutive (input n)

/-! ## Binary increment on the query stack -/

def carry := loop (fun v => v.z == some true) (tick ⟨.stay, .push true, .pop⟩)
def incrementBit := branch (fun v => v.z.isSome)
    ((tick ⟨.stay, .stay, .pop⟩).seq (tick ⟨.stay, .stay, .push true⟩))
    (tick ⟨.stay, .stay, .push false⟩)
def restoreZeros := loop (fun v => v.r == some true) (tick ⟨.stay, .pop, .push false⟩)
def increment := (carry.seq incrementBit).seq restoreZeros

private theorem run_carry (X : Oracle) (m : ℕ) (l r s : Tape) (hs : (s.head? == some true) = false) :
    carry.Does X ⟨l, r, List.replicate m true ++ s⟩ ⟨l, List.replicate m true ++ r, s⟩ (2*m+1) := by
  apply walk_tick (fun j k => ⟨l, List.replicate k true ++ r, List.replicate j true ++ s⟩) m hs
  intro j k
  rw [List.replicate_succ, List.replicate_succ]
  exact ⟨rfl, rfl⟩

private theorem run_incrementBit (X : Oracle) (l r : Tape) {s t : Tape} (h : Next s t) :
    incrementBit.Does X ⟨l,r,s⟩ ⟨l,r,t⟩ 3 := by
  cases h with
  | longer =>
    apply Does.mono (i := 2) _ (by decide)
    apply no (i := 1) rfl
    exact tick_does _ _ _
  | same w =>
    apply yes (i := 2) rfl
    exact (tick_does _ _ _).seq (tick_does _ _ _)

private theorem run_restoreZeros (X : Oracle) (m : ℕ) (l r t : Tape) :
    restoreZeros.Does X ⟨l, tok m r, t⟩ ⟨l, false :: r, List.replicate m false ++ t⟩ (2*m+1) := by
  apply walk_tick (fun j k => ⟨l, tok j r, List.replicate k false ++ t⟩) m rfl
  intro j k
  rw [tok_succ, List.replicate_succ]
  exact ⟨rfl, rfl⟩

private theorem run_increment (X : Oracle) (i : ℕ) (l r : Tape) :
    increment.Does X ⟨l, false :: r, input i⟩ ⟨l, false :: r, input (i+1)⟩ (4*i+5) := by
  obtain ⟨m,s,t,hm,e,f,h⟩ := neighbors i
  rw [e,f]
  have a := run_carry X m l (false :: r) s (by cases h <;> rfl)
  have b := run_incrementBit X l (tok m r) h
  have c := run_restoreZeros X m l r t
  exact ((a.seq b).seq c).mono (by omega)

/-! ## Binary decrement on the left stack -/

def borrow := loop (fun v => v.l == some false) (tick ⟨.pop, .stay, .push true⟩)
def decrementBit := branch (fun v => v.l.isSome)
    ((tick ⟨.pop, .stay, .stay⟩).seq (tick ⟨.push false, .stay, .stay⟩))
    (tick ⟨.stay, .stay, .pop⟩)
def restoreOnes := loop (fun v => v.z.isSome) (tick ⟨.push true, .stay, .pop⟩)
def decrement := (borrow.seq decrementBit).seq restoreOnes

private theorem run_borrow (X : Oracle) (m : ℕ) (r t : Tape) (ht : (t.head? == some false) = false) :
    borrow.Does X ⟨List.replicate m false ++ t, r, []⟩ ⟨t, r, List.replicate m true⟩ (2*m+1) := by
  apply walk_tick (fun j k => ⟨List.replicate j false ++ t, r, List.replicate k true⟩) m ht
  intro j k
  rw [List.replicate_succ, List.replicate_succ]
  exact ⟨rfl, rfl⟩

private theorem run_borrowBit (X : Oracle) (m : ℕ) (r : Tape) {s t : Tape} (h : Next s t) :
    (borrow.seq decrementBit).Does X
      ⟨List.replicate m false ++ t, r, []⟩ ⟨s, r, List.replicate m true⟩ (2*m+6) := by
  cases h with
  | longer =>
    rw [← List.replicate_succ', ← List.append_nil (List.replicate (m+1) false)]
    have a := run_borrow X (m+1) r [] rfl
    have b : decrementBit.Does X ⟨[],r,List.replicate (m+1) true⟩ ⟨[],r,List.replicate m true⟩ 2 := by
      rw [List.replicate_succ]
      apply no (i := 1) rfl
      exact tick_does _ _ _
    exact (a.seq b).mono (by omega)
  | same w =>
    have a := run_borrow X m r (true :: w) rfl
    have b : decrementBit.Does X ⟨true :: w,r,List.replicate m true⟩
        ⟨false :: w,r,List.replicate m true⟩ 3 := by
      apply yes (i := 2) rfl
      exact (tick_does _ _ _).seq (tick_does _ _ _)
    exact (a.seq b).mono (by omega)

private theorem run_restoreOnes (X : Oracle) (m : ℕ) (r s : Tape) :
    restoreOnes.Does X ⟨s, r, List.replicate m true⟩ ⟨List.replicate m true ++ s, r, []⟩
      (2*m+1) := by
  apply walk_tick (fun j k => ⟨List.replicate k true ++ s, r, List.replicate j true⟩) m rfl
  intro j k
  rw [List.replicate_succ, List.replicate_succ]
  exact ⟨rfl, rfl⟩

private theorem run_decrement (X : Oracle) (i : ℕ) (r : Tape) :
    decrement.Does X ⟨input (i+1), r, []⟩ ⟨input i, r, []⟩ (4*i+7) := by
  obtain ⟨m,s,t,hm,e,f,h⟩ := neighbors i
  rw [e,f]
  exact ((run_borrowBit X m r h).seq (run_restoreOnes X m r s)).mono (by omega)

/-! ## Repeating the binary operations and cleaning up -/

def countDown := loop (fun v => v.l.isSome)
  (decrement.seq (tick ⟨.stay, .push true, .stay⟩))

def countUp := loop (fun v => v.l == some true)
  ((tick ⟨.pop, .stay, .stay⟩).seq increment)

private theorem run_countDown (X : Oracle) (n : ℕ) :
    countDown.Does X ⟨input n, [], []⟩ ⟨[], List.replicate n true, []⟩ (n*(4*n+8+1)+1) := by
  have h : countDown.Does X ⟨input n, [], []⟩ ⟨input 0, List.replicate n true, []⟩
      (n*(4*n+8+1)+1) := by
    apply walk (fun j k => ⟨input j, List.replicate k true, []⟩) n (4*n+8)
    · rw [input]; rfl
    intro j k hj
    refine ⟨?_, ?_⟩
    · rw [input]; rfl
    rw [List.replicate_succ]
    exact ((run_decrement X j _).seq (tick_does _ _ _)).mono (by omega)
  simpa only [input] using h

private theorem run_countUp (X : Oracle) (n : ℕ) (l r : Tape) :
    countUp.Does X ⟨tok n l, false :: r, []⟩ ⟨false :: l, false :: r, input n⟩
      (n*(4*n+8+1)+1) := by
  have h : countUp.Does X ⟨tok n l, false :: r, input 0⟩ ⟨tok 0 l, false :: r, input n⟩
      (n*(4*n+8+1)+1) := by
    apply walk (fun j k => ⟨tok j l, false :: r, input k⟩) n (4*n+8) rfl
    intro j k hj
    rw [tok_succ]
    refine ⟨rfl, ?_⟩
    exact ((tick_does _ _ _).seq (run_increment X k _ _)).mono (by omega)
  simpa only [tok_zero, input] using h

def returnMarks := loop (fun v => v.r.isSome) (tick ⟨.push true, .pop, .stay⟩)

private theorem run_returnMarks (X : Oracle) (n : ℕ) :
    returnMarks.Does X ⟨[false], List.replicate n true, []⟩ ⟨tok n [], [], []⟩ (2*n+1) := by
  apply walk_tick (fun j k => ⟨tok k [], List.replicate j true, []⟩) n rfl
  intro j k
  rw [tok_succ, List.replicate_succ]
  exact ⟨rfl, rfl⟩

def answer := atomic (fun v => ⟨if v.bit then .push true else .stay, .pop, .stay⟩)

private theorem run_answer (X : Oracle) (n : ℕ) (l r : Tape) :
    answer.Does X ⟨false :: l, false :: r, input n⟩ ⟨tok (X n).toNat l, r, input n⟩ 1 := by
  have h := one (fun v => ⟨if v.bit then .push true else .stay, .pop, .stay⟩) X
    ⟨false :: l, false :: r, input n⟩
  simp only [Work.act, Work.peek, index_input] at h
  cases e : X n <;> rw [e] at h <;> exact h

def clearQuery := loop (fun v => v.z.isSome) (tick ⟨.stay, .stay, .pop⟩)

private theorem run_clearQuery (X : Oracle) (l r z : Tape) :
    clearQuery.Does X ⟨l,r,z⟩ ⟨l,r,[]⟩ (2*z.length+1) := by
  induction z with
  | nil => exact stop rfl
  | cons a z ih =>
    exact (again rfl (tick_does ⟨.stay,.stay,.pop⟩ X ⟨l,r,a::z⟩) ih).mono (by rw [List.length_cons]; omega)

end IOCode

open IOCode

def inputFlow : Flow :=
  (countDown.seq (tick ⟨.push false, .stay, .stay⟩)).seq returnMarks

def queryFlow : Flow :=
  (((tick ⟨.stay, .push false, .stay⟩).seq countUp).seq answer).seq clearQuery

def inputCost : Clock :=
  .add (.mul .input (.add (.add (.mul (.num 4) .input) (.num 8)) (.num 1)))
    (.add (.mul (.num 2) .input) (.num 4))

def queryCost : Clock := inputCost

theorem run_input (X : Oracle) (i : ℕ) :
    Flow.Does inputFlow X ⟨input i,[],[]⟩ ⟨tok i [],[],[]⟩ (inputCost.val i) := by
  have a := run_countDown X i
  have b := tick_does ⟨.push false, .stay, .stay⟩ X ⟨[], List.replicate i true, []⟩
  exact ((a.seq b).seq (run_returnMarks X i)).mono (by simp only [inputCost, Clock.val]; omega)

theorem run_query (X : Oracle) (j : ℕ) (l r : Tape) :
    Flow.Does queryFlow X ⟨tok j l,r,[]⟩ ⟨tok (X j).toNat l,r,[]⟩ (queryCost.val j) := by
  have a := tick_does ⟨.stay, .push false, .stay⟩ X ⟨tok j l,r,[]⟩
  have h := ((a.seq (run_countUp X j l r)).seq (run_answer X j l r)).seq
    (run_clearQuery X _ _ _)
  exact h.mono (by
    simp only [queryCost, inputCost, Clock.val]
    have := input_length_bound j
    omega)

end Elementary.Stack
