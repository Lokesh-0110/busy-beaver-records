import Robust.TapeModel
import Robust.StackBackCore

/-!
# Compiling the multitape machine to binary stacks

The two sides of tape i occupy stacks 2i and 2i+3, respectively right
and left. Stack 1 is reserved for the answer to an oracle query. Each
instruction has six slots and executes at most four of them. All control
addresses are translated explicitly, including both arms of an oracle
branch. The simulation is uniform in the language used as the oracle.
-/

namespace Robust.TM

private def R (i : Nat) := 2*i
private def L (i : Nat) := 2*i+3

private def Stores (s : Config) (m : List Word) : Prop :=
  ∀ i, m.getD (R i) [] = (s.tapes i).right ∧ m.getD (L i) [] = (s.tapes i).left

private theorem initStores (x : Word) : Stores (initial x) [x] := by
  intro i
  cases i with
  | zero => exact ⟨rfl, rfl⟩
  | succ i =>
    simp only [initial, Nat.succ_ne_zero, if_false, R, L, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by simp <;> omega), List.getElem?_eq_none (by simp <;> omega)]
    exact ⟨rfl,rfl⟩

private theorem storeLeft {s : Config} {m : List Word} (h : Stores s m)
    (i : Nat) (b : Bool) :
    Stores (s.putNext i ((s.tapes i).writeLeft b))
      (Stack.put (R i) (b :: (s.tapes i).right)
        (Stack.put (L i) (s.tapes i).left.tail m)) := by
  intro j
  by_cases he : j = i
  · subst j
    simp only [Stack.get_put, Stack.get_put_other (R i) (L i) _ _ (by unfold R L; omega),
      Config.putNext, if_true, Tape.writeLeft, and_self]
  · simp only [Stack.get_put_other (R i) (R j) _ _ (by unfold R; omega),
      Stack.get_put_other (R i) (L j) _ _ (by unfold R L; omega),
      Stack.get_put_other (L i) (R j) _ _ (by unfold R L; omega),
      Stack.get_put_other (L i) (L j) _ _ (by unfold L; omega), Config.putNext, if_neg he]
    exact h j

private theorem storeRight {s : Config} {m : List Word} (h : Stores s m)
    (i : Nat) (b : Bool) :
    Stores (s.putNext i ((s.tapes i).writeRight b))
      (Stack.put (L i) (b :: (s.tapes i).left)
        (Stack.put (R i) (s.tapes i).right.tail m)) := by
  intro j
  by_cases he : j = i
  · subst j
    simp only [Stack.get_put, Stack.get_put_other (L i) (R i) _ _ (by unfold R L; omega),
      Config.putNext, if_true, Tape.writeRight, and_self]
  · simp only [Stack.get_put_other (R i) (R j) _ _ (by unfold R; omega),
      Stack.get_put_other (R i) (L j) _ _ (by unfold R L; omega),
      Stack.get_put_other (L i) (R j) _ _ (by unfold R L; omega),
      Stack.get_put_other (L i) (L j) _ _ (by unfold L; omega), Config.putNext, if_neg he]
    exact h j

private theorem storeErase {s : Config} {m : List Word} (h : Stores s m)
    (i : Nat) (e : (s.tapes i).left = []) :
    Stores (s.putNext i (s.tapes i).erase) (Stack.put (R i) (s.tapes i).right.tail m) := by
  intro j
  rw [Stack.get_put_other (R i) (L j) _ _ (by unfold R L; omega)]
  by_cases he : j = i
  · subst j; rw [Stack.get_put, (h i).2]; simp [Config.putNext, Tape.erase, e]
  · simp only [Config.putNext, if_neg he,
      Stack.get_put_other (R i) (R j) _ _ (by unfold R; omega)]
    exact h j

private theorem storeEraseLeft {s : Config} {m : List Word} (h : Stores s m)
    (i : Nat) (e : (s.tapes i).right = []) :
    Stores (s.putNext i (s.tapes i).eraseLeft) (Stack.put (L i) (s.tapes i).left.tail m) := by
  intro j
  rw [Stack.get_put_other (L i) (R j) _ _ (by unfold R L; omega)]
  by_cases he : j = i
  · subst j; rw [Stack.get_put, (h i).1]; simp [Config.putNext, Tape.eraseLeft, e]
  · simp only [Config.putNext, if_neg he,
      Stack.get_put_other (L i) (L j) _ _ (by unfold L; omega)]
    exact h j

private theorem storeSame {s : Config} {m : List Word} (h : Stores s m)
    (i : Nat) : Stores (s.putNext i (s.tapes i)) m := by
  intro j
  by_cases he : j = i
  · subst j; simpa [Config.putNext] using h i
  · simpa [Config.putNext, he] using h j

private theorem storeTmp {s : Config} {m : List Word} (h : Stores s m)
    (w : Word) : Stores s (Stack.put 1 w m) := by
  intro j
  rw [Stack.get_put_other 1 (R j) _ _ (by unfold R; omega),
    Stack.get_put_other 1 (L j) _ _ (by unfold L; omega)]
  exact h j

private def runAt (p : List Stack.Instr) (D : Lang) (pc : Nat) (m : List Word) (t : Nat) :=
  Stack.execute p D ⟨pc,m⟩ t

private theorem head {p : List Stack.Instr} {pc : Nat} {u : Stack.Instr}
    (h : p.getD pc (.jump pc) = u) (m : List Word) (D : Lang) (t : Nat) :
    runAt p D pc m (t+1) = match u with
      | .halt b => some b
      | .jump j => runAt p D j m t
      | .branch i a b c => runAt p D (branchTo (m.getD i []) a b c) m t
      | .push i b => runAt p D (pc+1) (Stack.put i (b :: m.getD i []) m) t
      | .pop i => runAt p D (pc+1) (Stack.put i (m.getD i []).tail m) t
      | .query i j => runAt p D (pc+1) (Stack.put j (D (m.getD i []) :: m.getD j []) m) t := by
  rw [runAt, Stack.execute]
  simp only [Stack.step, h]
  cases u <;> rfl

private def chunk (pc : Nat) (u : Instr) : List Stack.Instr :=
  let next := 6*(pc+1)
  let skip := Stack.Instr.jump next
  match u with
  | .halt b => [.halt b, skip, skip, skip, skip, skip]
  | .jump j => [.jump (6*j), skip, skip, skip, skip, skip]
  | .branch i a b c => [.branch (R i) (6*a) (6*b) (6*c), skip, skip, skip, skip, skip]
  | .branchLeft i a b c => [.branch (L i) (6*a) (6*b) (6*c), skip, skip, skip, skip, skip]
  | .left i b => [.pop (L i), .push (R i) b, skip, skip, skip, skip]
  | .right i b => [.pop (R i), .push (L i) b, skip, skip, skip, skip]
  | .erase i => [.branch (L i) (6*pc+1) next next, .pop (R i), skip, skip, skip, skip]
  | .eraseLeft i => [.branch (R i) (6*pc+1) next next, .pop (L i), skip, skip, skip, skip]
  | .query i no yes =>
    [.query (R i) 1, .branch 1 (6*pc+2) (6*pc+2) (6*pc+4),
      .pop 1, .jump (6*no), .pop 1, .jump (6*yes)]

private theorem chunk_length (pc : Nat) (u : Instr) : (chunk pc u).length = 6 := by
  cases u <;> rfl

private def assemble : Nat → List Instr → List Stack.Instr
  | _, [] => []
  | i, u :: p => chunk i u ++ assemble (i+1) p

/-- A uniform translation independent of the oracle and the input. -/
def toStacks (p : List Instr) := assemble 0 p

private theorem fetch_aux (p : List Instr) (i j l : Nat) (hj : j < p.length) (hl : l < 6) :
    (assemble i p)[6*j+l]? = (chunk (i+j) p[j])[l]? := by
  induction p generalizing i j with
  | nil => simp at hj
  | cons u p ih =>
    cases j with
    | zero =>
      rw [assemble, List.getElem?_append_left (by rw [chunk_length]; omega)]
      simp
    | succ j =>
      rw [assemble, List.getElem?_append_right (by rw [chunk_length]; omega), chunk_length,
        show 6*j.succ+l-6 = 6*j+l by omega, ih (i+1) j (by simpa using hj),
        show i+1+j = i+j.succ by omega]
      rfl

private theorem fetch (p : List Instr) (j l : Nat) (hj : j < p.length) (hl : l < 6) :
    (toStacks p).getD (6*j+l) (.jump (6*j+l)) =
      (chunk j p[j]).getD l (.jump (6*j+l)) := by
  simp only [toStacks, List.getD_eq_getElem?_getD, fetch_aux p 0 j l hj hl, Nat.zero_add]

private theorem branch_address (w : Word) (a b c : Nat) :
    branchTo w (6*a) (6*b) (6*c) = 6 * branchTo w a b c := by
  cases w with
  | nil => rfl
  | cons bit _ => cases bit <;> rfl

private theorem branch_ends (w : Word) (a b : Nat) (h : w ≠ []) :
    branchTo w a b b = b := by
  cases w with
  | nil => contradiction
  | cons bit _ => cases bit <;> rfl

private theorem runAt_mono {p : List Stack.Instr} {D : Lang} {pc : Nat} {m : List Word}
    {t t' : Nat} {b : Bool} (h : t ≤ t') (done : runAt p D pc m t = some b) :
    runAt p D pc m t' = some b :=
  Stack.execute_mono p D ⟨pc,m⟩ t t' b h done

private theorem run_chunk {q : List Stack.Instr} {D : Lang} {s : Config} {m : List Word}
    {t : Nat} {b : Bool} (u : Instr)
    (fits : ∀ l, l < 6 → q.getD (6*s.pc+l) (.jump (6*s.pc+l)) =
      (chunk s.pc u).getD l (.jump (6*s.pc+l)))
    (hm : Stores s m)
    (next : match stepInstr u D s with
      | .stop a => a = b
      | .tick s' => ∀ m', Stores s' m' → runAt q D (6*s'.pc) m' t = some b) :
    runAt q D (6*s.pc) m (t+4) = some b := by
  have f0 := fits 0 (by decide)
  simp only [Nat.add_zero] at f0
  have f1 := fits 1 (by decide)
  have f2 := fits 2 (by decide)
  have f3 := fits 3 (by decide)
  have f4 := fits 4 (by decide)
  have f5 := fits 5 (by decide)
  cases u <;> simp only [stepInstr] at next
  case halt a =>
    subst a
    erw [head f0]
    rfl
  case jump j =>
    erw [head f0]
    exact runAt_mono (Nat.le_add_right _ 3) (next m hm)
  case branch i a c d =>
    erw [head f0]
    change runAt q D (branchTo (m.getD (R i) []) (6*a) (6*c) (6*d)) m (t+3) = _
    rw [(hm i).1, branch_address]
    exact runAt_mono (Nat.le_add_right _ 3) (next m hm)
  case branchLeft i a c d =>
    erw [head f0]
    change runAt q D (branchTo (m.getD (L i) []) (6*a) (6*c) (6*d)) m (t+3) = _
    rw [(hm i).2, branch_address]
    exact runAt_mono (Nat.le_add_right _ 3) (next m hm)
  case left i a =>
    erw [head f0]
    change runAt q D (6*s.pc+1) (Stack.put (L i) (m.getD (L i) []).tail m) (t+3) = _
    erw [(hm i).2, head f1]
    let m' := Stack.put (L i) (s.tapes i).left.tail m
    change runAt q D (6*s.pc+2) (Stack.put (R i) (a :: m'.getD (R i) []) m') (t+2) = _
    have r : m'.getD (R i) [] = (s.tapes i).right :=
      (Stack.get_put_other (L i) (R i) _ _ (by unfold L R; omega)).trans (hm i).1
    erw [r, head f2]
    exact runAt_mono (Nat.le_succ _) (next _ (storeLeft hm i a))
  case right i a =>
    erw [head f0]
    change runAt q D (6*s.pc+1) (Stack.put (R i) (m.getD (R i) []).tail m) (t+3) = _
    erw [(hm i).1, head f1]
    let m' := Stack.put (R i) (s.tapes i).right.tail m
    change runAt q D (6*s.pc+2) (Stack.put (L i) (a :: m'.getD (L i) []) m') (t+2) = _
    have r : m'.getD (L i) [] = (s.tapes i).left :=
      (Stack.get_put_other (R i) (L i) _ _ (by unfold L R; omega)).trans (hm i).2
    erw [r, head f2]
    exact runAt_mono (Nat.le_succ _) (next _ (storeRight hm i a))
  case erase i =>
    erw [head f0]
    change runAt q D (branchTo (m.getD (L i) []) (6*s.pc+1) (6*(s.pc+1)) (6*(s.pc+1))) m (t+3) = _
    rw [(hm i).2]
    by_cases e : (s.tapes i).left = []
    · rw [e]; change runAt q D (6*s.pc+1) m (t+3) = _
      erw [head f1]
      change runAt q D (6*s.pc+2) (Stack.put (R i) (m.getD (R i) []).tail m) (t+2) = _
      erw [(hm i).1, head f2]
      exact runAt_mono (Nat.le_succ _) (next _ (storeErase hm i e))
    · rw [branch_ends _ _ _ e]
      rw [Tape.erase, if_neg e] at next
      exact runAt_mono (Nat.le_add_right _ 3) (next _ (storeSame hm i))
  case eraseLeft i =>
    erw [head f0]
    change runAt q D (branchTo (m.getD (R i) []) (6*s.pc+1) (6*(s.pc+1)) (6*(s.pc+1))) m (t+3) = _
    rw [(hm i).1]
    by_cases e : (s.tapes i).right = []
    · rw [e]; change runAt q D (6*s.pc+1) m (t+3) = _
      erw [head f1]
      change runAt q D (6*s.pc+2) (Stack.put (L i) (m.getD (L i) []).tail m) (t+2) = _
      erw [(hm i).2, head f2]
      exact runAt_mono (Nat.le_succ _) (next _ (storeEraseLeft hm i e))
    · rw [branch_ends _ _ _ e]
      rw [Tape.eraseLeft, if_neg e] at next
      exact runAt_mono (Nat.le_add_right _ 3) (next _ (storeSame hm i))
  case query i no yes =>
    erw [head f0]
    change runAt q D (6*s.pc+1) (Stack.put 1 (D (m.getD (R i) []) :: m.getD 1 []) m) (t+3) = _
    erw [(hm i).1, head f1]
    let m' := Stack.put 1 (D (s.tapes i).right :: m.getD 1 []) m
    change runAt q D (branchTo (m'.getD 1 []) (6*s.pc+2) (6*s.pc+2) (6*s.pc+4)) m' (t+2) = _
    have a : m'.getD 1 [] = D (s.tapes i).right :: m.getD 1 [] := Stack.get_put _ _ _
    rw [a]
    cases res : D (s.tapes i).right with
    | false =>
      rw [res] at next
      change runAt q D (6*s.pc+2) m' (t+2) = _
      erw [head f2]
      change runAt q D (6*s.pc+3) (Stack.put 1 (m'.getD 1 []).tail m') (t+1) = _
      erw [head f3]
      exact next _ (storeTmp (storeTmp hm _) _)
    | true =>
      rw [res] at next
      change runAt q D (6*s.pc+4) m' (t+2) = _
      erw [head f4]
      change runAt q D (6*s.pc+5) (Stack.put 1 (m'.getD 1 []).tail m') (t+1) = _
      erw [head f5]
      exact next _ (storeTmp (storeTmp hm _) _)

private theorem stuck {p : List Instr} {s : Config} (h : p.length ≤ s.pc) (D : Lang) (t : Nat) :
    execute p D s t = none := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [execute, step, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
    exact ih

private theorem simulate {p : List Instr} {D : Lang} {s : Config} {m : List Word}
    {t : Nat} {b : Bool} (hm : Stores s m) (done : execute p D s t = some b) :
    runAt (toStacks p) D (6*s.pc) m (t*4) = some b := by
  induction t generalizing s m with
  | zero => contradiction
  | succ t ih =>
    have live : s.pc < p.length := by
      apply Nat.lt_of_not_ge
      intro halt
      rw [stuck halt D _] at done
      contradiction
    rw [execute, step, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem live, Option.getD_some] at done
    rw [Nat.succ_mul t 4]
    apply run_chunk p[s.pc] (fun l hl => fetch p _ l live hl) hm
    cases ev : stepInstr p[s.pc] D s with
    | stop bit =>
      rw [ev] at done
      exact Option.some.inj done
    | tick s' =>
      rw [ev] at done
      exact fun _ h => ih h done

theorem toStacks_correct (p : List Instr) (D : Lang) (x : Word) (t : Nat) (b : Bool)
    (h : run p D x t = some b) :
    Stack.run (Stack.code (toStacks p)) D x (t*4) = some b := by
  rw [Stack.run_code]
  exact simulate (initStores x) h

theorem poly_to_stacks {X D : Lang} (h : Poly X D) : Stack.HaltsPoly X D := by
  obtain ⟨p,k,h⟩ := h
  refine ⟨Stack.code (toStacks p), k+2, ?_⟩
  intro w
  apply Stack.mono _ D w _ _ _ _ (toStacks_correct p D w _ _ (h w))
  unfold clock
  rw [Nat.pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_left 2 w.length) 2)

theorem turing_to_stacks {X D : Lang} (h : Turing X D) : Stack.Turing X D := by
  obtain ⟨p,h⟩ := h
  refine ⟨Stack.code (toStacks p), ?_⟩
  intro w
  obtain ⟨t,ht⟩ := h w
  exact ⟨t*4,toStacks_correct p D w t _ ht⟩

theorem poly_to_vm {X D : Lang} (h : Poly X D) : VM.Poly X D :=
  VM.raw_poly (poly_to_stacks h).toPoly

theorem turing_to_vm {X D : Lang} (h : Turing X D) : VM.Turing X D :=
  VM.raw_turing (turing_to_stacks h)

end Robust.TM
