import Robust.Classic

/-!
# From binary stacks to ordinary three-symbol tapes

Each stack occupies one work tape. Its first bit is under the head,
with only blanks to its left. To submit a query, scan the stack to the
right, emitting one bit at a time. Then seek the blank before the stack
and move right once, restoring the original head position. Only then is
the answer pushed, even when source and target are the same tape.

The query block takes six transitions per bit and eight more for the
endpoint tests, the query and the push. This gives a quadratic time
bound for a complete simulation.
-/

namespace Robust.Classic.StackSimulation

def block (pc : Nat) (cmd : Stack.Instr) (off : Nat) : Instr :=
  let base := 17*pc
  let next := 17*(pc+1)
  match cmd, off with
  | .halt b, 0 => .halt b
  | .jump j, 0 => .jump (17*j)
  | .branch i a b c, 0 => .branch i (17*a) (17*b) (17*c)
  | .push i _, 0 => .left i
  | .push i b, 1 => .write i (some b)
  | .pop i, 0 => .write i none
  | .pop i, 1 => .right i
  | .query i _, 0 => .branch i (base+7) (base+1) (base+4)
  | .query _ _, 1 => .emit false
  | .query i _, 2 => .right i
  | .query _ _, 3 => .jump base
  | .query _ _, 4 => .emit true
  | .query i _, 5 => .right i
  | .query _ _, 6 => .jump base
  | .query i _, 7 => .left i
  | .query i _, 8 => .branch i (base+9) (base+7) (base+7)
  | .query i _, 9 => .right i
  | .query _ _, 10 => .query (base+11) (base+14)
  | .query _ j, 11 => .left j
  | .query _ j, 12 => .write j (some false)
  | .query _ j, 14 => .left j
  | .query _ j, 15 => .write j (some true)
  | _, _ => .jump next

def compile (p : List Stack.Instr) : List Instr :=
  List.ofFn fun i : Fin (17*p.length) =>
    let pc := i.val / 17
    block pc (p.getD pc (.jump pc)) (i.val % 17)

private def Fits (p : List Instr) (pc : Nat) (cmd : Stack.Instr) : Prop :=
  ∀ off, off < 17 → p.getD (17*pc+off) (.jump (17*pc+off)) = block pc cmd off

private theorem fetch {p : List Stack.Instr} {pc : Nat} (hp : pc < p.length) :
    Fits (compile p) pc (p.getD pc (.jump pc)) := by
  intro off small
  unfold compile
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega),
      Option.getD_some, List.getElem_ofFn]
  change block ((17*pc+off)/17) (p.getD _ _) ((17*pc+off)%17) = _
  rw [show (17*pc+off)/17 = pc by omega, show (17*pc+off)%17 = off by omega]

/-- Explicit blank padding may remain after a pop or a return scan. -/
private def draw (l : Nat) (u w : Word) (r : Nat) : Tape :=
  ⟨u.map some ++ List.replicate l none, w.map some ++ List.replicate r none⟩

private theorem blanks (n : Nat) :
    (List.replicate n (none : Cell)).headD none = none ∧
    (List.replicate n (none : Cell)).tail = List.replicate (n-1) none := by
  cases n <;> exact ⟨rfl,rfl⟩

private theorem scan_nil (l r : Nat) (u : Word) :
    (draw l u [] r).scan = none := (blanks r).1

private theorem scan_cons (l r : Nat) (u w : Word) (b : Bool) :
    (draw l u (b::w) r).scan = some b := rfl

private theorem cross_right (l r : Nat) (u w : Word) (b : Bool) :
    (draw l u (b::w) r).moveR = draw l (b::u) w r := rfl

private theorem cross_left (l r : Nat) (u w : Word) (b : Bool) :
    (draw l (b::u) w r).moveL = draw l u (b::w) r := rfl

private theorem return_left (l r : Nat) (w : Word) :
    (draw l [] w r).moveL.scan = none ∧
    (draw l [] w r).moveL.moveR = draw (l-1+1) [] w r := by
  simp only [Tape.scan,Tape.moveR,Tape.moveL,draw,List.map_nil,List.nil_append,
    (blanks l).1,(blanks l).2]
  exact ⟨rfl,rfl⟩

private theorem put_bit (l r : Nat) (w : Word) (b : Bool) :
    (draw l [] w r).moveL.write (some b) = draw (l-1) [] (b::w) r := by
  simp only [Tape.write,Tape.moveL,draw,List.map_nil,List.nil_append,(blanks l).2]
  rfl

private theorem erase_bit (l r : Nat) (w : Word) :
    ∃ r', ((draw l [] w r).write none).moveR = draw (l+1) [] w.tail r' := by
  cases w with
  | nil =>
    refine ⟨r-1, ?_⟩
    simp only [Tape.moveR,Tape.write,draw,List.map_nil,List.nil_append,(blanks r).2]
    rfl
  | cons b w => exact ⟨r,rfl⟩

private def Holds (a : List Tape) (s : Stack.Config) (j : Nat) : Prop :=
  ∃ l r, a.getD j default = draw l [] (s.read j) r

private def Stores (a : List Tape) (s : Stack.Config) : Prop :=
  ∀ j, Holds a s j

private def Others (i : Nat) (a : List Tape) (s : Stack.Config) : Prop :=
  ∀ j, j ≠ i → Holds a s j

private theorem Stores.others {a : List Tape} {s : Stack.Config} (h : Stores a s)
    (i : Nat) : Others i a s := fun j _ => h j

private theorem Others.put_tape {a : List Tape} {s : Stack.Config} {i : Nat}
    (h : Others i a s) (v : Tape) : Others i (put i v a) s := by
  intro j hj
  unfold Holds
  rw [get_put_other _ _ _ _ hj]
  exact h j hj

private theorem Others.restore {i : Nat} {a : List Tape} {s : Stack.Config}
    (h : Others i a s) (h' : Holds a s i) : Stores a s := by
  intro j
  by_cases eq : j = i
  · exact eq ▸ h'
  · exact h j eq

private theorem Others.update {i l r : Nat} {a : List Tape} {s : Stack.Config} {w : Word}
    (h : Others i a s) (eq : a.getD i default = draw l [] w r) :
    Stores a (s.putNext i w) := by
  intro j
  by_cases he : j = i
  · subst j
    refine ⟨l,r,?_⟩
    rwa [Stack.Config.read, Stack.Config.putNext, Stack.get_put]
  · simpa only [Holds, Stack.Config.read, Stack.Config.putNext, Stack.get_put_other _ _ _ _ he]
      using h j he

private theorem init (x : Word) : Stores (initial x).tapes (Stack.initial x) := by
  intro i
  refine ⟨0,0,?_⟩
  cases i with
  | zero => simp [initial, Stack.initial, Stack.Config.read, draw, List.getD_eq_getElem?_getD]
  | succ i =>
    simp [initial, Stack.initial, Stack.Config.read, draw, List.getD_eq_getElem?_getD]
    rfl

private def runAt (p : List Instr) (D : Lang) (pc : Nat) (a : List Tape) (h : Word) (t : Nat) :=
  execute p D ⟨pc,a,h⟩ t

private theorem head {p : List Instr} {pc : Nat} {u : Instr}
    (fetch : p.getD pc (.jump pc) = u) (a : List Tape) (h : Word) (D : Lang) (t : Nat) :
    runAt p D pc a h (t+1) = match u with
      | .halt b => some b
      | .jump j => runAt p D j a h t
      | .branch i x y z => runAt p D (branchTo (a.getD i default).scan x y z) a h t
      | .left i => runAt p D (pc+1) (put i (a.getD i default).moveL a) h t
      | .right i => runAt p D (pc+1) (put i (a.getD i default).moveR a) h t
      | .write i b => runAt p D (pc+1) (put i ((a.getD i default).write b) a) h t
      | .emit b => runAt p D (pc+1) a (b::h) t
      | .query x y => runAt p D (if D h.reverse then y else x) a [] t := by
  rw [runAt, execute, step]
  simp only [fetch]
  cases u <;> rfl

variable {p : List Instr} {D : Lang} {s : Stack.Config}
    {t i j l r : Nat} {a : List Tape} {b : Bool}

/-- The outward pass ends at the blank after the stack. The left list
of the tape and the query buffer then contain the same reversed word. -/
private theorem emit_run (fit : Fits p s.pc (.query i j)) (u w : Word)
    (mem : Others i a s) (eq : a.getD i default = draw l u w r)
    (next : ∀ a', Others i a' s → a'.getD i default = draw l (w.reverse ++ u) [] r →
      runAt p D (17*s.pc+7) a' (w.reverse ++ u) t = some b) :
    runAt p D (17*s.pc) a u (t+4*w.length+1) = some b := by
  induction w generalizing a u with
  | nil =>
    erw [head (fit 0 (by decide))]
    simp only [block.eq_def,eq,scan_nil,branchTo,List.length_nil,Nat.mul_zero,Nat.add_zero]
    exact next a mem eq
  | cons c w ih =>
    rw [List.length_cons, Nat.mul_succ]
    erw [head (fit 0 (by decide))]
    simp only [block.eq_def,eq,scan_cons]
    have rec : runAt p D (17*s.pc) (put i (draw l (c::u) w r) a) (c::u)
        (t+4*w.length+1) = some b := by
      apply ih (c::u) (mem.put_tape _) (get_put _ _ _)
      simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append] at next
      exact next
    cases c with
    | false =>
      simp only [branchTo]
      rw [show t+(4*w.length+4) = (t+4*w.length+1)+3 by omega]
      erw [head (fit 1 (by decide))]
      simp only [block.eq_def]
      erw [head (fit 2 (by decide))]
      simp only [block.eq_def,eq,cross_right]
      erw [head (fit 3 (by decide))]
      exact rec
    | true =>
      simp only [branchTo]
      rw [show t+(4*w.length+4) = (t+4*w.length+1)+3 by omega]
      erw [head (fit 4 (by decide))]
      simp only [block.eq_def]
      erw [head (fit 5 (by decide))]
      simp only [block.eq_def,eq,cross_right]
      erw [head (fit 6 (by decide))]
      exact rec

/-- The inward pass seeks the blank preceding the stack and steps right. -/
private theorem restore_run (fit : Fits p s.pc (.query i j)) (u w buf : Word)
    (mem : Others i a s) (eq : a.getD i default = draw l u w r)
    (next : ∀ a', Others i a' s → a'.getD i default = draw (l-1+1) [] (u.reverse ++ w) r →
      runAt p D (17*s.pc+10) a' buf t = some b) :
    runAt p D (17*s.pc+7) a buf (t+2*u.length+3) = some b := by
  induction u generalizing a w with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero,List.reverse_nil,List.nil_append] at next ⊢
    erw [head (fit 7 (by decide))]
    simp only [block.eq_def,eq]
    erw [head (fit 8 (by decide))]
    simp only [block.eq_def,get_put,(return_left l r w).1,branchTo]
    erw [head (fit 9 (by decide))]
    simp only [block.eq_def,get_put,(return_left l r w).2]
    exact next _ ((mem.put_tape _).put_tape _) (get_put _ _ _)
  | cons c u ih =>
    rw [List.length_cons, Nat.mul_succ, show t+(2*u.length+2)+3 = (t+2*u.length+3)+2 by omega]
    erw [head (fit 7 (by decide))]
    simp only [block.eq_def,eq,cross_left]
    erw [head (fit 8 (by decide))]
    simp only [block.eq_def,get_put,scan_cons]
    rw [show branchTo (some c) (17*s.pc+9) (17*s.pc+7) (17*s.pc+7) = 17*s.pc+7 by
      cases c <;> rfl]
    apply ih (c::w) (mem.put_tape _) (get_put _ _ _)
    simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append] at next
    exact next

private theorem push_run {pc : Nat} {c : Bool}
    (f₀ : p.getD pc (.jump pc) = .left i)
    (f₁ : p.getD (pc+1) (.jump (pc+1)) = .write i (some c))
    (f₂ : p.getD (pc+2) (.jump (pc+2)) = .jump (17*(s.pc+1)))
    (mem : Stores a s)
    (next : ∀ a', Stores a' (s.push i c) → runAt p D (17*(s.pc+1)) a' [] t = some b) :
    runAt p D pc a [] (t+3) = some b := by
  obtain ⟨l,r,h⟩ := mem i
  erw [head f₀]
  simp only [h]
  erw [head f₁]
  simp only [get_put,put_bit]
  erw [head f₂]
  apply next
  exact (((mem.others i).put_tape _).put_tape _).update (get_put _ _ _)

private theorem pop_run (fit : Fits p s.pc (.pop i)) (mem : Stores a s)
    (next : ∀ a', Stores a' (s.putNext i (s.read i).tail) →
      runAt p D (17*(s.pc+1)) a' [] t = some b) :
    runAt p D (17*s.pc) a [] (t+3) = some b := by
  obtain ⟨l,r,h⟩ := mem i
  obtain ⟨r',h'⟩ := erase_bit l r (s.read i)
  erw [head (fit 0 (by decide))]
  simp only [block.eq_def,h]
  erw [head (fit 1 (by decide))]
  simp only [block.eq_def,get_put,h']
  erw [head (fit 2 (by decide))]
  apply next
  exact (((mem.others i).put_tape _).put_tape _).update (get_put _ _ _)

private theorem query_run (fit : Fits p s.pc (.query i j)) (mem : Stores a s)
    (next : ∀ a', Stores a' (s.push j (D (s.read i))) →
      runAt p D (17*(s.pc+1)) a' [] t = some b) :
    runAt p D (17*s.pc) a [] (t+6*(s.read i).length+8) = some b := by
  obtain ⟨l,r,h⟩ := mem i
  rw [show t+6*(s.read i).length+8 =
      ((t+4)+2*(s.read i).reverse.length+3)+4*(s.read i).length+1 by
    rw [List.length_reverse]; omega]
  apply emit_run fit [] _ (mem.others i) h
  intro a' ok ha
  simp only [List.append_nil] at ha ⊢
  apply restore_run fit _ _ _ ok ha
  intro a'' ok' ha'
  rw [List.reverse_reverse,List.append_nil] at ha'
  have restored := ok'.restore ⟨_,_,ha'⟩
  erw [head (fit 10 (by decide))]
  simp only [block.eq_def, List.reverse_reverse]
  cases answer : D (s.read i) with
  | false =>
    rw [answer] at next
    exact push_run (pc := 17*s.pc+11) (c := false)
      (fit 11 (by decide)) (fit 12 (by decide)) (fit 13 (by decide)) restored next
  | true =>
    rw [answer] at next
    exact push_run (pc := 17*s.pc+14) (c := true)
      (fit 14 (by decide)) (fit 15 (by decide)) (fit 16 (by decide)) restored next

private theorem outside (q : List Stack.Instr) (D : Lang) (s : Stack.Config)
    (bad : q.length ≤ s.pc) (t : Nat) : Stack.execute q D s t = none := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Stack.execute, Stack.step, List.getD_eq_getElem?_getD, List.getElem?_eq_none bad]
    exact ih

private theorem more {pc u : Nat} {h : Word} (le : t ≤ u)
    (done : runAt p D pc a h t = some b) : runAt p D pc a h u = some b :=
  execute_mono _ _ _ t u _ le done

private theorem simulate {q : List Stack.Instr} {cap n : Nat}
    (mem : Stores a s) (len : s.within n) (space : n+t ≤ cap)
    (hs : Stack.execute q D s t = some b) :
    runAt (compile q) D (17*s.pc) a [] (t*(6*cap+8)) = some b := by
  induction t generalizing n s a with
  | zero => contradiction
  | succ t ih =>
    have live : s.pc < q.length := by
      apply Nat.lt_of_not_ge
      intro h
      rw [outside q D s h] at hs
      contradiction
    have fit := fetch live
    have room : n+1+t ≤ cap := by omega
    have len' : ∀ j, (s.read j).length ≤ n+1 := fun j => Nat.le_succ_of_le (len j)
    rw [Nat.succ_mul t]
    rw [Stack.execute, Stack.step] at hs
    generalize q.getD s.pc (.jump s.pc) = cmd at hs fit
    cases cmd with
    | halt c =>
      apply more (show 1 ≤ t*(6*cap+8)+(6*cap+8) by omega)
      erw [head (fit 0 (by decide))]
      exact hs
    | jump j =>
      apply more (show t*(6*cap+8)+1 ≤ t*(6*cap+8)+(6*cap+8) by omega)
      erw [head (fit 0 (by decide))]
      exact ih (s := {s with pc := j}) mem len' room hs
    | branch i x y z =>
      apply more (show t*(6*cap+8)+1 ≤ t*(6*cap+8)+(6*cap+8) by omega)
      erw [head (fit 0 (by decide))]
      obtain ⟨l,r,eq⟩ := mem i
      simp only [block.eq_def,eq]
      cases w : s.read i with
      | nil =>
        rw [scan_nil]
        simp only [w] at hs
        exact ih (s := {s with pc := x}) mem len' room hs
      | cons c w' =>
        rw [scan_cons]
        cases c
        · simp only [w] at hs
          exact ih (s := {s with pc := y}) mem len' room hs
        · simp only [w] at hs
          exact ih (s := {s with pc := z}) mem len' room hs
    | push i c =>
      apply more (show t*(6*cap+8)+3 ≤ t*(6*cap+8)+(6*cap+8) by omega)
      apply push_run (i := i) (c := c) (fit 0 (by decide)) (fit 1 (by decide))
        (fit 2 (by decide)) mem
      exact fun _ mem' => ih mem' (Stack.Config.within_push len i c) room hs
    | pop i =>
      apply more (show t*(6*cap+8)+3 ≤ t*(6*cap+8)+(6*cap+8) by omega)
      apply pop_run fit mem
      intro a' mem'
      exact ih mem' (Stack.Config.within_put len i _ (by
        rw [List.length_tail]; have := len i; omega)) room hs
    | query i j =>
      apply more (show t*(6*cap+8)+6*(s.read i).length+8 ≤
        t*(6*cap+8)+(6*cap+8) by have := len i; omega)
      apply query_run fit mem
      exact fun _ mem' => ih mem' (Stack.Config.within_push len j _) room hs

/-- One fixed tape program simulates the stack program for all possible oracles. -/
theorem run_compile (e : Nat) (D : Lang) (x : Word) (t : Nat) (b : Bool)
    (done : Stack.run e D x t = some b) :
    run (compile (Stack.program e)) D x (t*(6*(x.length+t)+8)) = some b :=
  simulate (init x) (Stack.initial_within x) (Nat.le_refl _) done

private theorem room (k : Nat) (x : Word) :
    clock k x * (6*(x.length+clock k x)+8) ≤ clock (k+(k+1+4)) x := by
  unfold clock
  rw [Nat.pow_add, Nat.pow_add (x.length+2) (k+1) 4, Nat.pow_succ]
  apply Nat.mul_le_mul_left
  have hx : x.length+2 ≤ (x.length+2)^k * (x.length+2) :=
    Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have hk : (x.length+2)^k ≤ (x.length+2)^k * (x.length+2) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have scale := Nat.pow_le_pow_left (show 2 ≤ x.length+2 by omega) 4
  exact Nat.le_trans (by omega) (Nat.mul_le_mul_left _ scale)

end Robust.Classic.StackSimulation

namespace Robust.Classic
open StackSimulation

theorem of_stack_poly {X D : Lang} (h : Stack.HaltsPoly X D) : Poly X D := by
  obtain ⟨e,k,h⟩ := h
  refine ⟨compile (Stack.program e), k+(k+1+4), fun x => ?_⟩
  exact mono _ _ _ _ _ _ (room k x) (run_compile e D x _ _ (h x))

theorem of_stack_turing {X D : Lang} (h : Stack.Turing X D) : Turing X D := by
  obtain ⟨e,h⟩ := h
  refine ⟨compile (Stack.program e), fun x => ?_⟩
  obtain ⟨t,ht⟩ := h x
  exact ⟨_,run_compile e D x t _ ht⟩

end Robust.Classic
