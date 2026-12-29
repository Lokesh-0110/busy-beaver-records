import Robust.BlockCode

/-!
# Linking and timing the stack blocks

The same compiled block works at any program address and with arbitrary
instructions before and after it. Its entry invariant relates the
functional store to a physical stack array, with empty unallocated stacks.
-/

namespace Robust.Low

open Stack (Instr execute Config)

def Cmd.size : Cmd → Nat
  | .skip => 0
  | .push .. | .pop .. | .query .. => 1
  | .seq a b => a.size + b.size
  | .ifEmpty _ a b | .ifOne _ a b => a.size + b.size + 2
  | .whileNonempty _ a => a.size + 2

def Cmd.gen (k : Nat) : Cmd → List Instr
  | .skip => []
  | .push i b => [.push i b]
  | .pop i => [.pop i]
  | .query i j => [.query i j]
  | .seq a b => a.gen k ++ b.gen (k+a.size)
  | .ifEmpty i a b =>
    .branch i (k+1) (k+1+a.size+1) (k+1+a.size+1) ::
      (a.gen (k+1) ++ .jump (k+(a.size+b.size+2)) :: b.gen (k+1+a.size+1))
  | .ifOne i a b =>
    .branch i (k+1+a.size+1) (k+1+a.size+1) (k+1) ::
      (a.gen (k+1) ++ .jump (k+(a.size+b.size+2)) :: b.gen (k+1+a.size+1))
  | .whileNonempty i a =>
    .branch i (k+(a.size+2)) (k+1) (k+1) :: (a.gen (k+1) ++ [.jump k])

@[simp] theorem Cmd.gen_length (c : Cmd) (k : Nat) : (c.gen k).length = c.size := by
  induction c generalizing k <;> simp [gen, size, *] <;> omega

private def Chunk (p : List Instr) (k : Nat) (a : List Instr) : Prop :=
  ∃ u v, u.length = k ∧ p = u ++ (a ++ v)

private def Cont (D : Lang) (p : List Instr) (k : Nat) (s : Store) (n : Nat) (b : Bool) : Prop :=
  ∀ l : List Word, (∀ i, l.getD i [] = s i) → execute p D ⟨k,l⟩ n = some b

private def At (p : List Instr) (k : Nat) (i : Instr) := p.getD k (.jump k) = i

variable {D : Lang} {p : List Instr} {k n m i j : Nat} {s t : Store} {b : Bool}
  {a a' : List Instr} {r : Instr}

private theorem Chunk.split (h : Chunk p k (a ++ a')) :
    Chunk p k a ∧ Chunk p (k+a.length) a' := by
  obtain ⟨u,v,rfl,rfl⟩ := h
  exact ⟨⟨u,a'++v,rfl,by simp⟩,⟨u++a,v,by simp,by simp⟩⟩

private theorem Chunk.head (h : Chunk p k (r :: a)) : At p k r := by
  obtain ⟨u,v,rfl,rfl⟩ := h
  simp [At, List.getD_eq_getElem?_getD, List.getElem?_append_right]

private theorem Chunk.tail (h : Chunk p k (r :: a)) : Chunk p (k+1) a :=
  (Chunk.split (a := [r]) h).2

private theorem Cont.mono (hc : Cont D p k s n b) (le : n ≤ m) : Cont D p k s m b :=
  fun l hl => Stack.execute_mono _ _ _ n m b le (hc l hl)

private theorem updated {l : List Word} (hl : ∀ i, l.getD i [] = s i) (i : Nat) (w : Word) :
    ∀ j, (Stack.put i w l).getD j [] = put s i w j := by
  intro j
  by_cases q : j = i
  · subst j; rw [Stack.get_put, put_same]
  · rw [Stack.get_put_other _ _ _ _ q, hl, put_other q]

private theorem goJump (h : At p k (.jump i)) (hc : Cont D p i s n b) :
    Cont D p k s (n+1) b := by
  intro l hl
  unfold At at h
  simp only [execute, Stack.step, h]
  exact hc l hl

private theorem goPush {v : Bool} (h : At p k (.push i v))
    (hc : Cont D p (k+1) (put s i (v :: s i)) n b) :
    Cont D p k s (n+1) b := by
  intro l hl
  unfold At at h
  simp only [execute, Stack.step, h, Config.push, Config.putNext, Config.read, hl]
  exact hc _ (updated hl _ _)

private theorem goPop (h : At p k (.pop i)) (hc : Cont D p (k+1) (put s i (s i).tail) n b) :
    Cont D p k s (n+1) b := by
  intro l hl
  unfold At at h
  simp only [execute, Stack.step, h, Config.putNext, Config.read, hl]
  exact hc _ (updated hl _ _)

private theorem goQuery (h : At p k (.query i j))
    (hc : Cont D p (k+1) (put s j (D (s i) :: s j)) n b) :
    Cont D p k s (n+1) b := by
  intro l hl
  unfold At at h
  simp only [execute, Stack.step, h, Config.push, Config.putNext, Config.read, hl]
  exact hc _ (updated hl _ _)

private def dest (w : Word) (e z o : Nat) : Nat :=
  match w with
  | [] => e
  | false::_ => z
  | true::_ => o

private theorem goBranch {e z o : Nat} (h : At p k (.branch i e z o))
    (hc : Cont D p (dest (s i) e z o) s n b) : Cont D p k s (n+1) b := by
  intro l hl
  unfold At at h
  simp only [execute, Stack.step, h, Config.read, hl]
  exact hc l hl

private theorem goHalt (h : At p k (.halt b)) : Cont D p k s 1 b := by
  intro l _
  unfold At at h
  simp only [execute, Stack.step, h]

private theorem dest_empty {e z : Nat} (h : s i = []) : dest (s i) e z z = e := by
  rw [h, dest]

private theorem dest_nonempty {e z : Nat} (h : s i ≠ []) : dest (s i) e z z = z := by
  match he : s i with
  | [] => exact False.elim (h he)
  | false::_ | true::_ => rfl

private theorem dest_zero {e o : Nat} (h : (s i).headD false = false) :
    dest (s i) e e o = e := by
  match he : s i with
  | [] | false::_ => rfl
  | true::_ => rw [he] at h; contradiction

private theorem dest_one {e o : Nat} (h : (s i).headD false = true) :
    dest (s i) e e o = o := by
  match he : s i with
  | [] | false::_ => rw [he] at h; contradiction
  | true::_ => rfl

private theorem simulation {c : Cmd} (h : Runs D c s t n)
    (pos : Chunk p k (c.gen k)) (hc : Cont D p (k+c.size) t m b) :
    Cont D p k s (n+m) b := by
  induction h generalizing k m with
  | skip => simpa only [Nat.zero_add] using hc
  | push => rw [Nat.add_comm]; exact goPush (Chunk.head pos) hc
  | pop => rw [Nat.add_comm]; exact goPop (Chunk.head pos) hc
  | query => rw [Nat.add_comm]; exact goQuery (Chunk.head pos) hc
  | @seq a d s u t n l _ _ ha hd =>
    rw [Cmd.gen] at pos
    obtain ⟨pa,pd⟩ := pos.split
    rw [Cmd.gen_length] at pd
    rw [Cmd.size, ← Nat.add_assoc] at hc
    rw [Nat.add_assoc]
    exact ha pa (hd pd hc)
  | @empty i a d s t n e _ ih =>
    rw [Cmd.gen] at pos
    rw [Cmd.size] at hc
    obtain ⟨pa,pr⟩ := pos.tail.split
    rw [Cmd.gen_length] at pr
    rw [show n+2+m=n+(m+1)+1 by omega]
    apply goBranch pos.head
    rw [dest_empty e]
    exact ih pa (goJump pr.head hc)
  | @nonempty i a d s t n e _ ih =>
    rw [Cmd.gen] at pos
    rw [Cmd.size, show k+(a.size+d.size+2)=k+1+a.size+1+d.size by omega] at hc
    have pr := pos.tail.split.2
    rw [Cmd.gen_length] at pr
    rw [show n+2+m=n+m+1+1 by omega]
    apply goBranch pos.head
    rw [dest_nonempty e]
    exact (ih pr.tail hc).mono (Nat.le_succ _)
  | @one i a d s t n e _ ih =>
    rw [Cmd.gen] at pos
    rw [Cmd.size] at hc
    obtain ⟨pa,pr⟩ := pos.tail.split
    rw [Cmd.gen_length] at pr
    rw [show n+2+m=n+(m+1)+1 by omega]
    apply goBranch pos.head
    rw [dest_one e]
    exact ih pa (goJump pr.head hc)
  | @zero i a d s t n e _ ih =>
    rw [Cmd.gen] at pos
    rw [Cmd.size, show k+(a.size+d.size+2)=k+1+a.size+1+d.size by omega] at hc
    have pr := pos.tail.split.2
    rw [Cmd.gen_length] at pr
    rw [show n+2+m=n+m+1+1 by omega]
    apply goBranch pos.head
    rw [dest_zero e]
    exact (ih pr.tail hc).mono (Nat.le_succ _)
  | done e =>
    rw [Cmd.gen] at pos
    rw [Nat.add_comm]
    apply goBranch pos.head
    rw [dest_empty e]
    exact hc
  | @more i c s u t n l e _ _ ihb iht =>
    have tail := iht pos hc
    rw [Cmd.gen] at pos
    obtain ⟨body,j⟩ := pos.tail.split
    rw [Cmd.gen_length] at j
    rw [show n+l+2+m=n+(l+m+1)+1 by omega]
    apply goBranch pos.head
    rw [dest_nonempty e]
    exact ihb body (goJump j.head tail)
  | weaken _ le ih => exact (ih pos hc).mono (Nat.add_le_add_right le _)

/-- End the program by testing the top bit of stack i. Empty means false. -/
def haltSuffix (k i : Nat) : List Instr :=
  [.branch i (k+1) (k+1) (k+2), .halt false, .halt true]

private theorem epilogue (h : Chunk p k (haltSuffix k i)) :
    Cont D p k s 2 ((s i).headD false) := by
  unfold haltSuffix at h
  apply goBranch h.head
  cases test : (s i).headD false with
  | false =>
    rw [dest_zero test]
    exact goHalt h.tail.head
  | true =>
    rw [dest_one test]
    exact goHalt h.tail.tail.head

def compile (c : Cmd) (i : Nat) : Nat := Stack.code (c.gen 0 ++ haltSuffix c.size i)

theorem sound {c : Cmd} (i : Nat) {x : Word} (h : Runs D c (input x) s n) :
    Stack.run (compile c i) D x (n+2) = some ((s i).headD false) := by
  unfold compile
  rw [Stack.run_code]
  let p := c.gen 0 ++ haltSuffix c.size i
  have all : Chunk p 0 (c.gen 0 ++ haltSuffix c.size i) := ⟨[],[],rfl, by simp [p]⟩
  have post := all.split.2
  rw [Cmd.gen_length, Nat.zero_add] at post
  have k := epilogue (D := D) (s := s) post
  have total := simulation h all.split.1 (by rw [Nat.zero_add]; exact k : Cont D p (0+c.size) s 2 _)
  apply total [x]
  rintro (_ | j)
  · rfl
  · rfl

theorem halts (c : Cmd) (i : Nat) :
    ∃ e : Nat, ∀ {D : Lang} {x : Word} {s : Store} {n : Nat},
      Runs D c (input x) s n → Stack.run e D x (n+2) = some ((s i).headD false) :=
  ⟨compile c i, fun h => sound i h⟩

end Robust.Low
