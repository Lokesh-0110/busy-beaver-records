import Robust.Feasible

/-!
# Unary arithmetic and word operations on the wire

Every iteration gives an explicit bound on the size of its state throughout
the loop. Counters are represented by strings of zeroes.
-/

namespace Robust.Low.FP
variable {D : Lang}

theorem succ : FP D Nat.succ :=
  .recode (fun i : Nat => pack i) (.push false) (fun _ => rfl)
    (by intro i; simp [List.replicate_succ])

theorem pred : FP D Nat.pred :=
  .recode (fun i : Nat => pack i) .tail (fun _ => rfl)
    (by rintro (_|i) <;> simp [List.replicate_succ])

theorem isZero : FP D (fun i : Nat => i == 0) :=
  (FP.empty.comp (FP.wire (α := Nat))).congr (by rintro (_|i) <;> simp [List.replicate_succ])

theorem add : FP D (fun p : Nat × Nat => p.1 + p.2) :=
  .iter (s := fun p i => p.1+i) .snd .fst succ (by intros; rfl)
    ⟨.arg, by rintro ⟨a,b⟩ i hi; simp only [size_pair,size_nat,Budget.eval]; omega⟩

theorem sub : FP D (fun p : Nat × Nat => p.1 - p.2) :=
  .iter (s := fun p i => p.1-i) .snd .fst pred (by intros; dsimp only; rw [Nat.pred_eq_sub_one]; omega)
    ⟨.arg, by rintro ⟨a,b⟩ i hi; simp only [size_pair,size_nat,Budget.eval]; omega⟩

theorem le : FP D (fun p : Nat × Nat => decide (p.1 ≤ p.2)) :=
  (isZero.comp sub).congr (by intro p; apply Bool.eq_iff_iff.mpr; simp [Nat.sub_eq_zero_iff_le])

theorem eqN : FP D (fun p : Nat × Nat => decide (p.1 = p.2)) :=
  (FP.cond le (le.comp (.pair .snd .fst)) (.const false)).congr (by
    rintro ⟨a,b⟩
    simp only
    split <;> simp_all <;> omega)

theorem mul : FP D (fun p : Nat × Nat => p.1 * p.2) := by
  have h : FP D (fun p : Nat × Nat => (p.1, p.1 * p.2)) := by
    refine FP.iter (D := D) (s := fun p i => (p.1, p.1 * i)) .snd
      (by simp only [Nat.mul_zero]; exact .pair .fst (.const 0))
      (FP.pair .fst (add.comp (.pair .snd .fst))) ?_ ?_
    · intros; simp [Nat.mul_succ]
    · refine ⟨.add .arg (.mul .arg .arg), ?_⟩
      rintro ⟨a,b⟩ i hi
      simp only [size_pair,size_nat,Budget.eval]
      exact Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) (by omega))
  exact .comp .snd h

theorem minimum : FP D (fun p : Nat × Nat => min p.1 p.2) :=
  (FP.cond le .fst .snd).congr (by
    intro p
    split
    · exact (Nat.min_eq_left (by simpa using (by assumption : decide (p.1 ≤ p.2) = true))).symm
    · simp_all; omega)

theorem pow (k : Nat) : FP D (clock k) := by
  induction k with
  | zero => simpa [clock] using (FP.const (α := Word) (D := D) (1 : Nat))
  | succ k ih =>
    exact (mul.comp (.pair ih (succ.comp (succ.comp .len)))).congr
      (by intro w; simp [clock,Nat.pow_succ])

theorem unpair : FP D Robust.unpair := by
  let next := fun p : Nat × Nat => if p.1 == 0 then (p.2+1,0) else (p.1.pred,p.2+1)
  have nf : FP D next :=
    .cond (isZero.comp .fst) (.pair (succ.comp .snd) (.const 0))
      (.pair (pred.comp .fst) (succ.comp .snd))
  refine .iter (s := fun _ i => Robust.unpair i) .ident (.const (0,0)) nf ?_ ?_
  · intro x i _
    dsimp only
    rw [Robust.unpair]
    generalize Robust.unpair i = p
    obtain ⟨_|a,b⟩ := p <;> rfl
  · refine ⟨.add (.mul (.fixed 3) .arg) (.fixed 1), ?_⟩
    intro x i hi
    obtain ⟨u,v⟩ := unpair_bounds i
    dsimp only
    generalize Robust.unpair i = p at *
    obtain ⟨a,b⟩ := p
    simp only [size_pair,size_nat,Budget.eval]
    omega

theorem capPow :
    FP D (fun p : Nat × Nat × Nat => Robust.capPow p.1 p.2.1 p.2.2) := by
  let state := fun p : Nat × Nat × Nat => fun i =>
    (p.1, p.2.2, Robust.capPow p.1 i p.2.2)
  have h : FP D (fun p : Nat × Nat × Nat => state p p.2.1) := by
    have target : FP D (fun p : Nat × Nat × Nat => p.2.2) := .comp .snd .snd
    have next : FP D (fun q : Nat × Nat × Nat => (q.1,q.2.1,min q.2.1 (q.2.2*q.1))) :=
      .pair .fst (.pair (.comp .fst .snd) (minimum.comp (.pair (.comp .fst .snd)
        (mul.comp (.pair target .fst)))))
    refine .iter (s := state) (.comp .fst .snd)
      (.pair .fst (.pair target (minimum.comp (.pair target (.const 1))))) next ?_ ?_
    · intros; rfl
    · refine ⟨.mul (.fixed 3) .arg, ?_⟩
      rintro ⟨a,n,t⟩ i hi
      simp only [state,size_pair,size_nat,Budget.eval,capPow_eq]
      omega
  exact .comp .snd (.comp .snd h)


/-- A fixed positive divisor requires only a quotient and a remainder. -/
theorem divMod (k : Nat) (hk : 0 < k) : FP D (fun n : Nat => (n/k, n%k)) := by
  let next := fun p : Nat × Nat =>
    if decide (p.2+1 = k) then (p.1+1, 0) else (p.1,p.2+1)
  have nf : FP D next :=
    .cond (eqN.comp (.pair (succ.comp .snd) (.const k))) (.pair (succ.comp .fst) (.const 0))
      (.pair .fst (succ.comp .snd))
  refine FP.iter (s := fun _ i => (i/k,i%k)) .ident (.const _) nf ?_ ?_
  · intro x i _
    simp only [next, decide_eq_true_eq]
    split
    · rename_i h
      have eq : (i+1)%k = 0 := by rw [← Nat.mod_add_mod, h, Nat.mod_self]
      rw [eq, Nat.succ_div_of_mod_eq_zero eq]
    · rename_i h
      have bound := Nat.mod_lt i hk
      have eq : (i+1)%k = i%k+1 := by
        rw [← Nat.mod_add_mod]
        exact Nat.mod_eq_of_lt (by omega)
      rw [Nat.succ_div_of_mod_ne_zero (by omega), eq]
  · refine ⟨.add (.mul (.fixed 3) .arg) (.fixed 1), ?_⟩
    intro x i hi
    have := Nat.div_le_self i k
    have := Nat.mod_le i k
    simp only [size_pair,size_nat,Budget.eval]
    omega

theorem half : FP D (fun n : Nat => n / 2) := .comp .fst (divMod 2 (by decide))
theorem mod2 : FP D (fun n : Nat => n % 2) := .comp .snd (divMod 2 (by decide))
theorem div4 : FP D (fun n : Nat => n / 4) := .comp .fst (divMod 4 (by decide))
theorem mod4 : FP D (fun n : Nat => n % 4) := .comp .snd (divMod 4 (by decide))

private theorem still_halving (x i : Nat) : 2 ≤ x/2^i ↔ i < x.log2 := by
  rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _), Nat.mul_comm, ← Nat.pow_succ]
  by_cases hx : x = 0
  · subst x
    have := Nat.two_pow_pos (i+1)
    rw [Nat.log2_zero]
    omega
  exact (Nat.le_log2 hx).symm

/-- Count the nontrivial halvings in a loop of length x. The state
contains the residual integer and the number of halvings so far. -/
theorem lg : FP D Nat.log2 := by
  let next := fun p : Nat × Nat =>
    (p.1/2, if decide (2 ≤ p.1) then p.2+1 else p.2)
  have nf : FP D next :=
    .pair (half.comp .fst) (.cond (le.comp (.pair (.const 2) .fst)) (succ.comp .snd) .snd)
  have h : FP D (fun x : Nat => (x/2^x, min x x.log2)) := by
    refine FP.iter (D := D) (s := fun x i => (x/2^i,min i x.log2)) .ident
      (by simpa using (FP.pair (FP.ident (D := D) (α := Nat)) (.const (0 : Nat)))) nf ?_ ?_
    · intro x i _
      simp only [next,Nat.div_div_eq_div_mul,Nat.pow_succ,decide_eq_true_eq,still_halving]
      split <;> simp only [Prod.mk.injEq, true_and] <;> omega
    · refine ⟨.add (.mul (.fixed 3) .arg) (.fixed 1), ?_⟩
      intro x i hi
      have := Nat.div_le_self x (2^i)
      simp only [size_pair,size_nat,Budget.eval]
      omega
  exact (FP.snd.comp h).congr (fun x => Nat.min_eq_right (Nat.log2_le_self x))


theorem drop : FP D (fun p : Nat × Word => p.2.drop p.1) := by
  refine FP.iter (D := D) (s := fun (p : Nat × Word) i => p.2.drop i) .fst .snd .tail ?_ ?_
  · intro p i _; exact List.tail_drop.symm
  · refine ⟨.arg, ?_⟩
    rintro ⟨n,w⟩ i _
    simp only [size_word, size_pair, size_nat, List.length_drop, Budget.eval]
    omega

/-- Reverse the first word onto the second in a single pass. -/
theorem reverseAux : FP D (fun p : Word × Word => p.1.reverse ++ p.2) := by
  let state := fun (p : Word × Word) i => (p.1.drop i, (p.1.take i).reverse ++ p.2)
  let next := fun p : Word × Word => (p.1.tail, p.1.headD false :: p.2)
  have nf : FP D next := .pair (.comp .tail .fst) (cons.comp (.pair (.comp .head .fst) .snd))
  have it : FP D (fun p : Word × Word => state p p.1.length) := by
    refine FP.iter (s := state) (FP.len.comp .fst) .ident nf ?_ ?_
    · rintro ⟨w,v⟩ i hi
      change i < w.length at hi
      simp only [next, state]
      rw [List.tail_drop, List.take_succ_eq_append_getElem hi, List.drop_eq_getElem_cons hi]
      simp only [List.reverse_append,List.append_assoc,List.headD_cons]
      rfl
    · refine ⟨.arg,?_⟩
      rintro ⟨w,v⟩ i hi
      simp only [state,size_word,size_pair,Budget.eval,List.length_drop,List.length_append,
        List.length_reverse,List.length_take]
      omega
  exact (FP.snd.comp it).congr (by intro x; simp [state])

theorem reverse : FP D (@List.reverse Bool) :=
  (reverseAux.comp (.pair .ident (.const []))).congr (fun _ => List.append_nil _)

theorem append : FP D (fun p : Word × Word => p.1 ++ p.2) :=
  (reverseAux.comp (.pair (reverse.comp .fst) .snd)).congr (by simp)

theorem take : FP D (fun p : Nat × Word => p.2.take p.1) := by
  have cut : FP D (fun p : Nat × Word => (p.2.length-p.1, p.2.reverse)) :=
    .pair (sub.comp (.pair (.comp .len .snd) .fst)) (reverse.comp .snd)
  exact (reverse.comp (drop.comp cut)).congr (by
    rintro ⟨n,w⟩; simp only [← List.reverse_take, List.reverse_reverse])

theorem eqB : FP D (fun p : Bool × Bool => decide (p.1 = p.2)) :=
  (FP.cond .fst .snd (bnot.comp .snd)).congr (by rintro ⟨_|_,_|_⟩ <;> rfl)

private theorem eq_prefix (u v : Word) (i : Nat) (hu : i < u.length) (hv : i < v.length) :
    decide (u.take (i+1) = v.take (i+1)) =
      (if decide (u.take i = v.take i) then decide (u[i] = v[i]) else false) := by
  rw [List.take_succ_eq_append_getElem hu, List.take_succ_eq_append_getElem hv]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨a,b⟩ := List.append_inj h (by simp; omega)
    simp [a, List.cons.inj b |>.1]
  · split
    · intro k
      rename_i h
      rw [of_decide_eq_true k,h]
    · simp

theorem eqW : FP D (fun p : Word × Word => decide (p.1 = p.2)) := by
  let state := fun (p : Word × Word) i =>
    (p.1.drop i, p.2.drop i, decide (p.1.take i = p.2.take i))
  let next := fun p : Word × Word × Bool =>
    (p.1.tail, p.2.1.tail, if p.2.2 then decide (p.1.headD false = p.2.1.headD false) else false)
  have nf : FP D next :=
    .pair (FP.tail.comp .fst) (.pair (FP.tail.comp (.comp .fst .snd))
      (.cond (.comp .snd .snd) (eqB.comp (.pair (.comp .head .fst)
        (FP.head.comp (.comp .fst .snd)))) (.const false)))
  have lens : FP D (fun p : Word × Word => (p.1.length,p.2.length)) :=
    .pair (.comp .len .fst) (.comp .len .snd)
  have it : FP D (fun p : Word × Word => state p (min p.1.length p.2.length)) := by
    refine FP.iter (s := state) (minimum.comp lens) ?_ nf ?_ ?_
    · simp only [state,List.drop_zero,List.take_zero,decide_true]
      exact .pair .fst (.pair .snd (.const true))
    · rintro ⟨u,v⟩ i hi
      change i < min u.length v.length at hi
      have hu : i < u.length := by omega
      have hv : i < v.length := by omega
      simp only [state,next,List.tail_drop,eq_prefix u v i hu hv]
      rw [List.drop_eq_getElem_cons hu, List.drop_eq_getElem_cons hv]
      rfl
    · refine ⟨.add (.mul (.fixed 2) .arg) (.fixed 3), ?_⟩
      rintro ⟨u,v⟩ i _
      simp only [state,size_pair,size_bit,size_word,List.length_drop,Budget.eval]
      omega
  exact (FP.cond (eqN.comp lens) (FP.snd.comp (FP.snd.comp it)) (.const false)).congr (by
    rintro ⟨u,v⟩
    simp only [state,decide_eq_true_eq]
    split
    · rename_i h
      rw [Nat.min_eq_left (by omega : u.length ≤ v.length),List.take_length,h,List.take_length]
    · rename_i h
      have ne : u ≠ v := fun e => h (congrArg List.length e)
      simp [ne])

end Robust.Low.FP
