import Robust.Concrete

/-!
# Space and time limits in the universal trial

Addresses in a decoded program are bounded by its unary index. At every
simulation prefix, the program counter and the number of allocated stacks
are bounded independently of the input. A stack grows by at most one bit
per tick. The variable clock exponent in a trial is evaluated with a cap.
-/

namespace Robust.Stack

/-- Largest register number or jump target mentioned by an instruction. -/
def Instr.maxAddr : Instr → Nat
  | .halt _ => 0
  | .jump j | .push j _ | .pop j => j
  | .branch i a b c => max i (max a (max b c))
  | .query i j => max i j

theorem decode_maxAddr (n : Nat) : (decodeInstr n).maxAddr ≤ n := by
  let t := (unpair n).2
  have ha : t ≤ n := (unpair_bounds n).2
  have hb := unpair_bounds t
  have hc := unpair_bounds (unpair t).2
  have hd := unpair_bounds (unpair (unpair t).2).2
  unfold t at *
  simp only [decodeInstr]
  split <;> simp only [Instr.maxAddr] <;> omega

theorem program_maxAddr (e : Nat) (i : Instr) (mem : i ∈ program e) : i.maxAddr ≤ e := by
  have h (k u : Nat) (hi : i ∈ program (joinNat k u)) : i.maxAddr ≤ u := by
    induction k generalizing u with
    | zero =>
      simp only [program, unpair_joinNat] at hi
      contradiction
    | succ k ih =>
      have decomp : program (joinNat (k+1) u) =
          decodeInstr (unpair u).1 :: program (joinNat k (unpair u).2) := by
        simp only [program, unpair_joinNat]
        rfl
      rw [decomp, List.mem_cons] at hi
      rcases hi with rfl | hi
      · exact Nat.le_trans (decode_maxAddr _) (unpair_bounds u).1
      · exact Nat.le_trans (ih _ hi) (unpair_bounds u).2
  apply Nat.le_trans (h (unpair e).1 (unpair e).2 ?_) (unpair_bounds e).2
  simpa only [program, unpair_joinNat] using mem

theorem put_length (i : Nat) (w : Word) (ws : List Word) :
    (put i w ws).length = max (i+1) ws.length := by
  induction i generalizing ws with
  | zero => cases ws <;> simp [put]
  | succ i ih =>
    cases ws <;> simp only [put,List.length_cons,List.length_nil,ih] <;> omega

/-- One tick of simulation, keeping the halted configuration fixed. -/
def advance (p : List Instr) (D : Lang) (s : Config) : Config :=
  match step p s with
  | .stop _ => s
  | .tick s' => s'
  | .request q j => s.push j (D q)

/-- The state after the specified number of ticks, or the halted state
if the program has already stopped. -/
def ticks (p : List Instr) (D : Lang) (s : Config) : Nat → Config
  | 0 => s
  | t+1 => ticks p D (advance p D s) t

/-- An unfinished run continues from the simulated prefix with the rest
of its fuel. -/
theorem execute_prefix (p : List Instr) (D : Lang) (s : Config) (t u : Nat)
    (h : execute p D s t = none) :
    execute p D s (t + u) = execute p D (ticks p D s t) u := by
  induction t generalizing s with
  | zero => rw [Nat.zero_add, ticks]
  | succ t ih =>
    rw [execute] at h
    rw [Nat.succ_add, execute, ticks, advance]
    cases ev : step p s <;> rw [ev] at h
    · contradiction
    · exact ih _ h
    · exact ih _ h

/-- All addresses, including the program counter, are at most e. -/
def Config.bounded (s : Config) (e n : Nat) : Prop :=
  s.pc ≤ e ∧ s.stacks.length ≤ e+1 ∧ s.within n

theorem advance_bounded {e n : Nat} (D : Lang) {s : Config}
    (h : s.bounded e n) : (advance (program e) D s).bounded e (n+1) := by
  obtain ⟨pc,arr,len⟩ := h
  suffices h : (advance (program e) D s).pc ≤ e ∧
      (advance (program e) D s).stacks.length ≤ e+1 from by
    refine ⟨h.1,h.2,?_⟩
    unfold advance
    cases ev : step (program e) s with
    | stop => exact fun j => Nat.le_succ_of_le (len j)
    | tick => exact step_within len ev
    | request => exact Config.within_push len _ _
  by_cases live : s.pc < (program e).length
  · have nxt := Nat.lt_of_lt_of_le live (program_length_le e)
    have addr := program_maxAddr e (program e)[s.pc] (List.mem_of_getElem rfl)
    simp only [advance, step, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem live, Option.getD_some]
    generalize (program e)[s.pc] = i at addr ⊢
    cases i <;> simp only [Instr.maxAddr, Config.push, Config.putNext,
      put_length] at * <;> try omega
    split <;> omega
  · simpa only [advance, step, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (Nat.le_of_not_lt live), Option.getD_none] using And.intro pc arr

theorem ticks_bounded {e n : Nat} (D : Lang) {s : Config} (t : Nat) (h : s.bounded e n) :
    (ticks (program e) D s t).bounded e (n+t) := by
  induction t generalizing s n with
  | zero => exact h
  | succ t ih =>
    rw [ticks, show n+t.succ = n+1+t by omega]
    exact ih (advance_bounded D h)

theorem simulation_bounds (e : Nat) (D : Lang) (x : Word) (t : Nat) :
    (ticks (program e) D (initial x) t).bounded e (x.length+t) :=
  ticks_bounded D t ⟨Nat.zero_le _, Nat.succ_le_succ (Nat.zero_le _), initial_within x⟩

/-- Bounds on the capped counter and on the temporary product *before*
the minimum is taken, at every iteration of exponentiation. -/
theorem capped_product (a k t : Nat) :
    capPow a k t ≤ t ∧ capPow a k t * a ≤ t * a := by
  have le : capPow a k t ≤ t := by rw [capPow_eq]; exact Nat.min_le_left _ _
  exact ⟨le, Nat.mul_le_mul_right a le⟩

/-- The trial either refuses the oversized clock or simulates at most
t ticks. Every prefix uses at most i+1 stacks of length at most |w|+t.
This also bounds the length of any query issued during the trial. -/
theorem attempt_bounds (D : Lang) (i : Nat) (w : Word) (t : Nat) :
    let p := unpair i
    let c := capPow (w.length+2) p.2 (t+1)
    p.1 ≤ i ∧ p.2 ≤ i ∧ c ≤ t+1 ∧
      ((c = t+1 ∧ attempt D i w t = none) ∨
        (c ≤ t ∧ attempt D i w t = some ((run p.1 D w c).getD false) ∧
          ∀ u, u ≤ c → (ticks (program p.1) D (initial w) u).bounded i (w.length+t))) := by
  let p := unpair i
  let c := capPow (w.length+2) p.2 (t+1)
  have le : c ≤ t+1 := (capped_product _ _ _).1
  obtain ⟨he,hk⟩ := unpair_bounds i
  refine ⟨he,hk,le,?_⟩
  by_cases ok : c ≤ t
  · refine .inr ⟨ok, if_pos ok, ?_⟩
    intro u hu
    obtain ⟨pc,arr,len⟩ := simulation_bounds p.1 D w u
    exact ⟨Nat.le_trans pc he, Nat.le_trans arr (Nat.succ_le_succ he),
      fun j => Nat.le_trans (len j) (Nat.add_le_add_left (Nat.le_trans hu ok) _)⟩
  · exact .inl ⟨Nat.le_antisymm le (Nat.lt_of_not_ge ok), if_neg ok⟩

end Robust.Stack
