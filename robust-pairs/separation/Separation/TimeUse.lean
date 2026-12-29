import Separation.Enumeration
import Separation.Query

/-! # The buffer grows by at most one bit per instruction -/
namespace Sep.Bin
open Robust Robust.Classic

private theorem buffer_step (s t : Config) (p : List Instr) (D : Lang)
    (h : step p D s = .tick t) : t.buffer.length ≤ s.buffer.length + 1 := by
  unfold step stepInstr at h
  split at h <;> cases h <;> simp [Config.putNext]

private theorem execute_same (p : List Instr) {X Y : Real} (s : Config) (n : Nat)
    (h : ∀ w : Word, w.length < s.buffer.length+n → lang X w = lang Y w) :
    execute p (lang X) s n = execute p (lang Y) s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have read : lang X s.buffer.reverse = lang Y s.buffer.reverse :=
      h _ (by rw [List.length_reverse]; omega)
    have eq : step p (lang X) s = step p (lang Y) s := by
      unfold step stepInstr
      split <;> first | rfl | rw [read]
    rw [execute,execute,eq]
    cases hs : step p (lang Y) s with
    | stop => rfl
    | tick t =>
      have := buffer_step _ _ _ _ hs
      exact ih t fun w hw => h w (by omega)

theorem run_same (p : List Instr) (w : Word) (n : Nat) {X Y : Real}
    (h : ag (2^n) X Y) : run p (lang X) w n = run p (lang Y) w n := by
  apply execute_same
  intro u hu
  simp only [initial,List.length_nil,Nat.zero_add] at hu
  exact h _ (Nat.lt_of_lt_of_le (idx_lt u) (Nat.pow_le_pow_right (by decide) hu))

theorem universal_cont (e : Bool) (i : Nat) : Cont (universal e i) := by
  intro X n
  obtain ⟨k,hk⟩ := finiteBound n (fun t => 2 ^ time e (height i) (word t))
  refine ⟨k,fun Y h t ht => ?_⟩
  change universal e i X t = universal e i Y t
  simp only [universal,real,answer,
    run_same (machine i) (word t) _ (ag_mono (Nat.le_of_lt (hk _ ht)) h)]

open Sep.Word in
private theorem clock_le {t k : Nat} (d : Nat) (h : t < tier k) :
    2 ^ clock d (word t) ≤ tier (k+(1+d)) := by
  have hw := len_le t (width k) h
  have next : width k + 2 ≤ width (k+1) := by
    have h₂ : 2^k + 1 ≤ 2^(k+1) := by
      have : 0 < 2^k := Nat.pow_pos (by decide)
      rw [Nat.pow_succ]
      omega
    have h₃ := Nat.pow_le_pow_right (by decide : 0 < 2) h₂
    have h₄ : 2^1 ≤ 2^(2^k) :=
      Nat.pow_le_pow_right (by decide) (Nat.pow_pos (by decide))
    rw [Nat.pow_succ] at h₃
    unfold width
    omega
  rw [← Nat.add_assoc]
  exact Nat.pow_le_pow_right (by decide) (Nat.le_trans
    (Nat.pow_le_pow_left (show (word t).length+2 ≤ width (k+1) by omega) d)
    (width_pow (k+1) d))

theorem universal_bound (i n : Nat) (X Y : Real)
    (h : ag (tier (n+(1+height i))) X Y) :
    ag (tier n) (universal false i X) (universal false i Y) := by
  intro t ht
  change universal false i X t = universal false i Y t
  exact congrArg (fun a : Option Bool => a.getD false)
    (run_same (machine i) (word t) _ (ag_mono (clock_le (height i) ht) h))
end Sep.Bin
