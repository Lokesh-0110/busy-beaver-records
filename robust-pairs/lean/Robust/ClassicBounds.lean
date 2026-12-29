import Robust.ClassicConfig

/-!
# Growth of a three-symbol machine configuration

An update can add blank tapes up to the address in the instruction,
but that address is a literal. A head move adds at most one cell to
either half of a tape. The largest resulting increase over the finite
instruction table therefore bounds every step, for every oracle.
-/

namespace Robust.Classic
open Low

private theorem put_size (i : Nat) (ts : List Tape) (t : Tape)
    (h : size t ≤ size (ts.getD i default) + 4) :
    size (put i t ts) ≤ size ts + 3*i + 11 := by
  have blank : size (default : Tape) = 1 := rfl
  induction i generalizing ts with
  | zero =>
    cases ts with
    | nil =>
      change size t ≤ size (default : Tape) + 4 at h
      rw [put,tapes_cons_size,tapes_nil_size]
      omega
    | cons u ts =>
      change size t ≤ size u + 4 at h
      rw [put,tapes_cons_size,tapes_cons_size]
      omega
  | succ i ih =>
    cases ts with
    | nil =>
      have bound := ih [] h
      rw [put,tapes_cons_size]
      omega
    | cons u ts =>
      have bound := ih ts h
      rw [put,tapes_cons_size,tapes_cons_size]
      omega

private theorem size_layout (s : Config) :
    size s = 2*s.pc + 1 + (2*size s.tapes + 1 + s.buffer.length) := by
  change size (s.pc,s.tapes,s.buffer) = _
  rw [size_pair,size_pair,size_nat,size_word]

private theorem edit_size (s : Config) (i : Nat) (t : Tape)
    (h : size t ≤ size (s.read i) + 4) :
    size (s.putNext i t) ≤ size s + (6*i+24) := by
  have bound := put_size i s.tapes t h
  simp only [size_layout,Config.putNext]
  omega

private def extra : Instr → Nat
  | .halt _ => 0
  | .jump pc => 2*pc
  | .left i | .right i | .write i _ => 6*i+24
  | .branch _ a b c => 2 * max a (max b c)
  | .emit _ => 3
  | .query no yes => 2 * max no yes

private theorem instr_size (u : Instr) (D : Lang) (s t : Config)
    (h : stepInstr u D s = .tick t) : size t ≤ size s + extra u := by
  cases u with
  | halt b => cases h
  | jump pc => cases h; simp only [size_layout,extra]; omega
  | left i =>
    cases h
    apply edit_size
    simp only [tape_size,Tape.moveL,List.length_tail,List.length_cons]
    omega
  | right i =>
    cases h
    apply edit_size
    simp only [tape_size,Tape.moveR,List.length_tail,List.length_cons]
    omega
  | write i b =>
    cases h
    apply edit_size
    simp only [tape_size,Tape.write,List.length_tail,List.length_cons]
    omega
  | branch i a b c =>
    cases h
    simp only [size_layout,extra,branchTo]
    split <;> omega
  | emit b =>
    cases h
    simp only [size_layout,extra,List.length_cons]
    omega
  | query no yes =>
    cases h
    simp only [size_layout,extra,List.length_nil]
    split <;> omega

private theorem table_size (p : List Instr) :
    ∃ c : Nat, ∀ (i : Nat) (D : Lang) (s t : Config),
      stepInstr (p.getD i (.jump s.pc)) D s = .tick t → size t ≤ size s + c := by
  induction p with
  | nil =>
    refine ⟨0, ?_⟩
    intro i D s t h
    change Event.tick s = .tick t at h
    cases h
    exact Nat.le_refl _
  | cons u p ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨max (extra u) c, ?_⟩
    intro i D s t h
    cases i with
    | zero => exact Nat.le_trans (instr_size u D s t h) (Nat.add_le_add_left (Nat.le_max_left _ _) _)
    | succ i => exact Nat.le_trans (hc i D s t h) (Nat.add_le_add_left (Nat.le_max_right _ _) _)

theorem step_size (p : List Instr) :
    ∃ c : Nat, ∀ (D : Lang) (s t : Config), step p D s = .tick t → size t ≤ size s + c := by
  obtain ⟨c,hc⟩ := table_size p
  exact ⟨c, fun D s t => hc s.pc D s t⟩

end Robust.Classic
