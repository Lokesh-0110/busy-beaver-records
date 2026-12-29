import Robust.Realize

/-!
# Compiling bounded iteration and case analysis

A single child allowance pays for any one call made by the instruction.
For loops, the state growth restriction gives a uniform bound on the
width of every argument to the step and exit programs.
-/
namespace Robust.VM

open Data (width)

variable {α σ β : Type} [Data α] [Data σ] [Data β] {D : Lang}

theorem real_loop {step : α × Nat × σ → Bool × β × σ}
    {out : α × σ → β} {start : α → σ} {n : α → Nat}
    (startBound : PolyBound start) (nBound : PolyBound n)
    (hs : Realizes D step) (ho : Realizes D out)
    (hinit : Realizes D start) (hn : Realizes D n)
    (inc : ∀ a i s, (step (a,i,s)).1 = false →
      width (step (a,i,s)).2.2 ≤ width s + i + 4) :
    Realizes D (fun a => loopRun step out a 0 (start a) (n a)) := by
  obtain ⟨u, hu⟩ := startBound
  obtain ⟨t, ht⟩ := nBound
  obtain ⟨es, ps, hs⟩ := hs
  obtain ⟨eo, po, ho⟩ := ho
  obtain ⟨ei, pi, hi⟩ := hinit
  obtain ⟨en, pn, hn⟩ := hn
  let cap := Budget.add (.add .arg u) (.mul t (.add t (.fixed 5)))
  refine real_instr 11 (joinNat es (joinNat eo (joinNat ei en)))
    (.add (.add pi pn) (.add t (.add (ps.comp cap) (po.comp cap)))) ?_
  intro a r h
  simp only [Budget.eval, Budget.eval_comp] at h
  have fuel : n a ≤ t.eval (width a) := ht a
  have enough : n a ≤ r := by omega
  have reserve : width (a,0,start a) + n a * (n a + 5) ≤ cap.eval (width a) := by
    simp only [cap, Budget.eval, Data.width_pair, Data.width_counter, Nat.zero_add]
    exact Nat.add_le_add (Nat.add_le_add_left (hu a) _)
      (Nat.mul_le_mul fuel (Nat.add_le_add_right fuel _))
  simp only [instr, unpair_joinNat, Tree.run_bind, hn a r (by omega),
    val_num, Value.asNum_num, if_pos enough, hi a r (by omega)]
  apply iterate_correct inc a (start a) (n a) reserve
  · exact fun v hv => hs v r (Nat.le_trans (ps.mono hv) (by omega))
  · exact fun v hv => ho v r (Nat.le_trans (po.mono hv) (by omega))

theorem real_wordCase {p : α → Word} {f : α → β} {g : α × Bool × Word → β}
    (bound : PolyBound p) (hp : Realizes D p) (hf : Realizes D f) (hg : Realizes D g) :
    Realizes D (fun x => match p x with | [] => f x | b :: w => g (x,b,w)) := by
  obtain ⟨u, hu⟩ := bound
  obtain ⟨ep, pp, hp⟩ := hp
  obtain ⟨ef, pf, hf⟩ := hf
  obtain ⟨eg, pg, hg⟩ := hg
  refine real_instr 5 (joinNat ep (joinNat ef eg))
    (.add (.add pp pf) (pg.comp (.add .arg u))) ?_
  intro x r h
  simp only [Budget.eval, Budget.eval_comp] at h
  simp only [instr, unpair_joinNat, Tree.run_bind, hp x r (by omega),
    val_word, Value.asWord_word]
  cases e : p x with
  | nil => exact hf x r (by omega)
  | cons b w =>
    have cap : width (x,b,w) ≤ width x + u.eval (width x) := by
      have hlen := hu x
      simp only [e, Data.width_pair, Data.width_bit, Data.width_word, List.length_cons] at hlen ⊢
      omega
    simpa only [val_pair, val_bit, val_word] using
      hg (x,b,w) r (Nat.le_trans (pg.mono cap) (by omega))

theorem real_optCase {p : α → Option Bool} {f : α → β} {g : α × Bool → β}
    (bound : PolyBound p) (hp : Realizes D p) (hf : Realizes D f) (hg : Realizes D g) :
    Realizes D (fun x => match p x with | none => f x | some b => g (x,b)) := by
  obtain ⟨u, hu⟩ := bound
  obtain ⟨ep, pp, hp⟩ := hp
  obtain ⟨ef, pf, hf⟩ := hf
  obtain ⟨eg, pg, hg⟩ := hg
  refine real_instr 6 (joinNat ep (joinNat ef eg))
    (.add (.add pp pf) (pg.comp (.add .arg u))) ?_
  intro x r h
  simp only [Budget.eval, Budget.eval_comp] at h
  simp only [instr, unpair_joinNat, Tree.run_bind, hp x r (by omega),
    val_opt, Value.asOpt_opt]
  cases p x with
  | none => exact hf x r (by omega)
  | some b =>
    have cap : width (x,b) ≤ width x + u.eval (width x) := by
      have hlen := hu x
      simp only [Data.width_pair, Data.width_bit, Data.width_result] at hlen ⊢
      omega
    simpa only [val_pair, val_bit] using
      hg (x,b) r (Nat.le_trans (pg.mono cap) (by omega))

end Robust.VM
