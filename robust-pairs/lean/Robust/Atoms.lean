import Robust.Realize

/-!
# Programs for literals and elementary operations

The interpreter needs only one instruction class for the atomic operations.
A product literal is assembled recursively from programs for its components.
-/
namespace Robust.VM

variable {α β : Type} [Data α] [Data β] {D : Lang}

private theorem realizeAtom {f : α → β} (tag arg : Nat)
    (ok : ∀ x r, atom tag arg r (val x) = val (f x)) : Realizes D f := by
  refine real_instr 0 (joinNat tag arg) (.fixed 0) ?_
  intro x r _
  simp only [instr, unpair_joinNat, Tree.run_ret, ok]

/-- An arbitrary value can be obtained as a typed constant. The type used
to construct it may differ from the original type that supplied the value. -/
private theorem literal (α : Type) [Data α] (D : Lang) (v : Value) :
    ∃ β : Type, ∃ _d : Data β, ∃ y : β, val y = v ∧ Realizes D (fun _ : α => y) := by
  induction v with
  | bit b =>
    refine ⟨Bool, inferInstance, b, rfl, ?_⟩
    exact realizeAtom 0 (bitCode b) (fun x r => atom_bit b r (val x))
  | word w =>
    refine ⟨Word, inferInstance, w, rfl, ?_⟩
    exact realizeAtom 1 (wordCode w) (fun x r => atom_word w r (val x))
  | num n =>
    refine ⟨Nat, inferInstance, n, rfl, ?_⟩
    exact realizeAtom 2 n (fun x r => atom_num n r (val x))
  | opt b =>
    refine ⟨Option Bool, inferInstance, b, rfl, ?_⟩
    exact realizeAtom 3 (optCode b) (fun x r => atom_opt b r (val x))
  | pair v w iv iw =>
    obtain ⟨β, db, b, hb, i, p, hi⟩ := iv
    obtain ⟨γ, dc, c, hc, j, q, hj⟩ := iw
    refine ⟨β × γ, inferInstance, (b,c), by rw [val_pair, hb, hc], ?_⟩
    refine real_instr 2 (joinNat i j) (.add p q) ?_
    intro x r h
    rw [Budget.eval] at h
    simp only [instr, unpair_joinNat, Tree.run_bind, Tree.run_convert,
      hi x r (by omega), hj x r (by omega), val_pair]

theorem real_const (b : β) : Realizes D (fun _ : α => b) := by
  obtain ⟨γ, dc, c, hc, i, p, hi⟩ := literal α D (val b)
  exact ⟨i, p, fun x r h => (hi x r h).trans hc⟩

theorem real_fst : Realizes D (@Prod.fst α β) := by
  refine realizeAtom 4 0 ?_
  rintro ⟨x,y⟩ r
  rw [val_pair]
  rfl

theorem real_snd : Realizes D (@Prod.snd α β) := by
  refine realizeAtom 5 0 ?_
  rintro ⟨x,y⟩ r
  rw [val_pair]
  rfl

theorem real_someB : Realizes D (@some Bool) :=
  realizeAtom 6 0 (fun _ _ => rfl)

theorem real_add : Realizes D (fun p : Nat × Nat => p.1 + p.2) :=
  realizeAtom 7 0 (fun _ _ => rfl)

theorem real_pad : Realizes D (fun n : Nat => List.replicate n false) :=
  realizeAtom 8 0 (fun _ _ => rfl)

theorem real_le : Realizes D (fun p : Nat × Nat => decide (p.1 ≤ p.2)) :=
  realizeAtom 9 0 (fun _ _ => rfl)

theorem real_eqN : Realizes D (fun p : Nat × Nat => decide (p.1 = p.2)) :=
  realizeAtom 10 0 (fun _ _ => rfl)

theorem real_div4 : Realizes D (fun n : Nat => n / 4) :=
  realizeAtom 11 0 (fun _ _ => rfl)

theorem real_mod4 : Realizes D (fun n : Nat => n % 4) :=
  realizeAtom 12 0 (fun _ _ => rfl)

theorem real_lg : Realizes D Nat.log2 :=
  realizeAtom 13 0 (fun _ _ => rfl)

/-- With the fixed source exponent, a polynomial allowance avoids saturation. -/
theorem real_pow (k : Nat) : Realizes D (clock k) := by
  refine real_instr 0 (joinNat 14 k) (.pow (.add .arg (.fixed 2)) k) ?_
  intro w r h
  simp only [instr, unpair_joinNat, Tree.run_ret]
  exact atom_pow k r w h

theorem real_len : Realizes D (@List.length Bool) :=
  realizeAtom 15 0 (fun _ _ => rfl)

theorem real_cons : Realizes D (fun p : Bool × Word => p.1 :: p.2) :=
  realizeAtom 16 0 (fun _ _ => rfl)

theorem real_eqW : Realizes D (fun p : Word × Word => decide (p.1 = p.2)) :=
  realizeAtom 17 0 (fun _ _ => rfl)

theorem real_enc (n : Nat) : Realizes D (fun p : Word × Word => encode p.1 p.2 n) :=
  realizeAtom 18 n (fun _ _ => rfl)

theorem real_leftW : Realizes D left :=
  realizeAtom 19 0 (fun _ _ => rfl)

theorem real_rightW : Realizes D right :=
  realizeAtom 20 0 (fun _ _ => rfl)

theorem real_wordAt : Realizes D (fun p : Nat × Nat => (words p.1).getD p.2 []) :=
  realizeAtom 21 0 (fun _ _ => rfl)

theorem real_wordCount : Realizes D (fun n : Nat => (words n).length) :=
  realizeAtom 22 0 (fun _ _ => rfl)

theorem real_pred : Realizes D Nat.pred :=
  realizeAtom 23 0 (fun _ _ => rfl)

end Robust.VM
