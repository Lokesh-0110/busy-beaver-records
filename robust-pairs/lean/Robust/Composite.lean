import Robust.Realize
import Robust.EngineBound

/-! # Compiling composition, branching and calls to oracles -/

namespace Robust.VM
open Data (width)
variable {α β γ : Type} [Data α] [Data β] [Data γ] {D : Lang}

theorem real_ident : Realizes D (fun x : α => x) :=
  real_instr 1 0 .arg fun _ _ _ => rfl

theorem real_pair {f : α → β} {g : α → γ} (hf : Realizes D f) (hg : Realizes D g) :
    Realizes D (fun x => (f x,g x)) := by
  obtain ⟨a,p,h⟩ := hf
  obtain ⟨b,q,k⟩ := hg
  apply real_instr 2 (joinNat a b) (.add p q)
  intro x r hr
  rw [Budget.eval] at hr
  simp only [instr, unpair_joinNat, Tree.run_bind, Tree.run_convert, val_pair,
    h x r (by omega), k x r (by omega)]

theorem real_comp {f : β → γ} {g : α → β} (bound : PolyBound g)
    (hf : Realizes D f) (hg : Realizes D g) : Realizes D (fun x => f (g x)) := by
  obtain ⟨a,p,h⟩ := hf
  obtain ⟨b,q,k⟩ := hg
  obtain ⟨t,ht⟩ := bound
  apply real_instr 3 (joinNat a b) (.add (p.comp t) q)
  intro x r hr
  rw [Budget.eval, Budget.eval_comp] at hr
  simp only [instr, unpair_joinNat, Tree.run_bind, k x r (by omega)]
  exact h _ r (Nat.le_trans (p.mono (ht x)) (by omega))

theorem real_cond {p : α → Bool} {f g : α → β}
    (hp : Realizes D p) (hf : Realizes D f) (hg : Realizes D g) :
    Realizes D (fun x => if p x then f x else g x) := by
  obtain ⟨a,u,h⟩ := hp
  obtain ⟨c,v,k⟩ := hf
  obtain ⟨d,w,l⟩ := hg
  apply real_instr 4 (joinNat a (joinNat c d)) (.add u (.add v w))
  intro x r hr
  simp only [Budget.eval] at hr
  simp only [instr, unpair_joinNat, Tree.run_bind, h x r (by omega), val_bit, Value.asBit_bit]
  split
  · exact k _ _ (by omega)
  · exact l _ _ (by omega)

theorem real_ask : Realizes D D := by
  apply real_instr 7 0 .arg
  intro x r h
  rfl

omit [Data α] in
private theorem simulate {A : Lang} {T : Tree α} {t r e : Nat} {p : Budget}
    (hp : ∀ q : Word, ∀ b, p.eval (width q) ≤ b →
      (eval b e (val q)).run D = val (A q))
    (ht : T.bounded t) (limit : p.eval t ≤ r) :
    (T.subst (askBy (eval r) e)).run D = T.run A := by
  rw [Tree.run_subst]
  apply Tree.run_congr ht
  intro q hq
  unfold askBy
  rw [Tree.run_convert]
  exact congrArg Value.asBit (hp q r (Nat.le_trans (p.mono hq) limit))

theorem real_stack (i : Nat) {A : Lang} (h : Realizes D A) :
    Realizes D (fun p : Word × Nat => Stack.run i A p.1 p.2) := by
  obtain ⟨e,p,hp⟩ := h
  apply real_instr 8 (joinNat i e) (.add .arg p)
  rintro ⟨w,t⟩ r hr
  simp only [Budget.eval, Data.width_pair, Data.width_word, Data.width_counter] at hr
  simp only [instr, unpair_joinNat, val_pair, val_word, val_num, Value.fst_pair, Value.snd_pair,
    Value.asWord_word, Value.asNum_num, if_pos (show w.length + t ≤ r by omega)]
  rw [Tree.run_convert, simulate hp (bounded_stackTree i w t) (by omega), run_stackTree]
  rfl

/-- Use the clocked interpreter as its own enumeration. -/
def library : Library where
  strategy i w := (tree i w).action
  exponent i := (unpair i).2
  test D i w t := (trial tree i w t).run D

theorem price_pos (i : Nat) (w : Word) : 0 < price i w :=
  Nat.pow_pos (by omega : 0 < w.length+2)

theorem replay (i : Nat) (D : Lang) (w : Word) :
    library.run i D w = (tree i w).run D := by
  apply Tree.replay (tree_bounded i w)
  · rfl
  · change price i w - 1 < price i w
    have := price_pos i w
    omega

theorem trial_eq (i : Nat) (w : Word) (t : Nat) (D : Lang) :
    library.test D i w t =
      if price i w ≤ t then some (library.run i D w) else none := by
  rw [replay]
  change (trial tree i w t).run D = _
  simp only [trial, ticks_le]
  split <;> simp

theorem real_next (i : Nat) :
    Realizes D (fun p : Word × Word => library.strategy i p.1 p.2) := by
  apply real_instr 9 i (.pow (.add .arg (.fixed 2)) (unpair i).2)
  rintro ⟨w,h⟩ r hr
  have le : price i w ≤ r := Nat.le_trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.le_add_right w.length h.length) 2)
      (unpair i).2) hr
  simp only [instr, val_pair, val_word, Value.fst_pair, Value.snd_pair,
    Value.asWord_word, child_eq _ _ _ le]
  rfl

theorem real_universal {A : Lang} (h : Realizes D A) :
    Realizes D (fun p : Nat × Word × Nat => library.test A p.1 p.2.1 p.2.2) := by
  obtain ⟨e,p,hp⟩ := h
  apply real_instr 10 e (.add .arg p)
  rintro ⟨i,w,t⟩ r hr
  simp only [Budget.eval, Data.width_pair, Data.width_word, Data.width_counter] at hr
  simp only [instr, val_pair, val_word, val_num, Value.fst_pair, Value.snd_pair,
    Value.asWord_word, Value.asNum_num, Tree.run_convert, trial_eq, trial, ticks_le]
  split
  · rename_i ht
    have bd := Tree.bounded_convert (tree_bounded i w) (@some Bool)
    rw [child_eq r i w (by omega), simulate hp bd (Nat.le_trans
      (p.mono (show price i w - 1 ≤ i+(w.length+t) by omega)) (by omega)),
      Tree.run_convert, replay]
    rfl
  · rfl

theorem next_bound (i : Nat) :
    PolyBound (fun p : Word × Word => library.strategy i p.1 p.2) := by
  refine ⟨.add (.fixed 2) (.pow (.add .arg (.fixed 2)) (unpair i).2), ?_⟩
  rintro ⟨w,h⟩
  have len := Tree.action_length (tree_bounded i w) h
  have le := Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.le_add_right w.length h.length) 2)
    (unpair i).2
  change width (((tree i w).action h).1, ((tree i w).action h).2) ≤ _
  simp only [Budget.eval, Data.width_pair, Data.width_bit, Data.width_word]
  unfold price clock at len
  omega

end Robust.VM
