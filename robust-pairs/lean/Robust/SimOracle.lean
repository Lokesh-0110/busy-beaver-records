import Robust.SimSpec

/-!
# Nested oracle calls by replay

The private transcript w contains answers already obtained from the
replacement program. The outer transcript h supplies its answers.
Replaying the inner program on w either gives a value or identifies
one further question. At most r such questions can be asked.
-/
namespace Robust.Low.Sim
open VM

private def request (r a : Nat) (v : Value) (i : Nat) (w : Word) : State :=
  if i = 0 then frame v.snd.asNum (unpair a).1 v.fst w 11 0 blank []
  else start (ticks v.fst.asNum v.snd.fst.asWord r - 1) (unpair v.fst.asNum).1
    (.word v.snd.fst.asWord) w

private def render (i : Nat) (z : Reply) : Reply :=
  if z.1 then (true, if i = 0 then z.2.1 else .opt (some z.2.1.asBit), z.2.2)
  else (false,blank,z.2.2)

private def supply (r a i : Nat) := askBy (eval r) (if i = 0 then (unpair a).2 else a)

private theorem subAsk_eq (r a : Nat) (v : Value) (h : Word) (i : Nat) (w : Word) :
    subAsk r a v h i w =
      call (request r a v i w) (frame r a v h 6 i blank w) := by
  unfold subAsk request
  split <;> rfl

private def Probes (m r a : Nat) (v : Value) (i : Nat) (t : Tree Value) : Prop :=
  ∀ w : Word, w.length ≤ r → ∃ z : Reply,
    Work op resume (cap m) (request r a v i w) z (fee r) ∧
    z.2.1.mass ≤ 4*r+3 ∧ z.2.2.length ≤ r ∧ render i z = t.feed w

variable {m r a i : Nat} {v : Value} {t : Tree Value}

private theorem answer_feed (r e : Nat) (q h : Word) (k : Bool → Tree Value) :
    (((Tree.ask q k).subst (askBy (eval r) e)).feed h) =
      let z := (eval r e (.word q)).feed h
      if z.1 then ((k z.2.1.asBit).subst (askBy (eval r) e)).feed z.2.2
      else (false,blank,z.2.2) := by
  rw [Tree.subst, Tree.feed_bind, askBy, Tree.feed_convert]
  cases hx : ((eval r e (.word q)).feed h).1 <;> simp [hx] <;> rfl

private def cost (r n : Nat) := (2*n+2)*(fee r+1)

private theorem cost_succ (r n : Nat) :
    cost r (n+1) = 1+fee r+(1+fee r+cost r n) := by
  unfold cost
  rw [show 2*(n+1)+2 = 2*n+2+2 by omega, Nat.add_mul]
  omega

private theorem sub_go (hr : r ≤ m) (ha : a ≤ r) (hv : v.mass ≤ r) (hi : i ≤ 1)
    (ready : Ready m r) (pr : Probes m r a v i t)
    (s : Tree Value) (n : Nat) (w h : Word)
    (prefixOk : ∀ l, t.feed (w ++ l) = s.feed l)
    (bounded : s.within n r) (hw : w.length + n ≤ r) (hh : h.length ≤ m) :
    Performs m (subAsk r a v h i w) ((s.subst (supply r a i)).feed h) (cost r n) := by
  induction s generalizing n w h with
  | ret x =>
    obtain ⟨z,sub,hz,ht,out⟩ := pr w (by omega)
    rw [subAsk_eq]
    have eq : render i z = (true,x,[]) := out.trans (by simpa using prefixOk [])
    unfold render at eq
    split at eq
    · rename_i done
      have e := congrArg (fun p : Reply => p.2.1) eq
      apply Performs.weaken (n := 1+fee r+1)
      · apply Performs.next sub
        · rw [resume_frame]
          apply frame_size <;> simp only [limit,blank,Value.mass,List.length_nil] <;> omega
        · rw [resume_frame,op_frame]
          change Performs _ (subAnswer _ _ _ _ _ _ _) (true,x,h) _
          simp only [subAnswer,done,↓reduceIte]
          dsimp only at e
          rw [e]
          exact Performs.done _ _
      · rw [cost,Nat.add_mul]; omega
    · simp at eq
  | ask q k ih =>
    obtain ⟨z,sub,hz,ht,out⟩ := pr w (by omega)
    have eq : render i z = (false,blank,q) := out.trans (by simpa using prefixOk [])
    unfold render at eq
    split at eq
    · simp at eq
    · rename_i no
      have no' := Bool.eq_false_iff.mpr no
      have e := congrArg (fun p : Reply => p.2.2) eq
      dsimp only at e
      cases n with
      | zero => exact False.elim (Nat.lt_irrefl 0 bounded.2.1)
      | succ n =>
        rw [subAsk_eq,cost_succ]
        apply Performs.next sub
        · rw [resume_frame]
          apply frame_size <;> simp only [limit,blank,Value.mass,List.length_nil] <;> omega
        · rw [resume_frame,op_frame]
          simp only [stage,subAnswer,no',Bool.false_eq_true,↓reduceIte,e,more]
          let j := if i = 0 then (unpair a).2 else a
          have hj : j ≤ r := by unfold j; split; exact Nat.le_trans (unpair_bounds a).2 ha; exact ha
          have hq := bounded.1
          have childRun := ready r j (.word q) h (Nat.le_refl _) (by unfold limit; omega)
            (by simp only [Value.mass,limit]; omega) hh
          have bds := feed_both (e := j) (v := .word q) hr hh
          apply Performs.next childRun
          · rw [resume_frame]
            apply frame_size <;> simp only [limit,blank,Value.mass,List.length_nil] <;> omega
          · rw [resume_frame,op_frame]
            change Performs _ (subAgain r a v i w _) (((Tree.ask q k).subst (askBy (eval r) j)).feed h) _
            rw [answer_feed]
            simp only [subAgain]
            split
            · apply ih
              · intro l
                rw [List.append_assoc]
                exact prefixOk (_ :: l)
              · exact bounded.2.2 _
              · simp; omega
              · exact bds.2
            · rename_i bad
              have eb := (feed_bounds r j (.word q) h).2.2 (Bool.eq_false_iff.mpr bad)
              generalize (eval r j (.word q)).feed h = z' at *
              obtain ⟨b,u,l⟩ := z'
              simp only at bad eb ⊢
              rw [Bool.eq_false_iff.mpr bad,eb.2]
              exact (Performs.done _ _).weaken (by rw [cost,Nat.add_mul]; omega)

private theorem sub_start (hr : r ≤ m) (ha : a ≤ r) (hv : v.mass ≤ r) (hi : i ≤ 1)
    (ready : Ready m r) (pr : Probes m r a v i t)
    (bd : t.bounded r) (h : Word) (hh : h.length ≤ m) :
    Performs m (subAsk r a v h i []) ((t.subst (supply r a i)).feed h) (slots r) :=
  (sub_go hr ha hv hi ready pr t r [] h (fun _ => rfl) bd (by simp) hh).weaken
    (Nat.mul_le_mul_right _ (by omega))

private theorem convert_bind {α β γ : Type} (t : Tree α) (f : α → Tree β) (g : β → γ) :
    (t.bind f).convert g = t.bind (fun x => (f x).convert g) := by
  induction t with
  | ret => rfl
  | ask q k ih => exact congrArg (Tree.ask q) (funext ih)

private theorem convert_subst {α β : Type} (t : Tree α) (f : Word → Tree Bool) (g : α → β) :
    (t.subst f).convert g = (t.convert g).subst f := by
  induction t with
  | ret => rfl
  | ask q k ih =>
    rw [Tree.subst, convert_bind]
    exact congrArg (Tree.bind (f q)) (funext ih)

private theorem convert_twice {α β γ : Type} (t : Tree α) (f : α → β) (g : β → γ) :
    (t.convert f).convert g = t.convert (fun x => g (f x)) :=
  convert_bind t (fun x => .ret (f x)) g

private theorem slots_pos (r : Nat) : 1 ≤ slots r := by
  rw [slots,Nat.add_mul]
  omega

theorem handles_stack (m r : Nat) : Handles m r 8 := by
  intro a v h hr ha hv hh ready
  simp only [initial,instr]
  split
  · rename_i ok
    let p := stackTree (unpair a).1 v.fst.asWord v.snd.asNum
    have bd : p.bounded r := Tree.bounded_mono (bounded_stackTree _ _ _) ok
    have pr : Probes m r a v 0 (p.convert Value.opt) := by
      intro w hw
      let z := p.feed w
      refine ⟨(z.1,.opt z.2.1,z.2.2),?_,?_,?_,?_⟩
      · have hp : 0 < (r+1)^4 := Nat.pow_pos (Nat.succ_pos r)
        apply Work.weaken (n := 1) _ (by unfold fee; omega)
        apply Work.done
        · have he := (unpair_bounds a).1
          have hm := v.mass_fst_le
          change size (frame v.snd.asNum (unpair a).1 v.fst w 11 0 blank [] default) ≤ _
          apply frame_size <;> simp only [limit, blank,Value.mass,List.length_nil]
          all_goals try change 2 ≤ _
          all_goals try change 0 ≤ _
          all_goals omega
        · rfl
      · change 3 ≤ _; omega
      · have all {α : Type} (u : Tree α) : Tree.All u (fun _ => True) := by
          induction u with
          | ret => trivial
          | ask _ _ ih => exact ih
        have theSpec := Tree.feed_spec bd (all p) w
        cases e : z.1 with
        | false => exact (theSpec.2 e).1
        | true => exact Nat.le_trans (theSpec.1 e).1 hw
      · rw [Tree.feed_convert]
        rfl
    rw [convert_subst]
    exact sub_start hr ha hv (by decide : 0 ≤ 1) ready pr
      (Tree.bounded_convert bd _) h hh
  · exact (Performs.done _ _).weaken (slots_pos r)

theorem handles_trial (m r : Nat) : Handles m r 10 := by
  intro a v h hr ha hv hh ready
  simp only [initial,instr,trial]
  split
  · rename_i ok
    let j := v.fst.asNum
    let w := v.snd.fst.asWord
    have je : j ≤ r := Nat.le_trans v.fst.num_le_mass (Nat.le_trans v.mass_fst_le hv)
    have we : w.length ≤ r := Nat.le_trans v.snd.fst.word_le_mass
      (Nat.le_trans v.snd.mass_fst_le (Nat.le_trans v.mass_snd_le hv))
    have small : v.snd.snd.asNum ≤ r := Nat.le_trans v.snd.snd.num_le_mass
      (Nat.le_trans v.snd.mass_snd_le (Nat.le_trans v.mass_snd_le hv))
    have fit : price j w ≤ r := Nat.le_trans ((ticks_le _ _ _).mp ok) small
    have teq : ticks j w r = price j w := by rw [ticks_eq, Nat.min_eq_right (by omega)]
    let p := eval (price j w - 1) (unpair j).1 (.word w)
    let g : Value → Value := fun z => .opt (some z.asBit)
    have bd : p.bounded r := Tree.bounded_mono (eval_bounded _ _ _) (by omega)
    have pr : Probes m r a v 1 (p.convert g) := by
      intro u hu
      have hrun := ready (price j w - 1) (unpair j).1 (.word w) u (by omega)
        (by have := (unpair_bounds j).1; unfold limit; omega)
        (by simp only [limit,Value.mass]; omega) (by omega)
      have bds := feed_both (e := (unpair j).1) (v := .word w) (by omega : price j w - 1 ≤ r) hu
      refine ⟨p.feed u,?_,?_,bds.2,?_⟩
      · change Work op resume (cap m) (start (ticks j w r - 1) (unpair j).1 (.word w) u) _ _
        rw [teq]
        exact hrun
      · have hsmall : (p.feed u).2.1.mass ≤ 4*(price j w - 1)+2 := bds.1
        omega
      · rw [Tree.feed_convert]
        rfl
    rw [child_eq _ _ _ fit, convert_subst, tree, convert_twice, convert_twice]
    exact sub_start hr ha hv (by decide : 1 ≤ 1) ready pr (Tree.bounded_convert bd _) h hh
  · exact (Performs.done _ _).weaken (slots_pos r)

end Robust.Low.Sim
