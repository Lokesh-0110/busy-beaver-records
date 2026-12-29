import Robust.FPTactic
import Robust.Bounds

/-!
# Serialising an array of binary stacks

Store one delimited field per stack. Passing a stack moves it from a
suffix to a reversed prefix, introducing an empty field if the input
was exhausted. An update makes a forward pass and a return pass.
-/
namespace Robust.Low

private def fields : List Word → Word
  | [] => []
  | w::ws => marked w (fields ws)

instance stacksWire : Wire (List Word) := ⟨fields⟩

@[simp] theorem stack_nil_size : size ([] : List Word) = 0 := rfl

@[simp] theorem stack_cons_size (w : Word) (ws : List Word) :
    size (w::ws) = 2*w.length + 1 + size ws := marked_length _ _

theorem stacks_size_le (ws : List Word) (n : Nat)
    (h : ∀ i : Nat, (ws.getD i []).length ≤ n) :
    size ws ≤ ws.length * (2*n+1) := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have hw : w.length ≤ n := h 0
    have tl := ih fun i => h (i+1)
    rw [stack_cons_size, List.length_cons, Nat.succ_mul ws.length]
    omega

namespace FP
variable {D : Lang}

theorem pushField : FP D (fun p : Word × List Word => p.1 :: p.2) :=
  .recode (fun p => p) .ident (fun _ => rfl) (fun _ => rfl)

theorem popField : FP D (fun ws : List Word => (ws.headD [], ws.tail)) := by
  have f : FP D (fun w : Word => if w.isEmpty then [false] else w) :=
    .cond .empty (.const _) .ident
  refine .recode (fun ws : List Word => pack ws) f (fun _ => rfl) ?_
  rintro (_|⟨_|_,_⟩) <;> rfl

private abbrev Zipper := List Word × List Word

private def shift (z : Zipper) : Zipper := (z.2.headD [] :: z.1, z.2.tail)

private theorem shiftFP : FP D shift :=
  .pair (pushField.comp (.pair (FP.fst.comp (popField.comp .snd)) .fst))
    (FP.snd.comp (popField.comp .snd))

private def pass (z : Zipper) : Nat → Zipper
  | 0 => z
  | n+1 => pass (shift z) n

private theorem pass_succ (z : Zipper) (n : Nat) :
    pass z (n+1) = shift (pass z n) := by
  induction n generalizing z with
  | zero => rfl
  | succ i ih => exact ih (shift z)

private theorem pass_size (z : Zipper) (n : Nat) :
    size (pass z n).1 + size (pass z n).2 ≤ size z.1 + size z.2 + n := by
  induction n generalizing z with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [pass]
    apply Nat.le_trans (ih _)
    rcases z with ⟨l, _ | ⟨w,r⟩⟩ <;> simp [shift] <;> omega

private theorem passFP : FP D (fun p : Zipper × Nat => pass p.1 p.2) := by
  refine FP.iter (s := fun p i => pass p.1 i) .snd .fst shiftFP
    (fun p i _ => pass_succ _ _) ⟨.mul (.fixed 2) .arg, ?_⟩
  rintro ⟨⟨l,r⟩,n⟩ i hi
  have h := pass_size (l,r) i
  dsimp only at *
  generalize pass (l,r) i = z at *
  cases z
  dsimp only at h
  simp only [size_pair, Budget.eval, size_nat]
  omega

private theorem lookup_eq (i : Nat) (l ws : List Word) :
    (pass (l, ws) i).2.headD [] = ws.getD i [] := by
  induction i generalizing l ws with
  | zero => cases ws <;> rfl
  | succ i ih =>
    cases ws with
    | nil => exact ih _ []
    | cons w ws => exact ih _ ws

theorem readField : FP D (fun p : Nat × List Word => p.2.getD p.1 []) := by
  have h : FP D (fun p : Nat × List Word => pass ([], p.2) p.1) :=
    passFP.comp (.pair (.pair (.const []) .snd) .fst)
  exact (FP.fst.comp (popField.comp (FP.snd.comp h))).congr fun _ => lookup_eq _ _ _

private def back (w : Word) (z : Zipper) : Zipper := (w :: z.2.tail, z.1)

private theorem update_eq (i : Nat) (l ws : List Word) (w : Word) :
    pass (back w (pass (l,ws) i)) i = (Stack.put i w ws, l) := by
  induction i generalizing l ws with
  | zero => cases ws <;> rfl
  | succ i ih =>
    rw [pass_succ, pass]
    cases ws with
    | nil =>
      change shift (pass (back w (pass ([]::l,[]) i)) i) = _
      rw [ih]
      rfl
    | cons a ws =>
      change shift (pass (back w (pass (a::l,ws) i)) i) = _
      rw [ih]
      rfl

theorem writeField : FP D (fun p : Nat × Word × List Word => Stack.put p.1 p.2.1 p.2.2) := by
  let Q := Nat × Word × List Word
  have h : FP D (fun p : Q => pass ([], p.2.2) p.1) :=
    passFP.comp (.pair (.pair (.const []) (.comp .snd .snd)) .fst)
  have k : FP D (fun p : Q => back p.2.1 (pass ([], p.2.2) p.1)) :=
    .pair (pushField.comp (.pair (.comp .fst .snd) (FP.snd.comp (popField.comp (FP.snd.comp h)))))
      (FP.fst.comp h)
  refine (FP.fst.comp (passFP.comp (.pair k .fst))).congr ?_
  intro x
  rw [update_eq]

private def dropNums (n : Nat) : Nat → Nat
  | 0 => n
  | k+1 => dropNums (Robust.unpair n).2 k

private theorem dropNums_succ (n k : Nat) :
    dropNums n (k+1) = (Robust.unpair (dropNums n k)).2 := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => exact ih _

private theorem dropNums_le (n k : Nat) : dropNums n k ≤ n := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [dropNums_succ]
    exact Nat.le_trans (unpair_bounds _).2 ih

private theorem dropNumsFP : FP D (fun x : Nat × Nat => dropNums x.1 x.2) := by
  refine FP.iter (s := fun x i => dropNums x.1 i) .snd .fst
    (FP.snd.comp unpair) (fun _ _ _ => dropNums_succ _ _) ⟨.arg, ?_⟩
  rintro ⟨a,b⟩ i _
  have := dropNums_le a i
  simp only [size_pair, size_nat, Budget.eval]
  omega

def instrCode (e i : Nat) : Nat :=
  (Robust.unpair (dropNums (Robust.unpair e).2 i)).1

theorem instrCodeFP : FP D (fun x : Nat × Nat => instrCode x.1 x.2) :=
  .comp .fst (unpair.comp (dropNumsFP.comp (.pair (FP.snd.comp (unpair.comp .fst)) .snd)))

private theorem instrCode_aux (k u i : Nat) (d : Stack.Instr) :
    (Stack.program (joinNat k u)).getD i d =
      if i+1 ≤ k then Stack.decodeInstr (Robust.unpair (dropNums u i)).1 else d := by
  induction k generalizing u i with
  | zero =>
    rw [if_neg (by omega)]
    simp only [Stack.program, unpair_joinNat]
    rfl
  | succ k ih =>
    have z : Stack.program (joinNat (k+1) u) =
        Stack.decodeInstr (Robust.unpair u).1 :: Stack.program (joinNat k (Robust.unpair u).2) := by
      simp only [Stack.program, unpair_joinNat]
      rfl
    rw [z]
    cases i with
    | zero => rw [if_pos (by omega)]; rfl
    | succ i =>
      simp only [Nat.succ_le_succ_iff]
      exact ih (Robust.unpair u).2 i

theorem instrCode_eq (e i : Nat) :
    (Stack.program e).getD i (.jump i) =
      if i+1 ≤ (Robust.unpair e).1 then Stack.decodeInstr (instrCode e i) else .jump i := by
  have lem := instrCode_aux (Robust.unpair e).1 (Robust.unpair e).2 i (.jump i)
  simpa only [instrCode, Stack.program, unpair_joinNat] using lem

end FP
end Robust.Low
