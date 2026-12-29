module
public import Elementary.StackToken

/-! Moving, deleting and copying unary tokens. -/
@[expose] public section
open OAI.TuringRigidity
namespace Elementary.Stack
open Flow
def fixed (d : Move) : Flow := atomic fun _ => d
theorem fixed_run (d : Move) (X : Oracle) (w : Work) :
    Does (fixed d) X w (w.act d) 1 := one _ _ _

def transfer (active : View → Bool) (init digit finish : Move) : Flow :=
  (fixed init).seq ((loop active (fixed digit)).seq (fixed finish))

def lr : Flow :=
  transfer (fun v => v.l == some true) ⟨.stay, .push false, .stay⟩ ⟨.pop, .push true, .stay⟩ ⟨.pop, .stay, .stay⟩

theorem run_lr (X : Oracle) (n : ℕ) (l r z : Tape) :
    Does lr X ⟨tok n l, r, z⟩ ⟨l, tok n r, z⟩ (2*n+3) := by
  have h (k : ℕ) : Does (loop (fun v => v.l == some true) (fixed ⟨.pop, .push true, .stay⟩)) X
      ⟨tok n l, tok k r, z⟩ ⟨false :: l, tok (n+k) r, z⟩ (2*n+1) := by
    induction n generalizing k with
    | zero =>
      simp only [Nat.zero_add,Nat.mul_zero]
      exact stop rfl
    | succ n ih =>
      rw [show n+1+k = n+(k+1) by omega]
      rw [tok_succ]
      have hstep : Does (fixed ⟨.pop, .push true, .stay⟩) X
          ⟨true :: tok n l, tok k r, z⟩ ⟨tok n l, tok (k+1) r, z⟩ 1 := by
        simp only [tok_succ]
        exact fixed_run _ _ _
      exact (again rfl hstep (ih (k+1))).mono (by omega)
  have init : Does (fixed ⟨.stay, .push false, .stay⟩) X ⟨tok n l, r, z⟩ ⟨tok n l, tok 0 r, z⟩ 1 := fixed_run _ _ _
  have last : Does (fixed ⟨.pop, .stay, .stay⟩) X ⟨false :: l, tok n r, z⟩ ⟨l, tok n r, z⟩ 1 := fixed_run _ _ _
  exact (init.seq ((h 0).seq last)).mono (by omega)

def rl : Flow :=
  transfer (fun v => v.r == some true) ⟨.push false, .stay, .stay⟩ ⟨.push true, .pop, .stay⟩ ⟨.stay, .pop, .stay⟩

theorem run_rl (X : Oracle) (n : ℕ) (l r z : Tape) :
    Does rl X ⟨l, tok n r, z⟩ ⟨tok n l, r, z⟩ (2*n+3) := by
  have h (k : ℕ) : Does (loop (fun v => v.r == some true) (fixed ⟨.push true, .pop, .stay⟩)) X
      ⟨tok k l, tok n r, z⟩ ⟨tok (n+k) l, false :: r, z⟩ (2*n+1) := by
    induction n generalizing k with
    | zero =>
      simp only [Nat.zero_add,Nat.mul_zero]
      exact stop rfl
    | succ n ih =>
      rw [show n+1+k = n+(k+1) by omega]
      rw [tok_succ]
      have hstep : Does (fixed ⟨.push true, .pop, .stay⟩) X
          ⟨tok k l, true :: tok n r, z⟩ ⟨tok (k+1) l, tok n r, z⟩ 1 := by
        simp only [tok_succ]
        exact fixed_run _ _ _
      exact (again rfl hstep (ih (k+1))).mono (by omega)
  have init : Does (fixed ⟨.push false, .stay, .stay⟩) X ⟨l, tok n r, z⟩ ⟨tok 0 l, tok n r, z⟩ 1 := fixed_run _ _ _
  have last : Does (fixed ⟨.stay, .pop, .stay⟩) X ⟨tok n l, false :: r, z⟩ ⟨tok n l, r, z⟩ 1 := fixed_run _ _ _
  exact (init.seq ((h 0).seq last)).mono (by omega)

def lz : Flow :=
  transfer (fun v => v.l == some true) ⟨.stay, .stay, .push false⟩ ⟨.pop, .stay, .push true⟩ ⟨.pop, .stay, .stay⟩

theorem run_lz (X : Oracle) (n : ℕ) (l r z : Tape) :
    Does lz X ⟨tok n l, r, z⟩ ⟨l, r, tok n z⟩ (2*n+3) := by
  have h (k : ℕ) : Does (loop (fun v => v.l == some true) (fixed ⟨.pop, .stay, .push true⟩)) X
      ⟨tok n l, r, tok k z⟩ ⟨false :: l, r, tok (n+k) z⟩ (2*n+1) := by
    induction n generalizing k with
    | zero =>
      simp only [Nat.zero_add,Nat.mul_zero]
      exact stop rfl
    | succ n ih =>
      rw [show n+1+k = n+(k+1) by omega]
      rw [tok_succ]
      have hstep : Does (fixed ⟨.pop, .stay, .push true⟩) X
          ⟨true :: tok n l, r, tok k z⟩ ⟨tok n l, r, tok (k+1) z⟩ 1 := by
        simp only [tok_succ]
        exact fixed_run _ _ _
      exact (again rfl hstep (ih (k+1))).mono (by omega)
  have init : Does (fixed ⟨.stay, .stay, .push false⟩) X ⟨tok n l, r, z⟩ ⟨tok n l, r, tok 0 z⟩ 1 := fixed_run _ _ _
  have last : Does (fixed ⟨.pop, .stay, .stay⟩) X ⟨false :: l, r, tok n z⟩ ⟨l, r, tok n z⟩ 1 := fixed_run _ _ _
  exact (init.seq ((h 0).seq last)).mono (by omega)

def zl : Flow :=
  transfer (fun v => v.z == some true) ⟨.push false, .stay, .stay⟩ ⟨.push true, .stay, .pop⟩ ⟨.stay, .stay, .pop⟩

theorem run_zl (X : Oracle) (n : ℕ) (l r z : Tape) :
    Does zl X ⟨l, r, tok n z⟩ ⟨tok n l, r, z⟩ (2*n+3) := by
  have h (k : ℕ) : Does (loop (fun v => v.z == some true) (fixed ⟨.push true, .stay, .pop⟩)) X
      ⟨tok k l, r, tok n z⟩ ⟨tok (n+k) l, r, false :: z⟩ (2*n+1) := by
    induction n generalizing k with
    | zero =>
      simp only [Nat.zero_add,Nat.mul_zero]
      exact stop rfl
    | succ n ih =>
      rw [show n+1+k = n+(k+1) by omega]
      rw [tok_succ]
      have hstep : Does (fixed ⟨.push true, .stay, .pop⟩) X
          ⟨tok k l, r, true :: tok n z⟩ ⟨tok (k+1) l, r, tok n z⟩ 1 := by
        simp only [tok_succ]
        exact fixed_run _ _ _
      exact (again rfl hstep (ih (k+1))).mono (by omega)
  have init : Does (fixed ⟨.push false, .stay, .stay⟩) X ⟨l, r, tok n z⟩ ⟨tok 0 l, r, tok n z⟩ 1 := fixed_run _ _ _
  have last : Does (fixed ⟨.stay, .stay, .pop⟩) X ⟨tok n l, r, false :: z⟩ ⟨tok n l, r, z⟩ 1 := fixed_run _ _ _
  exact (init.seq ((h 0).seq last)).mono (by omega)

def erase : Flow :=
  transfer (fun v => v.l == some true) ⟨.stay, .stay, .stay⟩ ⟨.pop, .stay, .stay⟩ ⟨.pop, .stay, .stay⟩

theorem run_erase (X : Oracle) (n : ℕ) (l r z : Tape) :
    Does erase X ⟨tok n l, r, z⟩ ⟨l, r, z⟩ (2*n+3) := by
  have h : Does (loop (fun v => v.l == some true) (fixed ⟨.pop, .stay, .stay⟩)) X
      ⟨tok n l, r, z⟩ ⟨false :: l, r, z⟩ (2*n+1) := by
    induction n with
    | zero =>
      simp only [Nat.zero_add,Nat.mul_zero]
      exact stop rfl
    | succ n ih =>
      rw [tok_succ]
      have hstep : Does (fixed ⟨.pop, .stay, .stay⟩) X
          ⟨true :: tok n l, r, z⟩ ⟨tok n l, r, z⟩ 1 := by
        exact fixed_run _ _ _
      exact (again rfl hstep ih).mono (by omega)
  have init : Does (fixed ⟨.stay, .stay, .stay⟩) X ⟨tok n l, r, z⟩ ⟨tok n l, r, z⟩ 1 := fixed_run _ _ _
  have last : Does (fixed ⟨.pop, .stay, .stay⟩) X ⟨false :: l, r, z⟩ ⟨l, r, z⟩ 1 := fixed_run _ _ _
  exact (init.seq (h.seq last)).mono (by omega)

def splitLRZ : Flow :=
  transfer (fun v => v.l == some true) ⟨.stay, .push false, .push false⟩ ⟨.pop, .push true, .push true⟩ ⟨.pop, .stay, .stay⟩

theorem run_splitLRZ (X : Oracle) (n : ℕ) (l r z : Tape) :
    Does splitLRZ X ⟨tok n l, r, z⟩ ⟨l, tok n r, tok n z⟩ (2*n+3) := by
  have h (k : ℕ) : Does (loop (fun v => v.l == some true) (fixed ⟨.pop, .push true, .push true⟩)) X
      ⟨tok n l, tok k r, tok k z⟩ ⟨false :: l, tok (n+k) r, tok (n+k) z⟩ (2*n+1) := by
    induction n generalizing k with
    | zero =>
      simp only [Nat.zero_add,Nat.mul_zero]
      exact stop rfl
    | succ n ih =>
      rw [show n+1+k = n+(k+1) by omega]
      rw [tok_succ]
      have hstep : Does (fixed ⟨.pop, .push true, .push true⟩) X
          ⟨true :: tok n l, tok k r, tok k z⟩ ⟨tok n l, tok (k+1) r, tok (k+1) z⟩ 1 := by
        simp only [tok_succ]
        exact fixed_run _ _ _
      exact (again rfl hstep (ih (k+1))).mono (by omega)
  have init : Does (fixed ⟨.stay, .push false, .push false⟩) X ⟨tok n l, r, z⟩ ⟨tok n l, tok 0 r, tok 0 z⟩ 1 := fixed_run _ _ _
  have last : Does (fixed ⟨.pop, .stay, .stay⟩) X ⟨false :: l, tok n r, tok n z⟩ ⟨l, tok n r, tok n z⟩ 1 := fixed_run _ _ _
  exact (init.seq ((h 0).seq last)).mono (by omega)


def dup : Flow := splitLRZ.seq (rl.seq zl)
theorem run_dup (X : Oracle) (n : ℕ) (l r z : Tape) :
    Does dup X ⟨tok n l,r,z⟩ ⟨tok n (tok n l),r,z⟩ (6*n+9) :=
  ((run_splitLRZ X n l r z).seq
    ((run_rl X n l r (tok n z)).seq (run_zl X n (tok n l) r z))).mono (by omega)

def under : Flow := lz.seq (erase.seq zl)
theorem run_under (X : Oracle) (m n : ℕ) (l r z : Tape) :
    Does under X ⟨tok m (tok n l),r,z⟩ ⟨tok m l,r,z⟩ (4*m+2*n+9) :=
  ((run_lz X m (tok n l) r z).seq
    ((run_erase X n l r (tok m z)).seq (run_zl X m l r z))).mono (by omega)

end Elementary.Stack
