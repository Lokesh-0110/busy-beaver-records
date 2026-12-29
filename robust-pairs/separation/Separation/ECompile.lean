import Separation.EF

/-!
# Compiling elementary word programs to oracle Turing machines

This extends the size and realization arguments of Robust.BlockCodeSize
and Robust.BlockCodeRealize to elementary bounds. The block language,
its execution rules, and both machine simulators are unchanged. Primitive
instructions use their existing polynomial implementations.
-/
namespace Robust.Low

def ESmall {α : Type} [Wire α] (n : α → Nat) : Prop :=
  ∃ p : EB, ∀ x, n x ≤ p.eval (size x)

section
variable {D : Lang} {α β : Type} [Wire α] [Wire β] {f : α → β}

theorem EF.small (h : EF D f) : ESmall (fun x => size (f x)) := by
  induction h with
  | ident => exact ⟨.arg, fun _ => Nat.le_refl _⟩
  | const y => exact ⟨.fixed (size y), fun _ => Nat.le_refl _⟩
  | pair _ _ ih jh =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := jh
    refine ⟨.add (.add (.mul (.fixed 2) p) (.fixed 1)) q, fun x => ?_⟩
    have hx := hp x
    have hy := hq x
    dsimp only at hx hy ⊢
    simp only [size_pair, EB.eval]
    omega
  | comp _ _ ih jh =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := jh
    refine ⟨p.comp q, fun x => ?_⟩
    rw [EB.eval_comp]
    exact Nat.le_trans (hp _) (p.mono (hq x))
  | fst | snd =>
    refine ⟨.arg, ?_⟩
    rintro ⟨x,y⟩
    simp only [size_pair, EB.eval]
    omega
  | cond _ _ _ _ ih jh =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := jh
    refine ⟨.add p q, fun x => ?_⟩
    have hx := hp x
    have hy := hq x
    dsimp only at hx hy ⊢
    rw [EB.eval]
    split <;> omega
  | push b => exact ⟨.add .arg (.fixed 1), fun _ => Nat.le_refl _⟩
  | head | empty | ask => exact ⟨.fixed 1, fun _ => Nat.le_refl _⟩
  | tail => exact ⟨.arg, fun x => by simp [EB.eval]⟩
  | len => exact ⟨.arg, fun x => Nat.le_of_eq (size_nat _)⟩
  | recode u _ hui huo ih =>
    obtain ⟨p,hp⟩ := ih
    refine ⟨p, fun x => ?_⟩
    have hx := hp (u x)
    dsimp only [size] at hx ⊢
    rw [hui,huo] at hx
    exact hx
  | iter _ _ _ _ bound _ _ _ =>
    obtain ⟨p,hp⟩ := bound
    exact ⟨p, fun x => hp x _ (Nat.le_refl _)⟩

end

def EImplements (D : Lang) {α β : Type} [Wire α] [Wire β] (f : α → β) : Prop :=
  ∀ i k, i < k → ∃ (c : Cmd) (p : EB), ∀ (x : α) (s : Store),
    s i = pack x → Free s k → Runs D c s (put s i (pack (f x))) (p.eval (size x))

variable {α β γ σ : Type} [Wire α] [Wire β] [Wire γ] [Wire σ] {D : Lang}
  {i k : Nat} {s : Store}

namespace EImplements

theorem ident : EImplements D (fun x : α => x) := by
  intro i k lt
  refine ⟨.skip,.fixed 0,fun x s hi _ => ?_⟩
  rw [← hi,put_self]
  exact .skip

theorem comp {f : β → γ} {g : α → β} (hf : EImplements D f) (hg : EImplements D g)
    (sm : ESmall (fun x => size (g x))) : EImplements D (fun x => f (g x)) := by
  intro i k lt
  obtain ⟨a,p,ha⟩ := hf i k lt
  obtain ⟨b,q,hb⟩ := hg i k lt
  obtain ⟨r,hr⟩ := sm
  refine ⟨.seq b a,.add q (p.comp r), ?_⟩
  intro x s hi free
  have last := ha (g x) _ (put_same s i _) (free.update lt _)
  rw [put_overwrite] at last
  exact ((hb x s hi free).seq last).weaken (by
    rw [EB.eval,EB.eval_comp]
    exact Nat.add_le_add_left (p.mono (hr x)) _)

theorem fork {f : α → β} {g : α → γ} (hf : EImplements D f) (hg : EImplements D g)
    (lt : i < k) :
    ∃ (c : Cmd) (p : EB), ∀ x s, s i = pack x → Free s k →
      Runs D c s (put (put s k (pack (f x))) i (pack (g x))) (p.eval (size x)) := by
  obtain ⟨a,p,ha⟩ := hf k (k+1) (by omega)
  obtain ⟨b,q,hb⟩ := hg i (k+1) (by omega)
  refine ⟨.seq (copy i k (k+1)) (.seq a b),
    .add (.add (.mul (.fixed 14) .arg) (.fixed 2)) (.add p q), ?_⟩
  intro x s hi free
  have start := run_copy (D := D) (Nat.ne_of_lt lt) (show i ≠ k+1 by omega)
    (Nat.ne_of_lt (Nat.lt_succ_self _)) hi (free k (by omega)) (free (k+1) (by omega))
  have right := ha x _ (put_same s k _) (free.bump.update (Nat.lt_succ_self _) _)
  rw [put_overwrite] at right
  have left := hb x (put s k (pack (f x))) (by rw [put_other (Nat.ne_of_lt lt),hi])
    (free.bump.update (Nat.lt_succ_self _) _)
  exact start.seq (right.seq left)

theorem pair {f : α → β} {g : α → γ} (hf : EImplements D f) (hg : EImplements D g)
    (sm : ESmall (fun x => size (f x))) : EImplements D (fun x => (f x, g x)) := by
  intro i k lt
  obtain ⟨a,p,ha⟩ := fork hf hg lt
  obtain ⟨q,hq⟩ := sm
  refine ⟨.seq a (join i k (k+1)), .add p (.add (.mul (.fixed 14) q) (.fixed 3)), ?_⟩
  intro x s hi free
  have post := run_join (D := D) (Nat.ne_of_lt lt) (show i ≠ k+1 by omega)
    (Nat.ne_of_lt (Nat.lt_succ_self _)) (put_same (put s k (pack (f x))) i (pack (g x)))
    (v := pack (f x)) (by simp [Ne.symm (Nat.ne_of_lt lt)])
    ((free.bump.update (i := k) (by omega) _ |>.update (i := i) (by omega) _) _ (by omega))
  rw [put_comm (i:=i) (j:=k) (by omega) _ _ ([] : Word), put_overwrite, put_overwrite,
    show put s k [] = s by rw [← free k (by omega),put_self]] at post
  refine ((ha _ _ hi free).seq post).weaken ?_
  have hx : (pack (f x)).length ≤ q.eval (size x) := hq x
  simp only [EB.eval]
  omega

theorem cond {p : α → Bool} {f g : α → β} (hp : EImplements D p) (hf : EImplements D f)
    (hg : EImplements D g) : EImplements D (fun x => if p x then f x else g x) := by
  intro i k lt
  obtain ⟨a,q,ha⟩ := fork hp (ident (α := α)) lt
  obtain ⟨b,r,hb⟩ := hf i k lt
  obtain ⟨c,u,hc⟩ := hg i k lt
  refine ⟨.seq a (.ifOne k (.seq (.pop k) b) (.seq (.pop k) c)),
    .add q (.add (.add r u) (.fixed 3)), ?_⟩
  intro x s hi free
  have forked := ha x s hi free
  rw [pack_bit, show put (put s k [p x]) i (pack x) = put s k [p x] by
    rw [← hi,put_comm (Nat.ne_of_lt lt),put_self]] at forked
  have pop : Runs D (.pop k) (put s k [p x]) s 1 := by
    refine Runs.pop.after ?_
    rw [put_same,put_overwrite,List.tail_cons,← free k (Nat.le_refl _),put_self]
  refine Runs.seq (m := r.eval (size x) + u.eval (size x) + 3) forked ?_
  dsimp only
  split
  · rename_i e; exact (Runs.one (by rw [put_same,e]; rfl) (pop.seq (hb x s hi free))).weaken (by omega)
  · rename_i e
    have eq := Bool.eq_false_iff.mpr e
    exact (Runs.zero (by rw [put_same,eq]; rfl) (pop.seq (hc x s hi free))).weaken (by omega)

private theorem iterate_calls {u : Nat → σ} {f : σ → σ} {n cap : Nat} {c : Cmd}
    {p : EB} (lt : i < k) (free : Free s k)
    (step : ∀ y s, s i = pack y → Free s (k+1) →
      Runs D c s (put s i (pack (f y))) (p.eval (size y)))
    (next : ∀ l, l < n → u (l+1) = f (u l))
    (bound : ∀ l, l ≤ n → size (u l) ≤ cap)
    (l m : Nat) (time : l+m = n) :
    Runs D (.whileNonempty k (.seq (.pop k) c))
      (put (put s k (pack m)) i (pack (u l))) (put s i (pack (u n)))
      (m * (p.eval cap + 3) + 1) := by
  induction m generalizing l with
  | zero =>
    have eq : put s k (pack 0) = s := by
      have e : pack (0 : Nat) = s k := (free k (by omega)).symm
      rw [e,put_self]
    rw [eq,show l = n by omega, Nat.zero_mul]
    exact .done (by rw [put_other (Nat.ne_of_gt lt),free k (by omega)])
  | succ m ih =>
    let pre := put (put s k (pack (m+1))) i (pack (u l))
    let cur := put (put s k (pack m)) i (pack (u l))
    have read : pre k = false :: pack m := by
      unfold pre
      rw [put_other (Nat.ne_of_gt lt),put_same,pack_nat,List.replicate_succ,pack_nat]
    have pop : Runs D (.pop k) pre cur 1 := by
      refine Runs.pop.after ?_
      rw [read]
      unfold pre cur
      rw [put_comm (Nat.ne_of_gt lt),put_overwrite,List.tail_cons]
    have call := step (u l) cur (put_same _ _ _)
      ((free.bump.update (Nat.lt_succ_self _) _).update (by omega) _)
    rw [← next l (by omega)] at call
    unfold cur at call
    rw [put_overwrite] at call
    have more := ih (l+1) (by omega)
    have room := p.mono (bound l (by omega))
    exact (Runs.more (by rw [read]; simp) (pop.seq call) more).weaken
      (by rw [Nat.succ_mul]; omega)

theorem iter {n : α → Nat} {s : α → Nat → σ} {step : σ → σ}
    (hn : EImplements D n) (hs : EImplements D (fun x => s x 0)) (hstep : EImplements D step)
    (small : ESmall n) (next : ∀ x i, i < n x → s x (i+1) = step (s x i))
    (bound : ∃ p : EB, ∀ x i, i ≤ n x → size (s x i) ≤ p.eval (size x)) :
    EImplements D (fun x => s x (n x)) := by
  intro i k lt
  obtain ⟨a,p,ha⟩ := fork hn hs lt
  obtain ⟨b,q,hb⟩ := hstep i (k+1) (by omega)
  obtain ⟨r,hr⟩ := small
  obtain ⟨u,hu⟩ := bound
  refine ⟨.seq a (.whileNonempty k (.seq (.pop k) b)),
    .add p (.add (.mul r (.add (q.comp u) (.fixed 3))) (.fixed 1)), ?_⟩
  intro x st hi free
  have rem := iterate_calls lt free hb (next x) (hu x) 0 (n x) (Nat.zero_add _)
  refine ((ha x st hi free).seq rem).weaken ?_
  simp only [EB.eval, EB.eval_comp]
  exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hr x)) _) _

end EImplements

theorem FP.eimplements {f : α → β} (h : FP D f) : EImplements D f := by
  intro i k lt
  obtain ⟨a,p,ha⟩ := h.implements i k lt
  exact ⟨a,EB.ofBudget p,by simpa using ha⟩

theorem EF.implements {f : α → β} (h : EF D f) : EImplements D f := by
  induction h with
  | ident => exact .ident
  | const y => exact (FP.const y).eimplements
  | pair f _ a b => exact a.pair b f.small
  | comp _ g a b => exact a.comp b g.small
  | fst => exact FP.fst.eimplements
  | snd => exact FP.snd.eimplements
  | cond _ _ _ a b c => exact a.cond b c
  | push b => exact (FP.push b).eimplements
  | head => exact FP.head.eimplements
  | tail => exact FP.tail.eimplements
  | len => exact FP.len.eimplements
  | empty => exact FP.empty.eimplements
  | ask => exact FP.ask.eimplements
  | recode u _ hi ho ih =>
    intro i k lt
    obtain ⟨a,p,ha⟩ := ih i k lt
    refine ⟨a,p,fun x s h free => ?_⟩
    have q := ha (u x) s (by rw [hi,h]) free
    unfold size at q ⊢
    rw [ho,hi] at q
    exact q
  | iter a _ _ next bound ih jh kh =>
    have hn := a.small
    simp only [size_nat] at hn
    exact ih.iter jh kh hn next bound

theorem EF.stack {X : Lang} (h : EF D X) :
    ∃ (e : Nat) (c : EB), ∀ x, Stack.run e D x (c.eval x.length) = some (X x) := by
  obtain ⟨c,p,hc⟩ := h.implements 0 1 (by decide)
  refine ⟨compile c 0, .add p (.fixed 2),fun x => ?_⟩
  have done := Low.sound 0 (hc x (input x) (by rfl) (input_free x))
  rw [put_same,pack_bit] at done
  exact done

/-- The fixed tape simulator uses t * (6 * (n + t) + 8) steps. -/
theorem EF.tape {X : Lang} (h : EF D X) :
    ∃ (p : List Classic.Instr) (c : EB),
      ∀ x, Classic.run p D x (c.eval x.length) = some (X x) := by
  obtain ⟨e,t,done⟩ := h.stack
  exact ⟨Classic.StackSimulation.compile (Stack.program e),
    .mul t (.add (.mul (.fixed 6) (.add .arg t)) (.fixed 8)),
    fun x => Classic.StackSimulation.run_compile e D x _ _ (done x)⟩

end Robust.Low
