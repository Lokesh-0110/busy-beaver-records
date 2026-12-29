import Robust.MarkCode
import Robust.BlockCodeSize

/-!
# Compositional word compiler

A block implementing f replaces the word in a designated stack, leaving
all other stacks unchanged. Its private workspace starts at k. In the
iteration proof the bound on the orbit controls the size of each call
to the step procedure.
-/

namespace Robust.Low

def Free (s : Store) (k : Nat) := ∀ j, k ≤ j → s j = []

def Implements (D : Lang) {α β : Type} [Wire α] [Wire β] (f : α → β) : Prop :=
  ∀ i k, i < k → ∃ (c : Cmd) (p : Budget), ∀ (x : α) (s : Store),
    s i = pack x → Free s k → Runs D c s (put s i (pack (f x))) (p.eval (size x))

variable {α β γ σ : Type} [Wire α] [Wire β] [Wire γ] [Wire σ] {D : Lang}
  {i k : Nat} {s : Store} {w : Word}

theorem Free.bump (h : Free s k) : Free s (k+1) := fun j le => h j (by omega)

theorem Free.update (h : Free s k) (lt : i < k) (w : Word) : Free (put s i w) k := by
  intro j le
  rw [put_other (by omega : j ≠ i), h j le]

namespace Implements

theorem ident : Implements D (fun x : α => x) := by
  intro i k lt
  refine ⟨.skip,.fixed 0,fun x s hi _ => ?_⟩
  rw [← hi,put_self]
  exact .skip

theorem comp {f : β → γ} {g : α → β} (hf : Implements D f) (hg : Implements D g)
    (sm : Small (fun x => size (g x))) : Implements D (fun x => f (g x)) := by
  intro i k lt
  obtain ⟨a,p,ha⟩ := hf i k lt
  obtain ⟨b,q,hb⟩ := hg i k lt
  obtain ⟨r,hr⟩ := sm
  refine ⟨.seq b a,.add q (p.comp r), ?_⟩
  intro x s hi free
  have last := ha (g x) _ (put_same s i _) (free.update lt _)
  rw [put_overwrite] at last
  exact ((hb x s hi free).seq last).weaken (by
    rw [Budget.eval,Budget.eval_comp]
    exact Nat.add_le_add_left (p.mono (hr x)) _)

theorem fork {f : α → β} {g : α → γ} (hf : Implements D f) (hg : Implements D g)
    (lt : i < k) :
    ∃ (c : Cmd) (p : Budget), ∀ x s, s i = pack x → Free s k →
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

theorem pair {f : α → β} {g : α → γ} (hf : Implements D f) (hg : Implements D g)
    (sm : Small (fun x => size (f x))) : Implements D (fun x => (f x, g x)) := by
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
  simp only [Budget.eval]
  omega

theorem cond {p : α → Bool} {f g : α → β} (hp : Implements D p) (hf : Implements D f)
    (hg : Implements D g) : Implements D (fun x => if p x then f x else g x) := by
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
    {p : Budget} (lt : i < k) (free : Free s k)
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
    (hn : Implements D n) (hs : Implements D (fun x => s x 0)) (hstep : Implements D step)
    (small : Small n) (next : ∀ x i, i < n x → s x (i+1) = step (s x i))
    (bound : ∃ p : Budget, ∀ x i, i ≤ n x → size (s x i) ≤ p.eval (size x)) :
    Implements D (fun x => s x (n x)) := by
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
  simp only [Budget.eval, Budget.eval_comp]
  exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hr x)) _) _

end Implements

theorem FP.implements {f : α → β} (h : FP D f) : Implements D f := by
  induction h with
  | ident => exact .ident
  | const y =>
    intro i k lt
    exact ⟨setConst i (pack y), .add (.add (.mul (.fixed 3) .arg) (.fixed 1)) (.fixed (size y)),
      fun x s hi _ => run_const hi _⟩
  | pair f _ a b => exact a.pair b f.small
  | comp _ g a b => exact a.comp b g.small
  | fst =>
    intro i k lt
    refine ⟨selectLeft i k (k+1), .add (.mul (.fixed 16) .arg) (.fixed 10), ?_⟩
    rintro ⟨w,z⟩ s hi free
    rw [pack_pair] at hi
    refine (run_left (Nat.ne_of_lt lt) (by omega : i ≠ k+1) (by omega : k ≠ k+1)
      hi (free k (by omega)) (free (k+1) (by omega))).weaken ?_
    simp only [Budget.eval,size_pair,size]
    rw [pack_pair,marked_length]
    omega
  | snd =>
    intro i k lt
    refine ⟨selectRight i k (k+1), .add (.mul (.fixed 12) .arg) (.fixed 9), ?_⟩
    rintro ⟨w,z⟩ s hi free
    rw [pack_pair] at hi
    refine (run_right (Nat.ne_of_lt lt) (by omega : i ≠ k+1) (by omega : k ≠ k+1)
      hi (free k (by omega)) (free (k+1) (by omega))).weaken ?_
    simp only [Budget.eval,size_pair,size]
    rw [pack_pair,marked_length]
    omega
  | cond _ _ _ a b c => exact a.cond b c
  | push b =>
    intro i k lt
    refine ⟨.push i b,.fixed 1,fun x s hi _ => ?_⟩
    exact Runs.push.after (by rw [hi]; rfl)
  | head =>
    intro i k lt
    exact ⟨top i,.add (.mul (.fixed 3) .arg) (.fixed 4),fun x s hi _ => run_top hi⟩
  | tail =>
    intro i k lt
    refine ⟨.pop i,.fixed 1,fun x s hi _ => ?_⟩
    exact Runs.pop.after (by rw [hi]; rfl)
  | len =>
    intro i k lt
    exact ⟨count i k,.add (.mul (.fixed 14) .arg) (.fixed 2),
      fun x s hi free => run_count (Nat.ne_of_lt lt) hi (free _ (Nat.le_refl _))⟩
  | empty =>
    intro i k lt
    exact ⟨testEmpty i,.add (.mul (.fixed 3) .arg) (.fixed 4),fun x s hi _ => run_isEmpty hi⟩
  | ask =>
    intro i k lt
    exact ⟨Low.ask i,.add (.mul (.fixed 3) .arg) (.fixed 8),fun x s hi _ => run_ask hi⟩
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

end Robust.Low
