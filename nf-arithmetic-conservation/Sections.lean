import Shift

/-!
A restricted ultraproduct of towers. A section may use finitely many coordinates
of the placement, uniformly in the tower. This restriction survives taking
witnesses by choice, and permits transport of every section to every type.
-/
open Filter
noncomputable section
namespace NFTransfer
abbrev Seq := ℤ → ℕ
def near : Filter (Seq × Seq) where
  sets := {P | ∃ I : Finset ℤ, ∀ s t : Seq, (∀ k ∈ I, s k = t k) → (s,t) ∈ P}
  univ_sets := ⟨∅, fun _ _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨I, h⟩ g
    exact ⟨I, fun s t e => g (h s t e)⟩
  inter_sets := by
    rintro _ _ ⟨I,h⟩ ⟨L,g⟩
    exact ⟨I ∪ L, fun s t e => ⟨h s t fun k hk => e k (Finset.mem_union_left L hk),
      g s t fun k hk => e k (Finset.mem_union_right I hk)⟩⟩

theorem atCoord (k : ℤ) : ∀ᶠ p in near, p.1 k = p.2 k :=
  ⟨{k}, fun _ _ e => e k (Finset.mem_singleton_self _)⟩

variable {J : Type}
abbrev Site (J : Type) := Seq × J
abbrev rot (k : ℤ) (z : Site J) : Site J := (fun i => z.1 (i+k),z.2)
@[simp] theorem rot_zero (z : Site J) : rot 0 z = z := by simp [rot]
@[simp] theorem rot_rot (k m : ℤ) (z : Site J) :
    rot k (rot m z) = rot (k+m) z := by simp [rot, add_assoc]

def Local {B : J → Type} (f : (z : Site J) → B z.2) : Prop :=
  ∀ᶠ p in near, ∀ j, f (p.1,j) = f (p.2,j)

theorem Local.rotated {B : J → Type} {f : (z : Site J) → B z.2} (h : Local (B:=B) f) (k : ℤ) :
    Local (B:=B) (fun z => f (rot k z)) := by
  obtain ⟨I,hI⟩ := h
  exact ⟨I.image (· + k), fun s t e => hI (fun i => s (i+k)) (fun i => t (i+k))
    fun i hi => e _ (Finset.mem_image_of_mem _ hi)⟩

def shifts : Ultrafilter Seq := Classical.choose exists_shift_ultrafilter
def plane (u : Ultrafilter J) : Ultrafilter (Site J) :=
  shifts.bind fun s => u.map fun j => (s,j)

theorem increasing (u : Ultrafilter J) {i k : ℤ} (h : i < k) :
    ∀ᶠ z : Site J in plane u, z.1 i < z.1 k := by
  change ∀ᶠ s : Seq in shifts, ∀ᶠ _ : J in u, s i < s k
  exact ((Classical.choose_spec exists_shift_ultrafilter).1 i k h).mono
    fun _ hs => Eventually.of_forall fun _ => hs

def Test (P : Site J → Prop) : Prop := ∀ᶠ p in near, ∀ j, P (p.1,j) ↔ P (p.2,j)
theorem Test.rotated {P : Site J → Prop} (h : Test P) (k : ℤ) :
    Test (fun z => P (rot k z)) := by
  obtain ⟨I,hI⟩ := h
  exact ⟨I.image (· + k), fun s t e => hI (fun i => s (i+k)) (fun i => t (i+k))
    fun i hi => e _ (Finset.mem_image_of_mem _ hi)⟩

theorem turn (u : Ultrafilter J) {P : Site J → Prop} (h : Test P) :
    (∀ᶠ z in plane u, P z) ↔ ∀ᶠ z in plane u, P (rot 1 z) := by
  obtain ⟨I,hI⟩ := h
  exact (Classical.choose_spec exists_shift_ultrafilter).2 (fun s => ∀ᶠ j in u, P (s,j))
    ⟨I, fun s t e => eventually_congr (Eventually.of_forall (hI s t e))⟩

theorem transport (u : Ultrafilter J) {P : Site J → Prop} (h : Test P) (k : ℤ) :
    (∀ᶠ z in plane u, P z) ↔ ∀ᶠ z in plane u, P (rot k z) := by
  have step (m : ℤ) : (∀ᶠ z in plane u, P (rot m z)) ↔
      ∀ᶠ z in plane u, P (rot (m+1) z) := by
    simpa only [rot_rot] using turn u (h.rotated m)
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih => exact ih.trans (step _)
  | pred n ih =>
    apply ih.trans
    simpa using (step (-(n:ℤ)-1)).symm

structure System where
  J : Type
  u : Ultrafilter J
  W : J → Type
  default : ∀ j, W j
  O : ∀ j, ℕ → W j → Prop
  R : ∀ j, ℕ → ℕ → W j → W j → Prop

namespace System
variable (D : System)
abbrev Z := Site D.J
abbrev X (z : D.Z) := D.W z.2
abbrev U := plane D.u
abbrev ob (i : ℤ) (z : D.Z) := D.O z.2 (z.1 i)
abbrev rel (i : ℤ) (z : D.Z) := D.R z.2 (z.1 i) (z.1 (i+1))
abbrev Sec := (z : D.Z) → D.X z

structure Raw where
  f : D.Sec
  loc : Local (B:=D.W) f
  ok : ∀ᶠ z in D.U, D.ob 0 z (f z)

def same : Setoid D.Raw where
  r x y := ∀ᶠ z in D.U, x.f z = y.f z
  iseqv := ⟨fun _ => Eventually.of_forall fun _ => rfl,
    fun h => h.mono fun _ e => e.symm, fun h g => (h.and g).mono fun _ e => e.1.trans e.2⟩

def Obj := Quotient D.same
def val (x : D.Obj) (i : ℤ) (z : D.Z) : D.X z := (Quotient.out (s:=D.same) x).f (rot i z)
theorem loc (x : D.Obj) (i : ℤ) : Local (B:=D.W) (D.val x i) :=
  (Quotient.out (s:=D.same) x).loc.rotated i

theorem ok (x : D.Obj) (i : ℤ) : ∀ᶠ z in D.U, D.ob i z (D.val x i z) := by
  let r := Quotient.out (s:=D.same) x
  have ht : Test (fun z => D.ob 0 z (r.f z)) := by
    unfold Test
    filter_upwards [atCoord 0, r.loc] with p e q j
    simp only [ob, e, q j]
  simpa only [ob,rot,zero_add] using! (transport D.u ht i).mp r.ok

theorem eq (x y : D.Obj) (i : ℤ) :
    (∀ᶠ z in D.U, D.val x i z = D.val y i z) ↔ x = y := by
  let r := Quotient.out (s:=D.same) x
  let t := Quotient.out (s:=D.same) y
  have ht : Test (fun z => r.f z = t.f z) := by
    unfold Test
    filter_upwards [r.loc, t.loc] with p a b j
    rw [a j, b j]
  refine (transport D.u ht i).symm.trans ⟨fun h => ?_, ?_⟩
  · exact (Quotient.out_eq x).symm.trans ((Quotient.sound (s:=D.same) h).trans (Quotient.out_eq y))
  · rintro rfl
    exact Eventually.of_forall fun _ => rfl

def mem (x y : D.Obj) : Prop :=
  ∀ᶠ z in D.U, D.rel 0 z (D.val x 0 z) (D.val y 1 z)

theorem mem_iff (x y : D.Obj) (i : ℤ) :
    (∀ᶠ z in D.U, D.rel i z (D.val x i z) (D.val y (i+1) z)) ↔ D.mem x y := by
  have ht : Test (fun z => D.rel 0 z (D.val x 0 z) (D.val y 1 z)) := by
    unfold Test
    filter_upwards [atCoord 0, atCoord (0+1), D.loc x 0, D.loc y 1] with p a b c d j
    simp only [rel, a,b,c j,d j]
  unfold mem
  refine Iff.trans ?_ (transport D.u ht i).symm
  apply eventually_congr
  apply Eventually.of_forall
  intro z
  have tr (v : D.Obj) (m : ℤ) : D.val v m (rot i z) = D.val v (m+i) z := by
    exact congrArg (β:=D.W z.2) (fun s : Seq => (Quotient.out (s:=D.same) v).f (s,z.2))
      (funext fun k => congrArg z.1 (add_assoc k m i))
  rw [tr x 0,tr y 1,zero_add,add_comm (1:ℤ) i]
  simp only [rel,rot,zero_add,show (0:ℤ)+1=1 from rfl,add_comm (1:ℤ) i]

theorem realize (i : ℤ) (f : D.Sec) (hf : Local (B:=D.W) f)
    (okf : ∀ᶠ z in D.U, D.ob i z (f z)) :
    ∃ x : D.Obj, ∀ᶠ z in D.U, D.val x i z = f z := by
  have ht : Test (fun z => D.ob i z (f z)) := by
    unfold Test
    filter_upwards [atCoord i,hf] with p a b j
    simp only [ob,a,b j]
  let r : D.Raw := ⟨_,hf.rotated (-i), by
    simpa only [ob,rot,add_neg_cancel] using (transport D.u ht (-i)).mp okf⟩
  let x : D.Obj := Quotient.mk D.same r
  refine ⟨x, ?_⟩
  have e : ∀ᶠ z in D.U, (Quotient.out (s:=D.same) x).f z = r.f z :=
    Quotient.exact (s:=D.same) (Quotient.out_eq x)
  have lt : Test (fun z => (Quotient.out (s:=D.same) x).f z = r.f z) := by
    unfold Test
    filter_upwards [(Quotient.out (s:=D.same) x).loc,r.loc] with p a b j
    rw [a j,b j]
  have h := (transport D.u lt i).mp e
  change ∀ᶠ z in D.U, (Quotient.out (s:=D.same) x).f (rot i z) = f z
  exact h.mono fun z he => he.trans (show f (rot (-i) (rot i z)) = f z from
    congrArg (β:=D.W z.2) (fun s : Seq => f (s,z.2)) (funext fun k => congrArg z.1 (show k + -i + i = k by omega)))

theorem witness (i : ℤ) (P : (z : D.Z) → D.X z → Prop)
    (hP : Local (B:=fun j => D.W j → Prop) P)
    (h : ∀ᶠ z in D.U, ∃ x, D.ob i z x ∧ P z x) :
    ∃ x : D.Obj, ∀ᶠ z in D.U, P z (D.val x i z) := by
  classical
  let F (j : D.J) (l : ℕ) (Q : D.W j → Prop) : D.W j :=
    @Classical.epsilon _ ⟨D.default j⟩ (fun x => D.O j l x ∧ Q x)
  let f : D.Sec := fun z => F z.2 (z.1 i) (P z)
  have hf : Local (B:=D.W) f := by
    unfold Local
    filter_upwards [atCoord i,hP] with p a b j
    exact congrArg₂ (F j) a (b j)
  have ef : ∀ᶠ z in D.U, D.ob i z (f z) ∧ P z (f z) := by
    apply h.mono
    intro z hz
    let : Nonempty (D.W z.2) := ⟨D.default z.2⟩
    exact Classical.epsilon_spec hz
  obtain ⟨x,hx⟩ := D.realize i f hf (ef.mono fun _ t => t.1)
  exact ⟨x,(hx.and ef).mono fun z e => by rw [e.1]; exact e.2.2⟩

theorem testing (i : ℤ) (P : (z : D.Z) → D.X z → Prop)
    (hP : Local (B:=fun j => D.W j → Prop) P) :
    (∀ᶠ z in D.U, ∀ x, D.ob i z x → P z x) ↔
      ∀ x : D.Obj, ∀ᶠ z in D.U, P z (D.val x i z) := by
  constructor
  · intro h x
    exact (h.and (D.ok x i)).mono fun _ e => e.1 _ e.2
  intro h
  by_contra hbad
  have hh := Ultrafilter.eventually_not.mpr hbad
  simp only [not_forall, exists_prop] at hh
  obtain ⟨x,hx⟩ := D.witness i (fun z x => ¬ P z x) (by
    unfold Local
    filter_upwards [hP] with p a j
    simp only [a j]) hh
  exact (Ultrafilter.eventually_not.mp hx) (h x)

end System
end NFTransfer
