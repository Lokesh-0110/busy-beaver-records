import Successor

/-!
# Identifying the internal naturals

The two inductions are different. Host induction rules out extra codes,
including codes labelled by nonstandard numbers. A set of all codes in the
collapse then rules out extra naturals by the target's own induction.
-/
open Filter
noncomputable section
namespace NFTransfer.Calib
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
variable {V : Type} [Nonempty V] {M : NFUCut.Model V} [Fact M.Infinity]
  {B : Bundle} (C : Calib M B)

abbrev At (I : B.V) (z : B.D.Z) (k : M.Num) :=
  ∀ x, C.Fg z k x → B.R 2 z x (B.v z 3 I)

theorem at_iff (I : B.V) (a : LS B.J M.Num) :
    (∀ᶠ z in B.D.U, C.At I z (a.val z)) ↔ B.N.mem (C.code a) I := by
  refine Iff.trans ?_ (B.mem 2 _ _)
  apply eventually_congr
  filter_upwards [C.code_at a,B.lt 1] with z hx h
  exact ⟨fun f => f _ hx,fun e x h' =>
    ((B.T z.2).frege_unique h.1 h.2.1 h.2.2 hx h') ▸ e⟩

theorem code_nat (a : LS B.J M.Num) : B.N.mem (C.code a) B.N.nat := by
  apply B.N.mem_nat.mpr
  rintro I ⟨h0,hs⟩
  rw [← C.code_zero] at h0
  have start := (C.at_iff I _).mpr h0
  have step : ∀ᶠ z in B.D.U, ∀ k, C.At I z k → C.At I z (M.nsucc k) := by
    refine (LS.testing B.u (fun z k => C.At I z k → C.At I z (M.nsucc k)) ?_).mp ?_
    · unfold Local
      filter_upwards [atCoord 0,atCoord 1,atCoord 2,atCoord 3,B.D.loc I 3] with p s t r d e j
      simp only [At,Fg,Bundle.L,Bundle.R,Bundle.v,Int.reduceAdd,s,t,r,d,e j]
    intro b
    apply Ultrafilter.eventually_imp.mpr
    intro hb
    apply (C.at_iff I (LS.map M.nsucc b)).mpr
    rw [C.code_succ]
    exact hs _ ((C.at_iff I b).mp hb)
  apply (C.at_iff I a).mp
  filter_upwards [start,step,B.lt 0,B.lt 1] with z h0' hs' s t
  let iso := (C.ar z.2).iso
  apply (B.T z.2).frege_ind (d:=B.L z 3) (I:=B.v z 3 I) t.1 t.2.1 t.2.2 s.2.1 s.2.2
    _ _ _ (C.num_mem z.2 (a.val z))
  · simpa only [At,Fg,LS.const,iso.zero] using! h0'
  intro k x y hk hx hy hm
  obtain ⟨i,rfl⟩ := (iso.onto k).mp hk
  apply hs' i (fun x' hx' => ((B.T z.2).frege_unique t.1 t.2.1 t.2.2 hx hx') ▸ hm) y
  simpa only [Fg,M.nsucc_eq_add_one,iso.succ] using! hy

/-- There is an object in the collapse whose members are exactly the codes. -/
theorem collection :
    ∃ I : B.V, ∀ x, B.N.mem x I ↔ ∃ a : LS B.J M.Num, x = C.code a := by
  let P := fun (z : B.D.Z) (I : B.D.X z) => ∀ x, B.O 2 z x →
    (B.R 2 z x I ↔ ∃ k, C.Fg z k x)
  have h : ∀ᶠ z in B.D.U, ∃ I, B.O 3 z I ∧ P z I := by
    filter_upwards [B.lt 0,B.lt 1,B.lt 2] with z s t d
    obtain ⟨I,hi,h⟩ := (B.T z.2).frege_collection d.1 d.2.1 d.2.2 t.2.1 t.2.2 s.2.1 s.2.2
    refine ⟨I,hi,fun x hx => (h x hx).trans ?_⟩
    constructor
    · rintro ⟨k,hk,hf⟩
      obtain ⟨i,rfl⟩ := ((C.ar z.2).iso.onto k).mp hk
      exact ⟨i,hf⟩
    rintro ⟨i,hf⟩
    exact ⟨_,C.num_mem z.2 i,hf⟩
  obtain ⟨I,hI⟩ := (B.ex 3 P (by
    unfold Local
    filter_upwards [atCoord 0,atCoord 1,atCoord 2,atCoord 3] with p s t r d j
    simp only [P,Fg,Bundle.L,Bundle.R,Bundle.O,Int.reduceAdd,s,t,r,d])).mp h
  refine ⟨I,fun x => (B.mem 2 _ _).symm.trans ?_⟩
  refine Iff.trans ?_ ((LS.ex B.u (fun z k => C.Fg z k (B.v z 2 x)) ?_).trans
    (exists_congr fun a => C.code_iff a x))
  · apply eventually_congr
    filter_upwards [B.ok 2 x,hI] with z hx e
    exact e _ hx
  unfold Local
  filter_upwards [atCoord 0,atCoord 1,atCoord 2,B.D.loc x 2] with p s t r e j
  simp only [Fg,Bundle.L,Bundle.v,s,t,r,e j]

theorem of_nat {x : B.V} (hx : B.N.mem x B.N.nat) : ∃ a, x = C.code a := by
  obtain ⟨I,hI⟩ := C.collection
  refine (hI x).mp (B.N.nat_ind ((hI _).mpr ⟨_,C.code_zero.symm⟩) ?_ hx)
  intro y hy
  obtain ⟨a,rfl⟩ := (hI y).mp hy
  exact (hI _).mpr ⟨_,(C.code_succ a).symm⟩

def L (a : LS B.J M.Num) : B.N.Num := ⟨C.code a,C.code_nat a⟩

theorem surj : Function.Surjective C.L := by
  intro x
  obtain ⟨a,e⟩ := C.of_nat x.property
  exact ⟨a,Subtype.ext e.symm⟩

theorem eq_iff (a b : LS B.J M.Num) : C.L a = C.L b ↔ ∀ᶠ z in B.D.U, a.val z = b.val z :=
  Subtype.ext_iff.trans (C.code_eq a b)

include C in
theorem infinity : B.N.Infinity := by
  apply B.N.infinity_iff.mpr
  intro n hn y hy
  obtain ⟨a,rfl⟩ := C.of_nat hn
  have h : ∀ᶠ z in B.D.U, ∃ x, B.O 0 z x ∧ ¬ B.R 0 z x (B.v z 1 y) := by
    filter_upwards [B.lt 0,B.lt 1,C.code_at a,B.ok 1 y,(B.mem 1 _ _).mpr hy] with z s t hx e hm
    exact (B.T z.2).frege_fresh t.1 t.2.1 t.2.2 s.2.1 s.2.2 (C.num_mem z.2 _) hx e hm
  obtain ⟨x,hx⟩ := (B.ex 0 (fun z x => ¬ B.R 0 z x (B.v z 1 y)) (by
    unfold Local
    filter_upwards [atCoord 0,atCoord 1,B.D.loc y 1] with p s t e j
    simp only [Bundle.R,Bundle.v,Bundle.L,Int.reduceAdd,s,t,e j])).mp h
  exact ⟨x,fun m => (Ultrafilter.eventually_not.mp hx) ((B.mem 0 _ _).mpr m)⟩

theorem zero : C.L (LS.const 0) = 0 := Subtype.ext C.code_zero
theorem succ (a : LS B.J M.Num) : C.L (LS.map M.nsucc a) = B.N.nsucc (C.L a) :=
  Subtype.ext (C.code_succ a)

end NFTransfer.Calib
