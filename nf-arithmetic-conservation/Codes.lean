import Frege
import Typed

/-! Representatives of local numeric sections and the transfer of zero. -/
open Filter
noncomputable section
namespace NFTransfer.Calib
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
variable {V : Type} [Nonempty V] {M : NFUCut.Model V} [Fact M.Infinity]
  {B : Bundle} (C : Calib M B)

theorem num_mem (j : B.J) (k : M.Num) : C.num j k ∈ (B.H j).om :=
  ((C.ar j).iso.onto _).mpr ⟨k,rfl⟩

abbrev Fg (z : B.D.Z) (k : M.Num) (x : B.D.X z) :=
  (B.T z.2).IsFrege (B.L z 2) (B.L z 1) (B.L z 0) (C.num z.2 k) x

theorem code_ex (a : LS B.J M.Num) :
    ∃ x : B.V, ∀ᶠ z in B.D.U, C.Fg z (a.val z) (B.v z 2 x) := by
  apply (B.ex 2 (fun z x => C.Fg z (a.val z) x) ?_).mp
  · filter_upwards [B.lt 0,B.lt 1] with z s t
    obtain ⟨x,h⟩ := (B.T z.2).frege_ex t.1 t.2.1 t.2.2 s.2.1 s.2.2 (C.num_mem z.2 (a.val z))
    exact ⟨x,h.1,h⟩
  unfold Local
  filter_upwards [atCoord 0,atCoord 1,atCoord 2,a.property] with p s t u h j
  simp only [Fg,Bundle.L,s,t,u,h j]

def code (a : LS B.J M.Num) : B.V := (C.code_ex a).choose

theorem code_at (a : LS B.J M.Num) :
    ∀ᶠ z in B.D.U, C.Fg z (a.val z) (B.v z 2 (C.code a)) :=
  (C.code_ex a).choose_spec

theorem code_iff (a : LS B.J M.Num) (x : B.V) :
    (∀ᶠ z in B.D.U, C.Fg z (a.val z) (B.v z 2 x)) ↔ x = C.code a := by
  constructor
  · intro h
    apply (B.D.eq _ _ 2).mp
    filter_upwards [h,C.code_at a,B.lt 1] with z hx ha t
    exact (B.T z.2).frege_unique t.1 t.2.1 t.2.2 hx ha
  rintro rfl
  exact C.code_at a

theorem code_eq (a b : LS B.J M.Num) : C.code a = C.code b ↔
    ∀ᶠ z in B.D.U, a.val z = b.val z := by
  rw [← C.code_iff]
  apply eventually_congr
  filter_upwards [C.code_at a,B.lt 0,B.lt 1] with z ha s t
  constructor
  · exact fun h => (C.ar z.2).iso.inj _ _ ((B.T z.2).frege_inj t.1 t.2.1 t.2.2 s.2.1 s.2.2
      (C.num_mem z.2 _) (C.num_mem z.2 _) ha h)
  intro e
  rw [← e]
  exact ha

theorem code_zero : C.code (LS.const 0) = B.N.zero := by
  apply B.ext
  intro y
  have h : (∀ᶠ z in B.D.U, B.R 1 z (B.v z 1 y) (B.v z 2 (C.code (LS.const 0)))) ↔
      ∀ᶠ z in B.D.U, ∀ x, B.O 0 z x → ¬ B.R 0 z x (B.v z 1 y) := by
    apply eventually_congr
    filter_upwards [B.lt 0,B.lt 1,C.code_at (LS.const 0),B.ok 1 y] with z s t hx hy
    simp only [Fg,LS.const,(C.ar z.2).iso.zero] at hx
    exact (B.T z.2).frege_zero t.1 t.2.1 t.2.2 s.2.1 s.2.2 hx hy
  refine (B.mem 1 y _).symm.trans (h.trans (Iff.trans ?_ B.N.mem_zero.symm))
  refine (B.all 0 (fun z x => ¬ B.R 0 z x (B.v z 1 y)) ?_).trans ?_
  · unfold Local
    filter_upwards [atCoord 0,atCoord 1,B.D.loc y 1] with p s t e j
    simp only [Bundle.R,Bundle.L,Bundle.v,Int.reduceAdd,s,t,e j]
  refine (forall_congr' fun x => Ultrafilter.eventually_not.trans (not_congr (B.mem 0 x y))).trans ?_
  exact ⟨B.N.eq_emp trivial,fun e => e.symm ▸ B.N.not_mem_emp⟩

end NFTransfer.Calib
