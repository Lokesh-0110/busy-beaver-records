import Numerals
import Frege
import ArithLos

/-!
# Addition and multiplication in the collapsed model

A graph in the target gives a parameter at level 5. Its values at each
site can be tested on the Frege numerals at level 2. Local sections
transfer the universal recursion step to a single set of sites on which
it holds for every input. Induction then takes place inside each host.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
open Filter
noncomputable section
namespace NFTransfer.Calib

variable {V : Type} [Nonempty V] {M : NFUCut.Model V} [Fact M.Infinity]
    {B : Bundle} (C : Calib M B)

/-- The value of graph G on two numbers at one site. -/
private def graphTest (G : B.V) (z : B.D.Z) (m n : M.Num) : Prop :=
  (B.T z.2).FregeGraphAt (B.L z 5) (B.L z 4) (B.L z 3) (B.L z 2) (B.L z 1) (B.L z 0)
    (B.v z 5 G) (C.num z.2 m) (C.num z.2 n)

private theorem graphTest_local (G : B.V) :
    Local (B := fun _ : B.J => M.Num → M.Num → Prop) (C.graphTest G) := by
  unfold Local
  filter_upwards [atCoord 0, atCoord 1, atCoord 2, atCoord 3, atCoord 4, atCoord 5,
    B.D.loc G 5] with p e0 e1 e2 e3 e4 e5 eg j
  funext m n
  simp only [graphTest, Bundle.L, Bundle.v, e0, e1, e2, e3, e4, e5, eg j]

variable [Fact B.N.Infinity]

private theorem graphTest_iff {G : B.V} {F : B.N.Num → B.N.Num}
    (hG : B.N.IsGraphOf G F) (m n : LS B.J M.Num) :
    (∀ᶠ z in B.D.U, C.graphTest G z (m.val z) (n.val z)) ↔ C.L n = F (C.L m) := by
  have h : B.N.mem (B.N.op (C.L m).1 (C.L n).1) G ↔ C.L n = F (C.L m) := by
    exact ⟨fun h => Subtype.ext (B.N.graph_val hG h), fun h => by
      rw [h]; exact B.N.graph_app hG _⟩
  rw [B.op_eq] at h
  refine Iff.trans ?_ h
  refine Iff.trans ?_ (B.mem 4 _ _)
  apply eventually_congr
  filter_upwards [B.lt 3, B.lt 2, B.lt 1, C.code_at m, C.code_at n,
    B.op_at 2 (C.L m).1 (C.L n).1] with z h3 h2 h1 hm hn hop
  have hp := ((B.T z.2).flat_op h3.1 h3.2.1 h3.2.2 h2.2.1 h2.2.2).mp hop
  exact (B.T z.2).fregeGraphAt_iff h3.1 h3.2.1 h3.2.2 h2.2.1 h2.2.2 h1.2.1 h1.2.2
    hm hn hp

/-- Transfer an operation whose binary graph is definable in every host
and set-coded in the target, using its base and right successor steps. -/
private theorem binary_transfer (f : M.Num → M.Num → M.Num)
    (F : B.N.Num → B.N.Num → B.N.Num)
    (hf : ∀ j, ∃ R, Def3 (B.H j) R ∧ ∀ i k v,
      R (C.num j i) (C.num j k) v ↔ v = C.num j (f i k)) (hF : B.N.NatOp F)
    (a b : LS B.J M.Num)
    (h0 : C.L (LS.map₂ f a (LS.const 0)) = F (C.L a) (C.L (LS.const 0)))
    (hs : ∀ i : LS B.J M.Num, C.L (LS.map₂ f a i) = F (C.L a) (C.L i) →
      C.L (LS.map₂ f a (LS.map M.nsucc i)) = F (C.L a) (C.L (LS.map M.nsucc i))) :
    C.L (LS.map₂ f a b) = F (C.L a) (C.L b) := by
  obtain ⟨G, hG⟩ := B.N.natFn_op₂ hF (B.N.natFn_const (C.L a)) B.N.natFn_id
  let P : B.D.Z → M.Num → Prop := fun z i => C.graphTest G z i (f (a.val z) i)
  have test (i : LS B.J M.Num) : (∀ᶠ z in B.D.U, P z (i.val z)) ↔
      C.L (LS.map₂ f a i) = F (C.L a) (C.L i) :=
    C.graphTest_iff hG i (LS.map₂ f a i)
  have step : ∀ᶠ z in B.D.U, ∀ i, P z i → P z (M.nsucc i) := by
    refine (LS.testing B.u (fun z i => P z i → P z (M.nsucc i)) ?_).mp ?_
    · unfold Local
      filter_upwards [C.graphTest_local G, a.property] with p hg ha j
      funext i
      simp only [P, hg j, ha j]
    · intro i
      rw [Ultrafilter.eventually_imp]
      exact fun h => (test (LS.map M.nsucc i)).mpr (hs i ((test i).mp h))
  apply (test b).mp
  filter_upwards [(test (LS.const 0)).mpr h0, step] with z hz hstep
  obtain ⟨R, hR, hr⟩ := hf z.2
  have hd : Def2 (B.H z.2) (R (C.num z.2 (a.val z))) := by hdef
  refine (B.T z.2).frege_graph_ind (C.ar z.2) (B.L z 5) (B.L z 4) (B.L z 3)
    (B.L z 2) (B.L z 1) (B.L z 0) (B.v z 5 G) (f (a.val z)) hd
    (hr (a.val z)) hz ?_ (b.val z)
  intro i hi
  have hnext := hstep i hi
  rw [M.nsucc_eq_add_one] at hnext
  exact hnext

theorem add (a b : LS B.J M.Num) : C.L (LS.map₂ (· + ·) a b) = C.L a + C.L b := by
  refine C.binary_transfer (· + ·) (· + ·) (fun j => (C.ar j).add) B.N.addN_natOp a b ?_ ?_
  · have h : LS.map₂ (· + ·) a (LS.const 0) = a :=
      Subtype.ext (funext fun z => add_zero (a.val z))
    rw [h, C.zero, add_zero]
  · intro i hi
    have h : LS.map₂ (· + ·) a (LS.map M.nsucc i) = LS.map M.nsucc (LS.map₂ (· + ·) a i) :=
      Subtype.ext (funext fun z => M.addN_succ (a.val z) (i.val z))
    rw [h, C.succ, C.succ, hi]
    exact (B.N.addN_succ (C.L a) (C.L i)).symm

theorem mul (a b : LS B.J M.Num) : C.L (LS.map₂ (· * ·) a b) = C.L a * C.L b := by
  refine C.binary_transfer (· * ·) (· * ·) (fun j => (C.ar j).mul) B.N.mulN_natOp a b ?_ ?_
  · have h : LS.map₂ (· * ·) a (LS.const 0) = LS.const (0 : M.Num) :=
      Subtype.ext (funext fun z => mul_zero (a.val z))
    rw [h, C.zero, mul_zero]
  · intro i hi
    have h : LS.map₂ (· * ·) a (LS.map M.nsucc i) = LS.map₂ (· + ·) (LS.map₂ (· * ·) a i) a :=
      Subtype.ext (funext fun z => M.mulN_succ (a.val z) (i.val z))
    rw [h, C.add, C.succ, hi]
    exact (B.N.mulN_succ (C.L a) (C.L i)).symm

end NFTransfer.Calib
