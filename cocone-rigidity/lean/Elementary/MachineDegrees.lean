module
public import Elementary.Rigidity
public import Elementary.StackReverse
public import Elementary.IterateClock

/-! # The elementary-time Turing degrees defined by oracle machines

The clock constrains the run only on the given oracle. In particular
we do not require a reduction to halt on any other oracle. The two
simulations identify this relation with the elementary program relation
and give an order isomorphism acting as the identity on representatives.
-/
@[expose] public section
open OAI.TuringRigidity
namespace Elementary

/-- One deterministic machine and one elementary clock for every input word. -/
def StackRed (A B : Oracle) : Prop :=
  ∃ (q : ℕ) (M : Stack.Machine q) (c : Clock), M.Decides c A B

theorem StackRed.toERed {A B : Oracle} (h : StackRed A B) : ERed A B := by
  obtain ⟨_,M,c,hm⟩ := h
  exact M.elementary c hm

theorem stackRed_iff {A B : Oracle} : StackRed A B ↔ ERed A B := by
  refine ⟨StackRed.toERed, ?_⟩
  rintro ⟨f,hf,rfl⟩
  obtain ⟨q,M,c,hc⟩ := Stack.realize hf
  exact ⟨q,M,c,hc B⟩

theorem StackRed.refl (A : Oracle) : StackRed A A :=
  stackRed_iff.mpr (ERed.refl A)

theorem StackRed.trans {A B C : Oracle} (h : StackRed A B) (k : StackRed B C) : StackRed A C :=
  stackRed_iff.mpr (h.toERed.trans k.toERed)

instance : IsPreorder Oracle StackRed where
  refl := StackRed.refl
  trans _ _ _ := StackRed.trans

/-- All binary languages, identified by mutual clocked oracle reducibility. -/
def StackDegree := Antisymmetrization Oracle StackRed
instance : PartialOrder StackDegree :=
  @instPartialOrderAntisymmetrization Oracle
    { le := StackRed
      lt A B := StackRed A B ∧ ¬ StackRed B A
      lt_iff_le_not_ge _ _ := Iff.rfl
      le_refl := StackRed.refl
      le_trans _ _ _ := StackRed.trans }

def stackDeg (A : Oracle) : StackDegree := toAntisymmetrization StackRed A

theorem stackDeg_le {A B : Oracle} : stackDeg A ≤ stackDeg B ↔ StackRed A B := Iff.rfl

/-- The order in the paper's time convention. The height and the
constant can depend on the reduction, but not on the input. -/
theorem stackDeg_le_iff (A B : Oracle) : stackDeg A ≤ stackDeg B ↔
    ∃ (q : ℕ) (M : Stack.Machine q) (k K : ℕ), 0 < K ∧ ∀ i,
      ∃ t ≤ K * (Clock.g^[k] (Stack.input i).length + 1),
        M.halt (M.run B i t).state = some (A i) := by
  rw [stackDeg_le, StackRed]
  exact exists_congr fun _ => exists_congr fun M => M.decides_iff_scaled_iterate A B

theorem stackDeg_surjective : Function.Surjective stackDeg :=
  fun d => ⟨ofAntisymmetrization StackRed d, toAntisymmetrization_ofAntisymmetrization _ d⟩

def represented : StackDegree → EDegree :=
  Quotient.lift (s := AntisymmRel.setoid Oracle StackRed) deg
    (fun _ _ h => le_antisymm (deg_le.mpr (StackRed.toERed h.1)) (deg_le.mpr (StackRed.toERed h.2)))

theorem represented_le_iff (a b : StackDegree) : represented a ≤ represented b ↔ a ≤ b := by
  obtain ⟨A,rfl⟩ := stackDeg_surjective a
  obtain ⟨B,rfl⟩ := stackDeg_surjective b
  exact stackRed_iff.symm

noncomputable def machineIso : StackDegree ≃o EDegree :=
  OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff represented represented_le_iff) (by
    intro d
    obtain ⟨A,rfl⟩ := deg_surjective d
    exact ⟨stackDeg A,rfl⟩)

theorem machineIso_apply (A : Oracle) : machineIso (stackDeg A) = deg A := rfl

/-- Every order automorphism fixes every elementary-time Turing degree. -/
theorem stack_rigidity_apply (e : StackDegree ≃o StackDegree) (d : StackDegree) : e d = d := by
  apply machineIso.injective
  have h := rigidity_apply ((machineIso.symm.trans e).trans machineIso) (machineIso d)
  simpa only [OrderIso.trans_apply, OrderIso.symm_apply_apply] using h

/-- Rigidity of the entire order, with no effectiveness or regularity
assumption on the automorphism. -/
theorem stack_rigidity (e : StackDegree ≃o StackDegree) : e = OrderIso.refl _ :=
  OrderIso.ext (funext (stack_rigidity_apply e))

end Elementary
