module
public import Elementary.StackIter
public import Elementary.StackIO

/-! # Virtual oracles

Queries in a substituted program can originate deep inside a nested loop.
An available oracle must answer every realizable query in every extension of
the current stack context. Composition of extensions handles nested calls.
-/
@[expose] public section
open OAI.TuringRigidity
namespace Elementary.Stack
variable {α β γ : Type} {c : Frame α} {d : Frame β} {e : Frame γ}
    {s : β → α} {t : γ → β} {Y : α → Oracle}

/-- An extension of a frame preserves the actual oracle and access to all
previously realizable scalar expressions. -/
structure Extension (c : Frame α) (d : Frame β) (s : β → α) : Prop where
  oracle : ∀ z, c.oracle (s z) = d.oracle z
  lift : ∀ {f : α → ℕ}, R c f → R d (fun z => f (s z))

theorem Extension.refl (c : Frame α) : Extension c c id :=
  ⟨fun _ => rfl,fun h => h⟩

theorem Extension.trans (a : Extension c d s) (b : Extension d e t) :
    Extension c e (s ∘ t) :=
  ⟨fun z => (a.oracle (t z)).trans (b.oracle z),fun h => b.lift (a.lift h)⟩

theorem Extension.loop (c : Frame α) (n : α → ℕ) (v : α → ℕ → ℕ) :
    Extension c (R.body c n v) Prod.fst :=
  ⟨fun _ => rfl,fun h => h.liftBody⟩

def Available (c : Frame α) (Y : α → Oracle) : Prop :=
  ∀ {β : Type} {d : Frame β} {s : β → α}, Extension c d s →
    ∀ {j : β → ℕ}, R d j → R d (fun z => (Y (s z) (j z)).toNat)

theorem Available.ask (h : Available c Y) {i : α → ℕ} (hi : R c i) :
    R c (fun z => (Y z (i z)).toNat) := h (Extension.refl c) hi

theorem Available.lift (h : Available c Y) (a : Extension c d s) :
    Available d (fun z => Y (s z)) :=
  by
    intro γ e t b j hj
    exact h (a.trans b) hj

theorem Available.actual (c : Frame α) : Available c c.oracle := by
  intro β d s a j hj
  obtain ⟨t,P,hp⟩ := hj
  refine ⟨.add (.add t (t.subst queryCost)) (.num 1),P.seq queryFlow,fun z => ?_⟩
  obtain ⟨ht,hP⟩ := hp z
  dsimp only
  rw [a.oracle z]
  simp only [Clock.val,Clock.val_subst]
  have hq := queryCost.mono ht
  refine ⟨(Bool.toNat_le _).trans (by omega),fun r => ?_⟩
  exact ((hP r).seq (run_query _ _ _ _)).mono (by omega)
end Elementary.Stack
