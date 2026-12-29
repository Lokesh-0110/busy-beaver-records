/-
The final category test adapts Bjørn Kjos-Hanssen's tt-auto
(RequestProject/TT/Rigidity.lean, Apache-2.0). See LICENSE and NOTICE.
Here the guesses initially cover only generic inputs. New guesses on
the whole cocone are obtained by reading bits on smaller open sets.
-/
module

public import Cocones.Compare

/-!
# Selecting representatives on the whole cocone

A row comparison supplies a Borel real-valued map of a parameter and a
generic list. For each allowed parameter, its values on a residual set of
lists in a fixed open set lie in a single, hence countable, Turing degree.
A smaller basic open set determines a single value generically. Reading
its bits on each basic open set gives a countable family of candidates,
whose degrees can be tested without any regularity of the isomorphism.
-/

public section

open Filter Topology TopologicalSpace OAI.TuringRigidity TT
open TT.Rigidity (Rows move continuous_move small measurable_small hit localize)
open scoped TT.Rigidity

namespace Cocones

namespace Selection

variable {M : Oracle × Rows → Oracle} {V : Set Rows}

/-- A bit is set when failures to have that bit set form a meagre section. -/
private noncomputable def readBox (M : Oracle × Rows → Oracle) (W : Set Rows)
    (X : Oracle) : Oracle := by
  classical
  exact fun i => decide (X ∈ small {z | M z i ≠ true} W)

private theorem measurable_readBox (hm : Measurable M) {W : Set Rows} (hw : IsOpen W) :
    Measurable (readBox M W) := by
  apply Measurable.of_eval
  intro i
  have hs : MeasurableSet {z | M z i ≠ true} :=
    (measurableSet_eq_fun ((measurable_pi_apply i).comp hm) measurable_const).compl
  have hb := measurable_small hs W hw
  apply measurable_to_countable'
  intro b
  cases b with
  | false =>
    convert hb.compl using 1
    ext X
    simp [readBox]
  | true =>
    convert hb using 1
    ext X
    simp [readBox]

private theorem readBox_eq {X Y : Oracle} {W : Set Rows} (hw : IsOpen W) (hne : W.Nonempty)
    (hg : ∀ᶠ u in residual Rows, u ∈ W → M (X, u) = Y) :
    readBox M W X = Y := by
  classical
  funext i
  have he : X ∈ small {z | M z i ≠ true} W ↔ Y i = true := by
    constructor
    · intro hs
      obtain ⟨u, hu, h₁, h₂⟩ := hit (hg.and hs) hw hne
      by_contra h
      exact h₂ hu (show M (X, u) i ≠ true by rw [h₁ hu]; exact h)
    · intro hb
      change ∀ᶠ u in residual Rows, u ∈ W → ¬ M (X, u) i ≠ true
      filter_upwards [hg] with u hu hw'
      rw [hu hw', hb]
      simp
  apply Bool.eq_iff_iff.mpr
  simpa only [readBox, decide_eq_true_eq] using he

/-- A residual degree is realised by a generically constant value on some
smaller box. No uniform choice of that box is required. -/
private theorem readBox_exists (hm : Measurable M) (hv : IsOpen V) (hne : V.Nonempty)
    {X Z : Oracle}
    (hg : ∀ᶠ u in residual Rows, u ∈ V → degree (M (X, u)) = degree Z) :
    ∃ W : countableBasis Rows, degree (readBox M W.val X) = degree Z := by
  have hex : ∃ Y ∈ {A : Oracle | Reduces A Z},
      ¬ ∀ᶠ u in residual Rows, u ∈ V → M (X, u) ≠ Y := by
    by_contra hn
    have hall : ∀ᶠ u in residual Rows, ∀ Y ∈ {A : Oracle | Reduces A Z},
        u ∈ V → M (X, u) ≠ Y :=
      (eventually_countable_ball (countable_reduces Z)).mpr
        (fun Y hy => by_contra fun h => hn ⟨Y, hy, h⟩)
    obtain ⟨u, hu, h₁, h₂⟩ := hit (hg.and hall) hv hne
    exact h₂ (M (X, u)) (show degree (M (X, u)) ≤ degree Z from (h₁ hu).le) hu rfl
  obtain ⟨Y, _, hy⟩ := hex
  have hf : MeasurableSet {u : Rows | M (X, u) = Y} :=
    measurableSet_eq_fun (hm.comp measurable_prodMk_left) measurable_const
  obtain ⟨U, ho, ⟨u, hu⟩, sub, hc⟩ := localize hf.baireMeasurableSet hv hy
  obtain ⟨W, hw, _, hsub⟩ := (isBasis_countableBasis Rows).exists_subset_of_mem_open hu ho
  obtain ⟨v, hv', hd, he⟩ := hit (hg.and hc) ho ⟨u, hu⟩
  refine ⟨⟨W, hw⟩, ?_⟩
  have eq := readBox_eq (M := M) (X := X) (Y := Y)
    (isOpen_of_mem_countableBasis hw) (nonempty_of_mem_countableBasis hw)
    (hc.mono fun _ h hh => h (hsub hh))
  change degree (readBox M W X) = degree Z
  rw [eq, ← show M (X, v) = Y from he hv']
  exact hd (sub hv')

/-- Select by testing the candidate's degree on the original open set. -/
theorem select_degree (hm : Measurable M) (hv : IsOpen V) (hne : V.Nonempty)
    {P : Oracle → Prop} {p : Oracle → Oracle}
    (hg : ∀ X, P X → ∀ᶠ u in residual Rows, u ∈ V → degree (M (X, u)) = degree (p X)) :
    ∃ f : Oracle → Oracle, Measurable f ∧ ∀ X, P X → degree (f X) = degree (p X) := by
  let candidates := fun W : countableBasis Rows => readBox M W.val
  have hc : ∀ W, Measurable (candidates W) :=
    fun W => measurable_readBox hm (isOpen_of_mem_countableBasis W.property)
  let test := fun X Y : Oracle =>
    ∀ᶠ u in residual Rows, u ∈ V → degree (M (X, u)) = degree Y
  have ht (W : countableBasis Rows) : MeasurableSet {X | test X (candidates W X)} := by
    let S : Set (Oracle × Rows) := {z | degree (M z) ≠ degree (candidates W z.1)}
    have hs : MeasurableSet S := (mEq hm ((hc W).comp measurable_fst)).compl
    have eq : {X | test X (candidates W X)} = small S V := by
      ext X
      simp only [small, S, test, Set.mem_ofPred_eq, ne_eq, not_not]
    rw [eq]
    exact measurable_small hs V hv
  obtain ⟨u, hu⟩ := hne
  obtain ⟨W, hw, _, _⟩ := (isBasis_countableBasis Rows).exists_subset_of_mem_open hu hv
  let : Nonempty (countableBasis Rows) := ⟨⟨W, hw⟩⟩
  obtain ⟨f, hf, hs⟩ := select candidates test hc ht
  refine ⟨f, hf, fun X hx => ?_⟩
  obtain ⟨B, hb⟩ := readBox_exists hm hv ⟨_, hu⟩ (hg X hx)
  have hf' : test X (f X) := hs X ⟨B, (hg X hx).mono fun _ h hmem => (h hmem).trans hb.symm⟩
  obtain ⟨v, hv', h₁, h₂⟩ := hit (hf'.and (hg X hx)) hv ⟨_, hu⟩
  exact (h₁ hv').symm.trans (h₂ hv')

end Selection

/-- A countable Borel candidate cover on generic inputs gives a single
Borel representative correct on every surviving input. -/
theorem Covers.lift {a b : Deletion} {e : kept a ≃o kept b} {g : Family}
    (h : Covers e g) (ha : (⊥ : Degree) ∈ kept a) : Lift e := by
  choose p hp using fun X => degree_surjective (act e (degree X))
  obtain ⟨F, hf, j, V, hv, hne, good⟩ :=
    compare_all ha h (p := p) (fun X _ => hp X)
  obtain ⟨m, hm, hs⟩ := selector
  let A := fun z : Oracle × Rows => F z.2 j
  let B := fun z : Oracle × Rows => F (move j z.1 z.2) j
  have ma : Measurable A := (measurable_pi_apply j).comp (hf.comp measurable_snd)
  have mb : Measurable B := (measurable_pi_apply j).comp (hf.comp (continuous_move j).measurable)
  let M := fun z => m (ojoin (A z).1 (B z).1, ojoin (A z).2 (B z).2)
  have mm : Measurable M := hm.comp ((mJoin ma.fst mb.fst).prodMk (mJoin ma.snd mb.snd))
  have hg : ∀ X, degree X ∈ kept a →
      ∀ᶠ u in residual Rows, u ∈ V → degree (M (X, u)) = degree (p X) := by
    intro X hx
    filter_upwards [good X hx] with u hu hmem
    exact hs _ _ _ (hu hmem)
  obtain ⟨f, hm', h'⟩ := Selection.select_degree mm hv hne (P := fun X => degree X ∈ kept a) hg
  refine ⟨f, hm', fun X hx => ?_⟩
  rw [h' X hx, hp X, act_eq e hx]

end Cocones
