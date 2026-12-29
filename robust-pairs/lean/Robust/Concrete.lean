import Robust.Main
import Robust.Stack
import Robust.Normal

/-!
# Concrete machine specialisation

A clocked program number is a pair of a machine description and an exponent.
A failed computation returns the default bit false. The diagonal simulation
distinguishes that case from insufficient time to inspect the whole clock.
-/

namespace Robust.Stack

/-- A fixed stack program with a polynomial clock. -/
def decideAt (e k : Nat) (D : Lang) (w : Word) :=
  (run e D w (clock k w)).getD false

/-- Machine-level reducibility. Neither the formula nor Fast occurs here. -/
def Poly (X D : Lang) : Prop :=
  ∃ e k, X = decideAt e k D

/-- No clock. The machine must halt and return the correct bit. -/
def Turing (X D : Lang) : Prop :=
  ∃ e, ∀ w, ∃ t, run e D w t = some (X w)

/-- Two clocked predicates recognise the two answer bits with an
unbounded unary witness. -/
def UnboundedSearch (X D : Lang) : Prop :=
  ∃ yes no : Lang, Poly yes D ∧ Poly no D ∧
    (∀ x, X x = true ↔ ∃ t, yes (encode x (List.replicate t false) 0) = true) ∧
    (∀ x, X x = false ↔ ∃ t, no (encode x (List.replicate t false) 0) = true)

/-- Compute only a capped power, even if the program index is another
input. A variable exponent is never used to launch an unbounded simulation. -/
def attempt (D : Lang) (i : Nat) (w : Word) (t : Nat) : Option Bool :=
  let p := unpair i
  let ticks := capPow (w.length + 2) p.2 (t+1)
  if ticks ≤ t then some ((run p.1 D w ticks).getD false) else none

theorem attempt_eq (D : Lang) (i : Nat) (w : Word) (t : Nat) :
    attempt D i w t = if clock (unpair i).2 w ≤ t
      then some (decideAt (unpair i).1 (unpair i).2 D w) else none := by
  simp only [attempt, capPow_eq, decideAt, clock]
  split
  · rename_i h
    rw [if_pos (by omega), Nat.min_eq_right (by omega)]
  · rw [if_neg (by omega)]

def machines : Library where
  strategy i := strategy (unpair i).1 (unpair i).2
  exponent i := (unpair i).2
  test := attempt

theorem run_eq (D : Lang) (i : Nat) :
    machines.run i D = decideAt (unpair i).1 (unpair i).2 D := by
  funext w
  exact replay _ _ _ _

theorem poly_iff {X D : Lang} : Poly X D ↔ ∃ i, X = machines.run i D := by
  constructor
  · rintro ⟨e,k,rfl⟩
    exact ⟨joinNat e k, by simp only [run_eq, unpair_joinNat]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,_,run_eq _ _⟩

theorem sound (D : Lang) (e : Nat) (w : Word) (t : Nat) (b : Bool)
    (h : attempt D e w t = some b) : b = machines.run e D w := by
  rw [attempt_eq] at h
  rw [run_eq]
  split at h
  · exact (Option.some.inj h).symm
  · contradiction

theorem eventual (D : Lang) (e : Nat) (w : Word) :
    ∃ t, ∀ u, t ≤ u → attempt D e w u = some (machines.run e D w) :=
  ⟨clock (unpair e).2 w, fun u h => by rw [attempt_eq, if_pos h, run_eq]⟩

theorem poly_fast {X D : Lang} (h : Poly X D) : Fast machines D X := by
  obtain ⟨e,rfl⟩ := poly_iff.mp h
  exact run_fast _ _ _

/-- The implementation obligation for the finite combinator language
is a compiler statement, independent of degrees or definability. -/
def Compilation : Prop :=
  ∀ {X D : Lang}, Fast machines D X → Poly X D

theorem adequate (compile : Compilation) : Adequate machines where
  complete h := poly_iff.mp (compile h)
  sound := sound
  eventual := eventual

theorem poly_eq (compile : Compilation) : Poly = PRed machines := by
  funext X D
  exact propext ⟨poly_fast, compile⟩

theorem search_eq (compile : Compilation) : UnboundedSearch = TRed machines := by
  funext X D
  apply propext
  rw [← search_iff]
  unfold Search UnboundedSearch
  rw [poly_eq compile]

theorem native_criterion (compile : Compilation) (X D : Lang) :
    UnboundedSearch X D ↔ RepSpec Poly sumL X D := by
  rw [search_eq compile, poly_eq compile]
  exact criterion (adequate compile) X D

def order (compile : Compilation) : DegreeOrder Poly sumL :=
  poly_eq compile ▸ polyOrder machines

theorem native_definability (compile : Compilation) (x d : (order compile).Degree) :
    parameterFree.Holds (order compile).le (bindTwo x d) ↔
      (order compile).descend UnboundedSearch x d :=
  (order compile).definable (native_criterion compile) x d

theorem native_languages (compile : Compilation) (X D : Lang) :
    parameterFree.Holds (order compile).le
      (bindTwo ((order compile).deg X) ((order compile).deg D)) ↔ UnboundedSearch X D :=
  ((order compile).rep X D).trans (native_criterion compile X D).symm

theorem turing_to_tred {X D : Lang} (h : Turing X D) (L : Library) : TRed L X D := by
  obtain ⟨e,he⟩ := h
  refine ⟨run e D, .stack e .ask, ?_, mono e D, ?_⟩
  · intro w t b hb
    obtain ⟨u,hu⟩ := he w
    have a := mono e D w t (max t u) b (Nat.le_max_left _ _) hb
    have b' := mono e D w u (max t u) (X w) (Nat.le_max_right _ _) hu
    exact Option.some.inj (a.symm.trans b')
  · intro w
    obtain ⟨t,ht⟩ := he w
    exact ⟨t, fun u h => mono e D w t u _ h ht⟩

end Robust.Stack
