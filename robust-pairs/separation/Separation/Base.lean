import Separation.Category

namespace Sep
variable {α β γ : Type} [Space α] [Space β] [Space γ]

theorem Cont.comp {f : β → γ} {g : α → β} (hf : Cont f) (hg : Cont g) :
    Cont (fun x => f (g x)) := by
  intro x n
  obtain ⟨k,hk⟩ := hf (g x) n
  obtain ⟨m,hm⟩ := hg x k
  exact ⟨m, fun y hy => hk _ (hm y hy)⟩

theorem Cont.pair {f : α → β} {g : α → γ} (hf : Cont f) (hg : Cont g) :
    Cont (fun x => (f x,g x)) := by
  intro x n
  obtain ⟨k,hk⟩ := hf x n
  obtain ⟨m,hm⟩ := hg x n
  exact ⟨max k m,fun y hy => ⟨hk y (ag_mono (Nat.le_max_left _ _) hy),
    hm y (ag_mono (Nat.le_max_right _ _) hy)⟩⟩

theorem cont_id : Cont (fun x : α => x) := fun _ n => ⟨n,fun _ h => h⟩
theorem cont_fst : Cont (@Prod.fst α β) := fun _ n => ⟨n,fun _ h => h.1⟩
theorem cont_snd : Cont (@Prod.snd α β) := fun _ n => ⟨n,fun _ h => h.2⟩
theorem cont_const (b : β) : Cont (fun _ : α => b) := fun _ _ => ⟨0,fun _ _ => ag_refl _⟩
theorem cont_eval (i : Nat) : Cont (fun f : Nat → α => f i) :=
  fun _ n => ⟨max n (i+1),fun _ h => ag_mono (Nat.le_max_left _ _) (h i (by omega))⟩

abbrev Real := Nat → Bool
def add (x y : Real) : Real := fun i => x i ^^ y i
def join (x y : Real) : Real := fun i => if i%2=0 then x (i/2) else y (i/2)

def Red (run : Nat → Real → Real) (x y : Real) := ∃ i, run i y = x

structure Model where
  run : Nat → Real → Real
  cont : ∀ i, Cont (run i)
  refl : ∀ x, Red run x x
  trans : ∀ {x y z}, Red run x y → Red run y z → Red run x z
  left : ∀ x y, Red run x (join x y)
  right : ∀ x y, Red run y (join x y)
  lub : ∀ {x y z}, Red run x z → Red run y z → Red run (join x y) z
  add : ∀ x y, Red run (Sep.add x y) (join x y)
  finite : ∀ {x : Real}, (∃ n, ∀ i, n ≤ i → x i = false) → ∀ y, Red run x y

abbrev Model.le (M : Model) := Red M.run
def Model.Equiv (M : Model) (x y : Real) := M.le x y ∧ M.le y x
def Model.Meet (M : Model) (x y z : Real) :=
  M.le z x ∧ M.le z y ∧ ∀ w, M.le w x → M.le w y → M.le w z
structure Iso (E P : Model) where
  f : Real → Real
  iff : ∀ {x y}, P.le (f x) (f y) ↔ E.le x y
  onto : ∀ y, ∃ x, P.le (f x) y ∧ P.le y (f x)

variable {E P : Model}
theorem Iso.mapJoin (iso : Iso E P) (x y : Real) :
    P.Equiv (iso.f (join x y)) (join (iso.f x) (iso.f y)) := by
  obtain ⟨u,hu,ku⟩ := iso.onto (join (iso.f x) (iso.f y))
  refine ⟨P.trans (iso.iff.mpr (E.lub ?_ ?_)) hu,
    P.lub (iso.iff.mpr (E.left x y)) (iso.iff.mpr (E.right x y))⟩
  · exact iso.iff.mp (P.trans (P.left _ _) ku)
  · exact iso.iff.mp (P.trans (P.right _ _) ku)

theorem Iso.mapMeet (iso : Iso E P) {x y z} (h : E.Meet x y z) :
    P.Meet (iso.f x) (iso.f y) (iso.f z) := by
  refine ⟨iso.iff.mpr h.1, iso.iff.mpr h.2.1, ?_⟩
  intro w a b
  obtain ⟨u,hu,ku⟩ := iso.onto w
  exact P.trans ku (iso.iff.mpr (h.2.2 u (iso.iff.mp (P.trans hu a)) (iso.iff.mp (P.trans hu b))))

theorem Model.meet_congr (M : Model) {x y z x' y' z'}
    (a : M.Equiv x x') (b : M.Equiv y y') (c : M.Equiv z z') (h : M.Meet x y z) :
    M.Meet x' y' z' :=
  ⟨M.trans c.2 (M.trans h.1 a.1),M.trans c.2 (M.trans h.2.1 b.1),
   fun w p q => M.trans (h.2.2 w (M.trans p a.2) (M.trans q b.2)) c.1⟩
end Sep
