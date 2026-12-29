import Separation.Base

namespace Sep
variable {α β γ : Type} [Space α] [Space β] [Space γ]
variable {f : α → β} {g : α → γ}

theorem Cont.meas (h : Cont f) : Meas f := fun ⦃_⦄ b => b.preimage h

theorem Meas.comp {u : β → γ} (hu : Meas u) (hf : Meas f) :
    Meas (fun x => u (f x)) := fun ⦃_⦄ h => hf (hu h)

theorem Meas.const (b : β) : Meas (fun _ : α => b) := (cont_const b).meas

theorem meas_of_balls [DenseSeq β] (h : ∀ n y, Borel (fun x => ag n y (f x))) :
    Meas f := by
  intro P hp
  induction hp with
  | neg _ ih => exact ih.neg
  | ex _ ih => exact Borel.ex ih
  | @basic P op =>
    let d := DenseSeq.seq (α := β)
    apply (Borel.ex fun n => Borel.ex fun i =>
      (h n (d i)).and (Borel.const (∀ z, ag n (d i) z → P z))).congr
    intro x
    constructor
    · rintro ⟨n,i,hy,hh⟩
      exact hh _ hy
    · intro hx
      obtain ⟨n,hn⟩ := op (f x) hx
      obtain ⟨i,hi⟩ := DenseSeq.dense (f x) n
      exact ⟨n,i,ag_symm hi,fun z hz => hn z (ag_trans hi hz)⟩

theorem Meas.pair [DenseSeq (β × γ)] (hf : Meas f) (hg : Meas g) :
    Meas (fun x => (f x,g x)) :=
  meas_of_balls fun n y => (hf (Borel.ball y.1 n)).and (hg (Borel.ball y.2 n))

theorem Meas.eq [DenseSeq (β × β)] {g : α → β} (hf : Meas f) (hg : Meas g) :
    Borel (fun x => f x = g x) :=
  hf.pair hg (Borel.eq cont_fst cont_snd)

theorem Meas.le [DenseSeq (Real × Real)] (M : Model) {f g : α → Real}
    (hf : Meas f) (hg : Meas g) : Borel (fun x => M.le (f x) (g x)) :=
  Borel.ex fun i => ((M.cont i).meas.comp hg).eq hf

theorem Meas.bits [DenseSeq Real] {f : α → Real}
    (h : ∀ i, Borel (fun x => f x i = true)) : Meas f := by
  apply meas_of_balls
  intro n y
  apply (Borel.all fun i => (Borel.const (i < n)).imp
    ((Borel.const (y i = true)).iff (h i))).congr
  intro x
  constructor
  · intro hh i hi
    exact Bool.eq_iff_iff.mpr (hh i hi)
  · intro hh i hi
    exact Bool.eq_iff_iff.mp (hh i hi)

theorem ag_join {x y x' y' : Real} {n : Nat} (h : ag n x x') (k : ag n y y') :
    ag n (join x y) (join x' y') := by
  intro i hi
  change join x y i = join x' y' i
  simp only [join]
  split
  · exact h _ (by omega)
  · exact k _ (by omega)

theorem ag_add {x y x' y' : Real} {n : Nat} (h : ag n x x') (k : ag n y y') :
    ag n (add x y) (add x' y') := by
  intro i hi
  change (x i ^^ y i) = (x' i ^^ y' i)
  rw [show x i = x' i from h i hi,show y i = y' i from k i hi]

theorem cont_join : Cont (fun p : Real × Real => join p.1 p.2) :=
  fun _ n => ⟨n,fun _ h => ag_join h.1 h.2⟩
theorem cont_add : Cont (fun p : Real × Real => add p.1 p.2) :=
  fun _ n => ⟨n,fun _ h => ag_add h.1 h.2⟩
theorem Cont.add {f g : α → Real} (hf : Cont f) (hg : Cont g) :
    Cont (fun x => Sep.add (f x) (g x)) := cont_add.comp (hf.pair hg)

theorem Meas.join [DenseSeq (Real × Real)] {f g : α → Real}
    (hf : Meas f) (hg : Meas g) : Meas (fun x => Sep.join (f x) (g x)) :=
  cont_join.meas.comp (hf.pair hg)

def Spreads (f : α → β) := ∀ x n, ∃ m, ∀ y, ag m (f x) y → ∃ z, ag n x z ∧ f z = y

theorem Generic.pull {P : β → Prop} (g : Generic P) (hf : Cont f) (ho : Spreads f) :
    Generic (fun x => P (f x)) := by
  obtain ⟨D,hD,h⟩ := g
  refine ⟨fun i x => D i (f x), fun i => ⟨?_,?_⟩, fun x hx => h (f x) hx⟩
  · intro x hx
    obtain ⟨n,hn⟩ := (hD i).1 _ hx
    obtain ⟨m,hm⟩ := hf x n
    exact ⟨m,fun y hy => hn _ (hm y hy)⟩
  · intro x n
    obtain ⟨m,hm⟩ := ho x n
    obtain ⟨y,hy,dy⟩ := (hD i).2 (f x) m
    obtain ⟨z,hz,rfl⟩ := hm y hy
    exact ⟨z,hz,dy⟩
end Sep
