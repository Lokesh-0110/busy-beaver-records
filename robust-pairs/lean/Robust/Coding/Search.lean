import Robust.Coding.Generic

/-!
# Finite computations and sensitivity

An index is a pair of verifiers. They need only give correct, exhaustive
and mutually exclusive answers on the particular oracle under discussion.
The predicate `Says` just records a positive finite computation.

The key effective steps are `ce_box` and `ce_pivot`. Each quantifies over
arbitrary oracles in a cylinder by searching a dense family. In the
second search the two computations have to use the same trial oracle
apart from one specified bit.
-/

namespace Robust.Coding

def Says (e : Nat) (G : Lang) (x : Word) (b : Bool) : Prop :=
  ∃ t, VM.library.run (if b then (unpair e).1 else (unpair e).2) G
    (encode x (List.replicate t false) 0) = true

def Computes (e : Nat) (G X : Lang) := ∀ x b, Says e G x b ↔ X x = b

theorem numbered {X G : Lang} : R X G ↔ ∃ e, Computes e G X := by
  constructor
  · intro h
    obtain ⟨u,v,fu,fv,s,t⟩ := (search_iff _ _ _).mpr h
    obtain ⟨i,rfl⟩ := VM.adequate.complete fu
    obtain ⟨j,rfl⟩ := VM.adequate.complete fv
    refine ⟨joinNat i j, ?_⟩
    intro x b
    cases b <;> simp [Says,s,t]
  · rintro ⟨e,h⟩
    exact (search_iff _ _ _).mp ⟨_,_,run_fast _ (unpair e).1 G,run_fast _ (unpair e).2 G,
      fun x => (h x true).symm, fun x => (h x false).symm⟩

theorem local_says {e G x b} (h : Says e G x b) : ∃ n, ∀ U, Box n G U → Says e U x b := by
  obtain ⟨t,ht⟩ := h
  let k := if b then (unpair e).1 else (unpair e).2
  let z := encode x (List.replicate t false) 0
  obtain ⟨n,hn⟩ := runS_local (VM.library.strategy k) G z (clock (VM.library.exponent k) z)
  exact ⟨n, fun U hu => ⟨t,(hn U hu).trans ht⟩⟩

noncomputable def below (B : Lang) (e : Nat) : Lang := by
  classical
  exact fun x => decide (Says e B x true)

theorem below_surj {W B : Lang} (h : R W B) : ∃ e, below B e = W := by
  obtain ⟨e,he⟩ := numbered.mp h
  exact ⟨e, funext fun x => by simp [below, he x true]⟩

def flip (U : Lang) (w : Word) : Lang := fun z => if z = w then !(U z) else U z

def Pivot (Y : Lang) (e n : Nat) (G : Lang) (w : Word) :=
  n ≤ w.length ∧ ∃ U, Box n G U ∧ ∃ x, Says e (sumL Y U) x false ∧ Says e (sumL Y (flip U w)) x true

theorem local_right {e Y G x b} (h : Says e (sumL Y G) x b) :
    ∃ n, ∀ U, Box n G U → Says e (sumL Y U) x b := by
  obtain ⟨t,ht⟩ := h
  let k := if b then (unpair e).1 else (unpair e).2
  let z := encode x (List.replicate t false) 0
  obtain ⟨n,hn⟩ := runS_sum_local (VM.library.strategy k) Y G z (clock (VM.library.exponent k) z)
  exact ⟨n, fun U hu => ⟨t,(hn U hu).trans ht⟩⟩

/-- A bounded universal simulation gives a dense family of trial oracles. -/
private def trial (Y : Lang) (z : Word) : Lang := fun q =>
  (VM.library.test Y (left z).length q (right z).length).getD false

private theorem trial_fast (Y : Lang) : F Y (fun p : Word × Word => trial Y p.1 p.2) := by
  have a : F Y (fun p : Word × Word =>
      VM.library.test Y (left p.1).length p.2 (right p.1).length) :=
    .comp (.universal .ask) (.pair (.comp .len (.comp .leftW .fst))
      (.pair .snd (.comp .len (.comp .rightW .fst))))
  refine (Fast.optCase (g := @Prod.snd (Word × Word) Bool) a (.const false) .snd).congrFn ?_
  funext p
  unfold trial
  cases VM.library.test Y (left p.1).length p.2 (right p.1).length <;> rfl

private def cut (n : Nat) (U : Lang) : Lang := fun w => if w.length < n then U w else false

private theorem cut_fast (Y : Lang) (n : Nat) (U : Lang) : F Y (cut n U) :=
  .finite _ n fun _ hw => if_neg (Nat.not_lt_of_le hw)

private theorem trial_dense (Y U : Lang) (n : Nat) : ∃ z, Box n U (trial Y z) := by
  obtain ⟨i,hi⟩ := VM.adequate.complete (cut_fast Y n U)
  have uniform (l : List Word) : ∃ t, ∀ u, t ≤ u → ∀ w ∈ l,
      VM.library.test Y i w u = some (VM.library.run i Y w) := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons a l ih =>
      obtain ⟨r,hr⟩ := ih
      obtain ⟨t,ht⟩ := VM.adequate.eventual Y i a
      refine ⟨max r t, fun u hu w hw => ?_⟩
      rcases List.mem_cons.mp hw with rfl | h
      · exact ht _ (by omega)
      · exact hr _ (by omega) w h
  obtain ⟨t,ht⟩ := uniform (shortWords n)
  refine ⟨encode (List.replicate i false) (List.replicate t false) 0, ?_⟩
  intro w hw
  simp only [trial,left_encode,right_encode,List.length_replicate,
    ht t (Nat.le_refl _) w ((mem_shortWords w n).mpr hw),← hi,cut,if_pos hw,Option.getD_some]

private def approx (Y : Lang) (n : Nat) (G : Lang) (z : Word) : Lang :=
  fun q => if n ≤ q.length then trial Y z q else cut n G q

private theorem approx_fast (Y : Lang) (n : Nat) (G : Lang) :
    F Y (fun p : Word × Word => approx Y n G p.1 p.2) := by
  have a : F Y (fun p : Word × Word =>
      if decide (n ≤ p.2.length) then trial Y p.1 p.2 else cut n G p.2) :=
    .cond (.comp .le (.pair (.const n) (.comp .len .snd)))
      (trial_fast Y) (.comp (cut_fast Y n G) .snd)
  simpa [approx] using a

private theorem approx_box (Y : Lang) (n : Nat) (G : Lang) (z : Word) :
    Box n G (approx Y n G z) := by
  intro q hq
  simp [approx, cut, hq, Nat.not_le_of_lt hq]

private theorem approx_dense (Y : Lang) {n : Nat} {G U : Lang} (h : Box n G U) (m : Nat) :
    ∃ z, Box m U (approx Y n G z) := by
  obtain ⟨z,hz⟩ := trial_dense Y U m
  refine ⟨z, fun q hq => ?_⟩
  by_cases hh : n ≤ q.length
  · simp only [approx,if_pos hh,hz q hq]
  · exact (approx_box Y n G z q (by omega)).trans (h q (by omega)).symm

/-- Run a clocked verifier with a uniformly supplied right oracle. -/
private theorem fast_test {α : Type} [Data α] {Y : Lang} {o : α → Lang} {x t : α → Word}
    (ho : F Y (fun p : α × Word => o p.1 p.2)) (hx : F Y x) (ht : F Y t) (i : Nat) :
    F Y (fun a => VM.library.run i (sumL Y (o a))
      (encode (x a) (List.replicate (t a).length false) 0)) := by
  have hs : F Y (fun p : α × Word => sumL Y (o p.1) p.2) := by
    have step : F Y (fun p : (α × Word) × Bool × Word =>
        if p.2.1 then o p.1.1 p.2.2 else Y p.2.2) :=
      .cond (.comp .fst .snd) (.comp ho (.pair (.comp .fst .fst) (.comp .snd .snd)))
        (.comp .ask (.comp .snd .snd))
    refine (Fast.wordCase (Fast.snd (α := α) (β := Word)) (.const false) step).congrFn ?_
    funext p
    match p.2 with
    | [] => rfl
    | false :: _ => rfl
    | true :: _ => rfl
  have hz : F Y (fun a => encode (x a) (List.replicate (t a).length false) 0) :=
    .comp (.enc 0) (.pair hx (.comp .pad (.comp .len ht)))
  exact Fast.interact (O := fun p : α × Word => sumL Y (o p.1) p.2)
    (.next i) hs hz (.comp (.pow _) hz)

theorem ce_box (Y : Lang) (e n : Nat) (G : Lang) (b : Bool) :
    CE Y (fun x => ∃ U, Box n G U ∧ Says e (sumL Y U) x b) := by
  let i := if b then (unpair e).1 else (unpair e).2
  have fv := fast_test (α := Word × Word) (Y := Y)
    (o := fun p => approx Y n G (left p.2)) (x := Prod.fst) (t := fun p => right p.2)
    (.comp (approx_fast Y n G) (.pair (.comp .leftW (.comp .snd .fst)) .snd))
    .fst (.comp .rightW .snd) i
  refine ⟨_,fv,?_⟩
  intro x
  constructor
  · rintro ⟨U,hu,s⟩
    obtain ⟨k,hk⟩ := local_right s
    obtain ⟨z,hz⟩ := approx_dense Y hu k
    obtain ⟨t,ht⟩ := hk _ hz
    exact ⟨encode z (List.replicate t false) 0, by simpa only [left_encode,right_encode,
      List.length_replicate] using ht⟩
  · rintro ⟨z,hz⟩
    exact ⟨_,approx_box Y n G (left z), (right z).length,hz⟩

theorem cone {X W : Lang} (h : ¬ R W X) (e : Nat) : Thin (fun U => Computes e (sumL X U) W) := by
  apply thin_of_no_dense
  intro n G d
  apply h
  apply of_ce
  intro b
  have eq : (fun x => W x = b) = (fun x => ∃ U, Box n G U ∧ Says e (sumL X U) x b) := by
    funext x
    apply propext
    constructor
    · obtain ⟨U,hu,c⟩ := d n G (Nat.le_refl _) (Box.self _ _)
      exact fun hb => ⟨U,hu,(c x b).mpr hb⟩
    · rintro ⟨U,hu,s⟩
      obtain ⟨k,t⟩ := local_right s
      obtain ⟨V,hv,c⟩ := d (n+k) U (by omega) hu
      exact (c x b).mp (t V (hv.shrink (by omega)))
  rw [eq]
  exact ce_box X e n G b

theorem Box.flip_both {U V : Lang} {n : Nat} (h : Box n U V) (w : Word) :
    Box n (flip U w) (flip V w) := by
  intro q hq
  simp only [flip,h q hq]

/-- A pivot has a finite positive witness, even for an unclocked search.
One trial oracle must work for both computations. -/
theorem ce_pivot (Y : Lang) (e n : Nat) (G : Lang) : CE Y (Pivot Y e n G) := by
  let A := Word × Word
  let z : A → Word := fun p => left p.2
  let x : A → Word := fun p => left (right p.2)
  let t : A → Word := fun p => left (right (right p.2))
  let u : A → Word := fun p => right (right (right p.2))
  let o : A → Lang := fun p => approx Y n G (z p)
  let f : A → Lang := fun p => flip (o p) p.1
  have fx : F Y x := .comp .leftW (.comp .rightW .snd)
  have ft : F Y t := .comp .leftW (.comp .rightW (.comp .rightW .snd))
  have fu : F Y u := .comp .rightW (.comp .rightW (.comp .rightW .snd))
  have fo : F Y (fun p : A × Word => o p.1 p.2) :=
    .comp (approx_fast Y n G) (.pair (.comp .leftW (.comp .snd .fst)) .snd)
  have ff : F Y (fun p : A × Word => f p.1 p.2) := by
    have hf : F Y (fun p : A × Word =>
        if decide (p.2 = p.1.1) then (if o p.1 p.2 then false else true) else o p.1 p.2) :=
      .cond (.comp .eqW (.pair .snd (.comp .fst .fst)))
        (.cond fo (.const false) (.const true)) fo
    refine hf.congrFn ?_
    funext p
    cases h : o p.1 p.2 <;> simp [f,flip,h]
  have a := fast_test (o := o) fo fx ft (unpair e).2
  have b := fast_test (o := f) ff fx fu (unpair e).1
  have l : F Y (fun p : A => decide (n ≤ p.1.length)) :=
    .comp .le (.pair (.const n) (.comp .len .fst))
  refine ⟨_,Fast.cond l (.cond a b (.const false)) (.const false),?_⟩
  intro w
  constructor
  · rintro ⟨hw,U,hU,y,s,r⟩
    obtain ⟨k,hk⟩ := local_right s
    obtain ⟨j,hj⟩ := local_right r
    obtain ⟨d,hd⟩ := approx_dense Y hU (k+j)
    obtain ⟨i,hi⟩ := hk _ (hd.shrink (by omega))
    obtain ⟨m,hm⟩ := hj _ ((hd.shrink (by omega)).flip_both w)
    refine ⟨encode d (encode y (encode (List.replicate i false) (List.replicate m false) 0) 0) 0, ?_⟩
    simp only [Bool.false_eq_true,if_false,if_true] at hi hm
    simp only [o,f,x,z,t,u,left_encode,right_encode,List.length_replicate,decide_eq_true_eq,
      if_pos hw,hi,if_true,hm]
  · rintro ⟨d,hd⟩
    simp only [decide_eq_true_eq] at hd
    split at hd
    · rename_i hw
      split at hd
      · rename_i h
        exact ⟨hw,_,approx_box Y n G (z (w,d)),x (w,d), ⟨(t (w,d)).length,h⟩,
          (u (w,d)).length,hd⟩
      · contradiction
    · contradiction

end Robust.Coding
