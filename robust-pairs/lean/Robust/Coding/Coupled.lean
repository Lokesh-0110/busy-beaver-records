import Robust.Coding.Chain
import Robust.Coding.Paths

/-!
# Coupled oracles and the antichain lemma

In a single free oracle S, the false channel supplies G. The true channel
supplies H except on the designated paths, where H copies G. There is
no effectiveness assumption on the set of shared coordinates.

This proves the conclusion needed from the antichain construction of
Slaman and Woodin, Definability in Degree Structures, Lemma 3.1.7.
The two fields of a path let us fix all the shared coordinates in advance.
-/

namespace Robust.Coding

private def Shared (A : Nat → Lang) (w : Word) := ∃ i x, path A i x = w
private def first (S : Lang) : Lang := fun w => S (false :: w)
private noncomputable def second (A : Nat → Lang) (S : Lang) : Lang := by
  classical
  exact fun w => if Shared A w then first S w else S (true :: w)

private def install (S U : Lang) : Lang
  | [] => S []
  | false :: w => U w
  | true :: w => S (true :: w)

private theorem install_box {n : Nat} {S U : Lang} (h : Box n (first S) U) :
    Box n S (install S U) := by
  intro w hw
  match w with
  | [] => rfl
  | false :: q => exact h q (by simp at hw; omega)
  | true :: _ => rfl

private theorem first_box {n : Nat} {S T : Lang} (h : Box (n+1) S T) :
    Box n (first S) (first T) := fun w hw => h (false :: w) (Nat.succ_lt_succ hw)

private theorem second_box (A : Nat → Lang) {n : Nat} {S T : Lang} (h : Box (n+1) S T) :
    Box n (second A S) (second A T) := by
  intro w hw
  simp only [second,first,h (false :: w) (Nat.succ_lt_succ hw), h (true :: w) (Nat.succ_lt_succ hw)]

private theorem unchanged {A : Nat → Lang} {w : Word} (h : ¬ Shared A w) (S : Lang) :
    second A (install S (flip (first S) w)) = second A S := by
  classical
  funext q
  by_cases hs : Shared A q
  · have ne : q ≠ w := fun e => h (e ▸ hs)
    simp [second,hs,first,install,flip,ne]
  · simp [second,hs,install]

private def Bad (A : Nat → Lang) (Y : Lang) (e f : Nat) (S : Lang) : Prop :=
  ∃ W, Computes e (sumL Y (first S)) W ∧ Computes f (sumL Y (second A S)) W ∧ ¬ R W Y

variable {A : Nat → Lang} {Y S : Lang} {e f n : Nat}

/-- Every restriction of the first channel lifts to the free oracle. -/
private theorem projected (d : DenseAt (Bad A Y e f) n S) :
    DenseAt (fun U => ∃ X, Computes e (sumL Y U) X) n (first S) := by
  intro m U hm hu
  obtain ⟨T,ht,W,hW,_⟩ := d (m+1) (install S U) (by omega) (install_box hu)
  exact ⟨first T,first_box ht,W,hW⟩

/-- At a free bit, flip the first oracle, preserving the other one.
Two applications of density suffice. The first fixes a convergent answer
on the second channel, and the next preserves that answer. -/
private theorem shared_pivot (d : DenseAt (Bad A Y e f) n S) (w : Word)
    (p : Pivot Y e n (first S) w) : Shared A w := by
  classical
  apply Classical.byContradiction
  intro free
  obtain ⟨hw,U,hu,x,zero,one⟩ := p
  obtain ⟨k,hk⟩ := local_right zero
  obtain ⟨j,hj⟩ := local_right one
  let m := n+k+j
  obtain ⟨T,ht,W,hW,hH,_⟩ := d (m+1) (install S U) (by unfold m; omega) (install_box hu)
  have close : Box m U (first T) := first_box ht
  have wz : W x = false := (hW x false).mp (hk _ (close.shrink (by unfold m; omega)))
  obtain ⟨l,hl⟩ := local_right ((hH x false).mpr wz)
  let V := flip (first T) w
  have hv : Box n (first T) V := by
    intro q hq
    have ne : q ≠ w := by rintro rfl; omega
    exact if_neg ne
  have hs := (install_box hu).chain ht (by unfold m; omega)
  obtain ⟨Z,hz,B,hB,hC,_⟩ := d (j+l+n+1) (install T V) (by omega)
    (hs.chain (install_box hv) (Nat.le_refl _))
  have b1 : B x = true :=
    (hB x true).mp (hj _ (((close.flip_both w).shrink (show j ≤ m by unfold m; omega)).chain (first_box hz)
      (by omega)))
  have keep := second_box A hz
  rw [show second A (install T V) = second A T from unchanged free T] at keep
  have b0 := (hC x false).mp (hl _ (keep.shrink (by omega)))
  exact Bool.noConfusion (b0.symm.trans b1)

private theorem thin_bad (away : ∀ i, ¬ R (A i) Y) (e f : Nat) : Thin (Bad A Y e f) := by
  apply thin_of_no_dense
  intro n S d
  have small : ∃ m, ∀ w, Pivot Y e n (first S) w → w.length < m := by
    apply Classical.byContradiction
    intro no
    have big : ∀ m, ∃ w, m ≤ List.length w ∧ Pivot Y e n (first S) w := by
      intro m
      exact Classical.byContradiction fun miss =>
        no ⟨m,fun w hw => Nat.lt_of_not_ge fun le => miss ⟨w,le,hw⟩⟩
    obtain ⟨i,hi⟩ := path_recover (A := A) (ce_pivot _ _ _ _) big (shared_pivot d)
    exact away i hi
  obtain ⟨T,ht,W,hW,_,notRed⟩ := d (n+1) S (Nat.le_succ _) (Box.self _ _)
  exact notRed (bounded_pivots (projected d) small (first_box ht) hW)

private def readPath (A : Nat → Lang) (i : Nat) (S : Lang) : Lang :=
  fun w => first S (path A i w)

/-- Each column supplies fresh information. A finite restriction leaves
a fresh address whose first-channel value can defeat any proposed real. -/
private theorem thin_eq (A : Nat → Lang) (i : Nat) (X : Lang) :
    Thin (fun S => readPath A i S = X) := by
  intro n S
  obtain ⟨w,hw⟩ := path_long A i n
  let a := false :: path A i w
  have ha : n ≤ a.length := by simp [a]; omega
  let U : Lang := fun q => if q = a then !(X w) else S q
  refine ⟨a.length + 1,U,by omega,?_,?_⟩
  · intro q hq
    exact if_neg (by rintro rfl; omega)
  · intro V hv he
    have bad : !(X w) = X w := by
      have eq : V a = X w := congrFun he w
      rw [hv a (Nat.lt_succ_self _)] at eq
      simp [U] at eq
    cases h : X w <;> simp [h] at bad

private noncomputable def forbiddenPair (A : Nat → Lang) (B : Lang) :
    Nat → Nat → Nat → Lang → Prop
  | 0, i, k, S => readPath A i S = below (A i) k
  | r+1, e, f, S => (∀ i, ¬ R (A i) (below B r)) ∧ Bad A (below B r) e f S

private theorem choose_pair (A : Nat → Lang) (B : Lang) :
    ∃ S, ∀ i j k, ¬ forbiddenPair A B i j k S := by
  have small (i j k : Nat) : Thin (forbiddenPair A B i j k) := by
    cases i with
    | zero => exact thin_eq A j (below (A j) k)
    | succ r =>
      by_cases h : ∀ i, ¬ R (A i) (below B r)
      · intro n S
        obtain ⟨m,U,hm,hu,good⟩ := thin_bad h j k n S
        exact ⟨m,U,hm,hu,fun V hv p => good V hv p.2⟩
      · exact fun n S => ⟨n,S,Nat.le_refl _,Box.self _ _,fun _ _ p => h p.1⟩
  let Q := fun n => forbiddenPair A B (unpair n).1
    (unpair (unpair n).2).1 (unpair (unpair n).2).2
  obtain ⟨S,hs⟩ := avoid Q (fun _ => small _ _ _)
  refine ⟨S,fun i j k => ?_⟩
  simpa only [Q,unpair_joinNat] using hs (joinNat i (joinNat j k))

/-- Coding at the level of the Turing degrees. No antichain assumption
is needed to get the positive and negative implications. -/
theorem coupled (a : Nat → D) (b : D) :
    ∃ g h, (∀ i, Hit g h (a i)) ∧
      ∀ y, le y b → Hit g h y → ∃ i, le (a i) y := by
  classical
  obtain ⟨B,rfl⟩ := ord.exists_deg b
  let A := fun i => (ord.exists_deg (a i)).choose
  have rep (i : Nat) : deg (A i) = a i := (ord.exists_deg (a i)).choose_spec
  obtain ⟨S,safe⟩ := choose_pair A B
  refine ⟨deg (first S),deg (second A S),?_,?_⟩
  · intro i
    rw [← rep i]
    have same : readPath A i S = fun w => second A S (path A i w) := by
      funext w
      have loc : Shared A (path A i w) := ⟨i,w,rfl⟩
      simp [readPath,second,loc]
    refine ⟨deg (readPath A i S),path_read A i (first S),?_,?_⟩
    · rw [same]
      exact path_read _ _ _
    · intro r
      obtain ⟨k,hk⟩ := below_surj (W := readPath A i S) (B := A i) r
      exact safe 0 i k hk.symm
  · intro y hy hit
    obtain ⟨Y,rfl⟩ := ord.exists_deg y
    obtain ⟨r,rfl⟩ := below_surj (W := Y) (B := B) hy
    obtain ⟨w,l,t,u⟩ := hit
    obtain ⟨W,rfl⟩ := ord.exists_deg w
    obtain ⟨e,he⟩ := numbered.mp (show R W (sumL (below B r) (first S)) from l)
    obtain ⟨f,hf⟩ := numbered.mp (show R W (sumL (below B r) (second A S)) from t)
    apply Classical.byContradiction
    intro none
    apply safe (r+1) e f
    refine ⟨?_,W,he,hf,u⟩
    intro i red
    exact none ⟨i,rep i ▸ (show le (deg (A i)) (deg (below B r)) from red)⟩

theorem antichains (bounds : Bounds) : ACodes := by
  intro a anti
  obtain ⟨b,hb⟩ := bounds a
  obtain ⟨g,h,yes,onlyAbove⟩ := coupled a b
  refine ⟨⟨b,g,h⟩,?_⟩
  intro x
  constructor
  · rintro ⟨hx,hit,least⟩
    obtain ⟨i,hi⟩ := onlyAbove x hx hit
    exact ⟨i,ord.le_antisymm hi (least _ hi (yes i))⟩
  · rintro ⟨i,rfl⟩
    refine ⟨hb i,yes i,?_⟩
    intro y hy hit
    obtain ⟨j,hj⟩ := onlyAbove y (ord.le_trans hy (hb i)) hit
    rw [← anti j i (ord.le_trans hj hy)]
    exact hj

end Robust.Coding
