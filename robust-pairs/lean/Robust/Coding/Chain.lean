import Robust.Coding.Search

/-!
# A finite chain of changes inside a cylinder

The two searches need only compute a total language on a dense set.
After each change we choose a total extension preserving the old
computation on the unflipped side and the already settled target bits.
-/

namespace Robust.Coding

private theorem after_flip {n : Nat} {U V : Lang} {w : Word}
    (h : Box n U V) (hw : n ≤ w.length) : Box n U (flip V w) := by
  intro z hz
  have ne : z ≠ w := by rintro rfl; omega
  simpa only [flip,if_neg ne] using h z hz

private theorem undo_flip {k : Nat} {C D : Lang} {w : Word}
    (h : Box k (flip C w) D) : Box k C (flip D w) := by
  intro z hz
  simp only [flip, h z hz]
  by_cases e : z = w <;> simp [flip,e]

/-- A changing answer gives a pivot in one of the two orientations. -/
private theorem same_bit {Y G V : Lang} {e n m : Nat} {w x : Word} {b c : Bool}
    (small : ∀ z, Pivot Y e n G z → z.length < m)
    (hv : Box n G V) (hw : max n m ≤ w.length)
    (s : Says e (sumL Y V) x b) (t : Says e (sumL Y (flip V w)) x c) : b = c := by
  have no : ¬ Pivot Y e n G w := fun h => by have := small w h; omega
  cases b <;> cases c
  · rfl
  · exact False.elim (no ⟨by omega,V,hv,x,s,t⟩)
  · have eq : flip (flip V w) w = V := by
      funext z
      by_cases h : z = w <;> simp [flip,h]
    exact False.elim (no ⟨by omega,flip V w,after_flip hv (by omega),x,t,by rw [eq]; exact s⟩)
  · rfl

/-- The list contains all remaining disagreements through the use of
the target computation. Entries that already agree are harmless. -/
private theorem chain_aux {Y G U V : Lang} {e n m k : Nat} {x : Word} {b : Bool}
    (dense : DenseAt (fun T => ∃ X, Computes e (sumL Y T) X) n G)
    (small : ∀ z, Pivot Y e n G z → z.length < m)
    (hu : Box n G U) (hv : Box (max n m) U V)
    (target : ∀ T, Box k V T → Says e (sumL Y T) x b)
    (l : List Word) {C X : Lang} (hc : Box (max n m) U C)
    (comp : Computes e (sumL Y C) X)
    (agree : ∀ z : Word, z.length < k → z ∉ l → C z = V z) : X x = b := by
  induction l generalizing C X with
  | nil =>
    exact (comp x b).mp (target C (fun z hz => agree z hz (by simp)))
  | cons w l ih =>
    by_cases eq : C w = V w
    · apply ih hc comp
      intro z hz hzl
      by_cases zw : z = w
      · rwa [zw]
      · exact agree z hz (by simp [zw,hzl])
    have hw : max n m ≤ w.length := Nat.le_of_not_lt fun short =>
      eq ((hc w short).trans (hv w short).symm)
    obtain ⟨r,old⟩ := local_right ((comp x (X x)).mpr rfl)
    let t := max (max n m) (max k r)
    have hf := after_flip hc hw
    obtain ⟨D,hd,Z,hz⟩ := dense t (flip C w) (by unfold t; omega) (hu.chain hf (by omega))
    have keep : Box (max n m) U D := hf.chain hd (by unfold t; omega)
    have rev := old (flip D w) ((undo_flip hd).shrink (by unfold t; omega))
    have bit := same_bit small (hu.chain keep (by omega)) hw ((hz x (Z x)).mpr rfl) rev
    refine bit.symm.trans (ih keep hz ?_)
    intro z hzk hzl
    rw [hd z (by unfold t; omega)]
    by_cases zw : z = w
    · rw [zw]
      simpa [flip] using (Bool.eq_not_of_ne (Ne.symm eq)).symm
    · simpa only [flip,if_neg zw] using agree z hzk (by simp [zw,hzl])

theorem bounded_pivots {Y G : Lang} {e n : Nat}
    (dense : DenseAt (fun U => ∃ X, Computes e (sumL Y U) X) n G)
    (small : ∃ m, ∀ w, Pivot Y e n G w → w.length < m)
    {U W : Lang} (hu : Box n G U) (h : Computes e (sumL Y U) W) : R W Y := by
  obtain ⟨m,hm⟩ := small
  apply of_ce
  intro b
  have eq : (fun x => W x = b) =
      (fun x => ∃ V, Box (max n m) U V ∧ Says e (sumL Y V) x b) := by
    funext x
    apply propext
    constructor
    · exact fun hb => ⟨U,Box.self _ _,(h x b).mpr hb⟩
    · rintro ⟨V,hv,s⟩
      obtain ⟨k,target⟩ := local_right s
      apply chain_aux dense hm hu hv target (shortWords k) (Box.self _ _) h
      exact fun z hz miss => False.elim (miss ((mem_shortWords z k).mpr hz))
  rw [eq]
  exact ce_box Y e (max n m) U b

end Robust.Coding
