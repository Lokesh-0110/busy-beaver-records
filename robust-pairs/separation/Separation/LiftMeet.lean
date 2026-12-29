import Separation.LiftMasks
import Separation.Meas

/-!
# Generic meets

Equality of two continuous outputs generically persists on a neighbourhood.
To show a proposed lower bound is a meet, it therefore suffices to perturb
the first input, inside any neighbourhood, to one below the proposed bound,
while keeping the second input unchanged.

For consecutive entries of a sequence, the two cases of the alternating
pairing are indexed by the parity of the earlier entry.
-/

namespace Sep.Lifting

abbrev Seq := Nat → Real

variable {α : Type} [Space α] {a : Codec} {M : Model}

theorem joinCont {f g : α → Real} (hf : Cont f) (hg : Cont g) :
    Cont (fun u => join (f u) (g u)) := cont_join.comp (hf.pair hg)

theorem perturbMeet {A B C : α → Real} (ha : Cont A) (hb : Cont B)
    (lower : ∀ u, M.le (C u) (A u) ∧ M.le (C u) (B u))
    (perturb : ∀ u n, ∃ v, ag n u v ∧ B u = B v ∧ M.le (A v) (C u)) :
    Generic (fun u => M.Meet (A u) (B u) (C u)) := by
  have h := Generic.all fun e => Generic.all fun d =>
    Generic.eq_persists ((M.cont e).comp ha) ((M.cont d).comp hb)
  refine h.mono fun u hu => ⟨(lower u).1,(lower u).2,?_⟩
  rintro w ⟨e,he⟩ ⟨d,hd⟩
  obtain ⟨n,hn⟩ := hu e d (he.trans hd.symm)
  obtain ⟨v,hv,eq,hle⟩ := perturb u n
  refine M.trans ?_ hle
  exact ⟨e, (hn v hv).trans ((congrArg (M.run d) eq.symm).trans hd)⟩

theorem xor_cancel (x y : Real) : add x (add x y) = y := by
  funext i
  simp [add]

theorem xor_cancel' (x y : Real) : add (add x y) y = x := by
  funext i
  simp [add]

theorem addBelow (M : Model) {x y z : Real} (hx : M.le x z) (hy : M.le y z) :
    M.le (add x y) z := M.trans (M.add x y) (M.lub hx hy)

def pack (a : Codec) (u : Seq) : Real := fun n => u (a.fst n) (a.snd n)

theorem getPack (p : ArrayOps M a) (u : Seq) (i : Nat) :
    M.le (u i) (pack a u) := by
  have h : column a (pack a u) i = u i := by
    funext j
    simp [pack,column,a.left,a.right]
  exact h ▸ p.col (pack a u) i

def diffs (q : Nat) (u : Seq) : Seq := fun i =>
  if i%2 = q then add (u i) (u (i+1)) else fun _ => false

def tails (q : Nat) (u : Seq) : Seq := fun i =>
  if i%2 = q then u (i+1) else fun _ => false

def D (a : Codec) (q : Nat) (u : Seq) := pack a (diffs q u)
def H (a : Codec) (q : Nat) (u : Seq) := pack a (tails q u)

theorem packedCont (a : Codec) (q : Nat) :
    Cont (D a q) ∧ Cont (H a q) := by
  have aux (u : Seq) (n : Nat) :
      ∃ k, ∀ v, ag k u v → ∀ l, l < n →
      D a q u l = D a q v l ∧ H a q u l = H a q v l := by
    obtain ⟨k,hk⟩ := finiteBound n a.fst
    obtain ⟨m,hm⟩ := finiteBound n a.snd
    refine ⟨k+m+1, fun v hv l hl => ?_⟩
    have := hk l hl
    have := hm l hl
    have e : u (a.fst l) (a.snd l) = v (a.fst l) (a.snd l) :=
      hv _ (by omega) _ (by omega)
    have g : u (a.fst l+1) (a.snd l) = v (a.fst l+1) (a.snd l) :=
      hv _ (by omega) _ (by omega)
    unfold D H pack diffs tails
    by_cases t : a.fst l % 2 = q <;> simp [t,add,e,g]
  constructor <;> intro u n <;> obtain ⟨k,hk⟩ := aux u n
  · exact ⟨k,fun v hv l hl => (hk v hv l hl).1⟩
  · exact ⟨k,fun v hv l hl => (hk v hv l hl).2⟩

/-- Keep the designated tails and copy them back to each head, except
within the finite square of the list cylinder. -/
private def copyBack (q n : Nat) (u : Seq) : Seq := fun i j =>
  if i%2 = q ∧ ¬ (i < n ∧ j < n) then u (i+1) j else u i j

private theorem finiteDiffs (a : Codec) (q n : Nat) (u : Seq) :
    ∃ k, ∀ m, k ≤ m → D a q (copyBack q n u) m = false := by
  have hb (i : Nat) := finiteBound n (a.pair i)
  obtain ⟨k,hk⟩ := finiteBound n fun i => Classical.choose (hb i)
  refine ⟨k, fun m hm => ?_⟩
  have outside : ¬(a.fst m < n ∧ a.snd m < n) := by
    rintro ⟨h,j⟩
    have := hk _ h
    have h' := Classical.choose_spec (hb (a.fst m)) _ j
    rw [a.unpair] at h'
    omega
  by_cases t : a.fst m % 2 = q
  · have t' : (a.fst m + 1) % 2 ≠ q := by omega
    simp [D,pack,diffs,t,add,copyBack,t',outside]
  · simp [D,pack,diffs,t]

/-- For either parity, the degree of the next entry is generically
the meet of the current entry joined with the packed differences
and the packed tails. The two packed reals depend only on the parity
and the list. This uniformity allows a single pair of guesses per parity. -/
theorem rowChain (p : ArrayOps M a) (i : Nat) :
    Generic (fun u : Seq => M.Meet (join (u i) (D a (i%2) u))
      (H a (i%2) u) (u (i+1))) := by
  obtain ⟨hd,hh⟩ := packedCont a (i%2)
  refine perturbMeet (C := fun u : Seq => u (i+1))
    (joinCont (cont_eval i) hd) hh ?_ ?_
  · intro u
    have d : M.le (add (u i) (u (i+1))) (D a (i%2) u) := by
      simpa [diffs,D] using getPack p (diffs (i%2) u) i
    constructor
    · have h := addBelow M (M.left (u i) (D a (i%2) u)) (M.trans d (M.right _ _))
      rw [xor_cancel] at h
      exact h
    · simpa [tails,H] using getPack p (tails (i%2) u) i
  · intro u n
    let v := copyBack (i%2) n u
    refine ⟨v, ?_, ?_, M.lub ?_ (M.finite (finiteDiffs a (i%2) n u) _)⟩
    · intro l hl j hj
      change u l j = v l j
      simp [v,copyBack,hl,hj]
    · funext m
      by_cases t : a.fst m % 2 = i%2
      · have t' : (a.fst m + 1) % 2 ≠ i%2 := by omega
        simp [H,pack,tails,t,v,copyBack,t']
      · simp [H,pack,tails,t]
    · have fin : ∃ k, ∀ j, k ≤ j → add (v i) (u (i+1)) j = false := by
        refine ⟨n, fun j hj => ?_⟩
        simp [add,v,copyBack,show ¬ j < n by omega]
      have h := addBelow M (M.finite fin (u (i+1))) (M.refl _)
      rw [xor_cancel'] at h
      exact h

end Sep.Lifting
