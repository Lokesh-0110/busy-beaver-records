import Separation.Steps

/-!
# The cost of decoding consecutive blocks

Two simulations with the same auxiliary reals need not agree on the
entire stream. Agreement up to a given level suffices to read a bit
and hence to choose the same cancellation. Each block consumed loses
at most a fixed number of levels of agreement.
-/

namespace Sep

variable {F p q a : Real → Real} {r j cp cq ca : Nat} {δ : Real} {g : Duo}

/-- Cancel the remainder of the initial block after the first shift. -/
private theorem shift_enc_vote (hr : 0 < r) (hd : ∀ i, r ≤ i → δ i = false) (Z : Real) :
    add (shift (enc r δ Z)) (vote δ (Z 0)) =
      pad (r - 1) (enc r δ (shift Z)) := by
  funext i
  unfold add shift vote enc pad
  by_cases hi : i+1 < r
  · rw [if_pos (by omega), Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
    exact Bool.xor_self _
  · rw [if_neg (by omega)]
    have hdiv : (i+1) / r = (i-(r-1)) / r + 1 := by
      rw [← Nat.add_div_right _ hr, show i-(r-1)+r = i+1 by omega]
    have hmod : (i+1) % r = (i-(r-1)) % r := by
      rw [← Nat.add_mod_right (i-(r-1)) r, show i-(r-1)+r = i+1 by omega]
    simp [shift, hd _ (by omega : r ≤ i+1), hdiv, hmod]

private theorem shift_pad_zero (l : Nat) (T : Real) :
    add (shift (pad (l+1) T)) zero = pad l T := by
  funext i
  simp [add, shift, pad, zero]

/-- One move uses one application of p and one of q. -/
private theorem ag_move (hp : Cost p cp) (hq : Cost q cq)
    {T T' v : Real} (h : Move F p q g T v) (h' : Move F p q g T' v)
    (m : Nat) (e : ag (tier (m + (cp+cq))) (F (add g.1 T)) (F (add g.1 T'))) :
    ag (tier m) (F (add g.1 (add (shift T) v))) (F (add g.1 (add (shift T') v))) := by
  rw [h, h']
  apply hq
  refine ag_join (hp _ _ _ (ag_join ?_ (ag_refl _))) (ag_refl _)
  rw [show m+cq+cp = m+(cp+cq) by omega]
  exact e

/-- Remove a string of padding bits, one move per bit. -/
private theorem ag_pad (hp : Cost p cp) (hq : Cost q cq) {T T' : Real}
    (h : ∀ i, Move F p q g (pad (i+1) T) zero)
    (h' : ∀ i, Move F p q g (pad (i+1) T') zero)
    (m l : Nat) (e : ag (tier (m + l*(cp+cq)))
      (F (add g.1 (pad l T))) (F (add g.1 (pad l T')))) :
    ag (tier m) (F (add g.1 T)) (F (add g.1 T')) := by
  induction l with
  | zero => simpa [pad] using e
  | succ l ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc] at e
    have moved := ag_move hp hq (h l) (h' l) (m + l*(cp+cq)) e
    rw [shift_pad_zero, shift_pad_zero] at moved
    exact ih moved

private theorem read_head {Z Z' : Real}
    (h : Works F p q r j δ g Z) (h' : Works F p q r j δ g Z')
    {m : Nat} (hm : j < m)
    (e : ag (tier m) (F (add g.1 (enc r δ Z))) (F (add g.1 (enc r δ Z')))) :
    Z 0 = Z' 0 := by
  rw [← h.1, ← h'.1]
  exact e j (Nat.lt_of_lt_of_le hm (le_tier m))

private theorem ag_block (hr : 0 < r) (hd : ∀ i, r ≤ i → δ i = false)
    (hp : Cost p cp) (hq : Cost q cq) {Z Z' : Real}
    (h : Works F p q r j δ g Z) (h' : Works F p q r j δ g Z')
    (m : Nat) (hm : j < m) (e : ag (tier (m + r*(cp+cq)))
      (F (add g.1 (enc r δ Z))) (F (add g.1 (enc r δ Z')))) :
    ag (tier m) (F (add g.1 (enc r δ (shift Z)))) (F (add g.1 (enc r δ (shift Z')))) := by
  have head := read_head h h' (by omega) e
  have first := h.2.1
  rw [head] at first
  have val : r*(cp+cq) = (r-1)*(cp+cq) + (cp+cq) := by
    rw [← Nat.succ_mul, show (r-1).succ = r by omega]
  rw [val, ← Nat.add_assoc] at e
  have moved := ag_move hp hq first h'.2.1 (m + (r-1)*(cp+cq)) e
  rw [← head, shift_enc_vote hr hd] at moved
  rw [head, shift_enc_vote hr hd] at moved
  exact ag_pad hp hq h.2.2 h'.2.2 m (r-1) moved

private theorem tail_zero (Z : Real) : tail 0 Z = Z := by
  funext i
  simp [tail]

private theorem tail_succ (Z : Real) (i : Nat) : tail (i+1) Z = tail i (shift Z) := by
  funext j
  simp [tail, shift, Nat.succ_add]

private theorem read_stream (hr : 0 < r) (hd : ∀ i, r ≤ i → δ i = false)
    (hp : Cost p cp) (hq : Cost q cq) {Z Z' : Real}
    (h : ∀ i, Works F p q r j δ g (tail i Z))
    (h' : ∀ i, Works F p q r j δ g (tail i Z'))
    (n : Nat) (e : ag (tier (j+1 + n*(r*(cp+cq))))
      (F (add g.1 (enc r δ Z))) (F (add g.1 (enc r δ Z')))) :
    Z n = Z' n := by
  induction n generalizing Z Z' with
  | zero =>
    simp only [Nat.zero_mul, Nat.add_zero] at e
    exact read_head (by simpa [tail_zero] using h 0 : Works F p q r j δ g Z)
      (by simpa [tail_zero] using h' 0) (by omega) e
  | succ n ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc] at e
    have w : Works F p q r j δ g Z := by simpa [tail_zero] using h 0
    have w' : Works F p q r j δ g Z' := by simpa [tail_zero] using h' 0
    refine ih (Z := shift Z) (Z' := shift Z') ?_ ?_
      (ag_block hr hd hp hq w w' _ (by omega) e)
    · intro i
      simpa [tail_succ] using h (i+1)
    · intro i
      simpa [tail_succ] using h' (i+1)

/-- The initial map costs `ca` levels. Reading bit `n` uses `n` blocks of
`r` updates and a final test at position `j`. -/
theorem iterate_bound (hr : 0 < r) (hd : ∀ i, r ≤ i → δ i = false)
    (hp : Cost p cp) (hq : Cost q cq) (ha : Cost a ca) :
    ∃ K C : Nat, ∀ (g : Duo) (X X' Y : Real) (n : Nat),
      Good F p q a r j δ (g,X,Y) → Good F p q a r j δ (g,X',Y) →
      ag (tier (K+n*C)) (F X) (F X') → query X Y n = query X' Y n := by
  refine ⟨j+1+ca, r*(cp+cq), ?_⟩
  intro g X X' Y n hx hx' e
  refine read_stream hr hd hp hq (g := g) hx.2 hx'.2 n ?_
  have l := hx.1
  have l' := hx'.1
  unfold Init at l l'
  dsimp only at l l'
  rw [l, l']
  apply ha
  refine ag_join (ag_refl _) (ag_join ?_ (ag_refl _))
  rw [show j+1+n*(r*(cp+cq))+ca = j+1+ca+n*(r*(cp+cq)) by omega]
  exact e

end Sep
