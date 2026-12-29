import Robust.Coding.Search

/-!
# Independent columns above a given degree

The columns of one generic language furnish the markers. Independence
uses a fresh bit of one column which the other three columns cannot see.
For the intersection property, a reduction which works densely on a
cylinder already computes its output from the base oracle alone.
-/

namespace Robust.Coding

private def addr (i : Nat) (x : Word) := encode (List.replicate i false) x 0

private def col (i : Nat) (G : Lang) : Lang := fun x => G (addr i x)

private theorem addr_length (i : Nat) (x : Word) :
    (addr i x).length = 2 * (i + x.length) + 2 := by
  simp [addr, encode_length]

private theorem addr_ne {i j : Nat} (h : i ≠ j) (x y : Word) :
    addr j x ≠ addr i y := by
  intro e
  have := congrArg (fun z => (left z).length) e
  simp only [addr, left_encode, List.length_replicate] at this
  exact h this.symm

/-- A prescribed column that agrees on the short words can be installed
without disturbing the original cylinder. -/
private theorem install {i n : Nat} {G U : Lang} (h : Box n (col i G) U) :
    ∃ S, Box n G S ∧ col i S = U := by
  let S : Lang := fun z => if z = addr i (right z) then U (right z) else G z
  refine ⟨S, ?_, ?_⟩
  · intro z hz
    unfold S
    split
    · rename_i e
      have hl := congrArg List.length e
      rw [addr_length] at hl
      exact (h (right z) (by omega)).trans (congrArg G e.symm)
    · rfl
  · funext x
    simp [col, S, addr]

private theorem col_box {i n m : Nat} {G S : Lang}
    (size : 2 * (i + n) + 2 ≤ m) (h : Box m G S) : Box n (col i G) (col i S) := by
  intro x hx
  apply h
  rw [addr_length]
  omega

private theorem sum_box {n : Nat} {X Y X' Y' : Lang}
    (h : Box n X X') (k : Box n Y Y') : Box n (sumL X Y) (sumL X' Y') := by
  intro z hz
  match z with
  | [] => rfl
  | false :: w => exact h w (Nat.lt_of_succ_lt hz)
  | true :: w => exact k w (Nat.lt_of_succ_lt hz)

private def others (B : Lang) (j k l : Nat) (G : Lang) : Lang :=
  sumL B (sumL (col j G) (sumL (col k G) (col l G)))

private theorem others_box (B : Lang) (j k l n : Nat) {G S : Lang}
    (h : Box (2 * (j + k + l + n) + 2) G S) :
    Box n (others B j k l G) (others B j k l S) :=
  sum_box (fun _ _ => rfl) (sum_box (col_box (by omega) h)
    (sum_box (col_box (by omega) h) (col_box (by omega) h)))

private theorem fresh {i j k l : Nat} (hj : i ≠ j) (hk : i ≠ k) (hl : i ≠ l)
    (B G : Lang) (n : Nat) :
    ∃ S w, Box n G S ∧ others B j k l S = others B j k l G ∧ col i S w ≠ col i G w := by
  let w := List.replicate n false
  let q := addr i w
  let S : Lang := fun z => if z = q then !(G q) else G z
  have unchanged (r : Nat) (hr : i ≠ r) : col r S = col r G := by
    funext x
    exact if_neg (addr_ne hr x w)
  refine ⟨S, w, ?_, ?_, ?_⟩
  · intro z hz
    apply if_neg
    intro e
    subst z
    simp only [q, w, addr_length, List.length_replicate] at hz
    omega
  · rw [others, others, unchanged j hj, unchanged k hk, unchanged l hl]
  · simp [col, S, q]

/-- A thin exceptional set for a single column remains thin in the full
product, since every sufficiently small change of that column lifts. -/
private theorem thin_col {P : Lang → Prop} (h : Thin P) (i : Nat) :
    Thin (fun G => P (col i G)) := by
  intro n G
  obtain ⟨m, U, hnm, hu, avoidU⟩ := h n (col i G)
  obtain ⟨S, hs, he⟩ := install hu
  refine ⟨2 * (i + m) + 2, S, by omega, hs, ?_⟩
  intro V hv
  apply avoidU (col i V)
  rw [← he]
  exact col_box (Nat.le_refl _) hv

/-- At a point where the computation works, flip a fresh answer and
preserve a finite witness to the old output. -/
private theorem thin_independent (B : Lang) (i j k l e : Nat) :
    Thin (fun G => i ≠ j ∧ i ≠ k ∧ i ≠ l ∧
      Computes e (others B j k l G) (col i G)) := by
  intro n G
  by_cases h : ∃ U, Box n G U ∧ i ≠ j ∧ i ≠ k ∧ i ≠ l ∧
      Computes e (others B j k l U) (col i U)
  · obtain ⟨U, hu, hj, hk, hl, ok⟩ := h
    obtain ⟨S, w, hs, same, flip⟩ := fresh hj hk hl B U n
    have said : Says e (others B j k l S) w (col i U w) := by
      rw [same]
      exact (ok _ _).mpr rfl
    obtain ⟨r, hr⟩ := local_says said
    let m := n + (addr i w).length + 1 + (2 * (j+k+l+r) + 2)
    refine ⟨m, S, by unfold m; omega, fun z hz => (hs z hz).trans (hu z hz), ?_⟩
    rintro V hv ⟨_, _, _, works⟩
    have agree := others_box B j k l r (G := S) (S := V)
      (fun z hz => hv z (by unfold m; omega))
    have result := (works _ _).mp (hr _ agree)
    exact flip ((hv (addr i w) (by unfold m; omega)).symm.trans result)
  · exact ⟨n, G, Nat.le_refl _, fun _ _ => rfl, fun V hv bad => h ⟨V, hv, bad⟩⟩

private theorem thin_meet (X W : Lang) (i e : Nat) :
    Thin (fun G => ¬ R W X ∧ Computes e (sumL X (col i G)) W) := by
  by_cases h : R W X
  · exact fun n G => ⟨n, G, Nat.le_refl _, fun _ _ => rfl, fun _ _ bad => bad.1 h⟩
  · intro n G
    obtain ⟨m, U, hm, hu, good⟩ := thin_col (cone h e) i n G
    exact ⟨m, U, hm, hu, fun V hv bad => good V hv bad.2⟩

private theorem avoid_five (P : Nat → Nat → Nat → Nat → Nat → Lang → Prop)
    (h : ∀ i j k l e, Thin (P i j k l e)) : ∃ G, ∀ i j k l e, ¬ P i j k l e G := by
  let Q (n : Nat) :=
    let (i, a) := unpair n
    let (j, b) := unpair a
    let (k, c) := unpair b
    let (l, e) := unpair c
    P i j k l e
  obtain ⟨G, hg⟩ := avoid Q (fun _ => h _ _ _ _ _)
  refine ⟨G, ?_⟩
  intro i j k l e
  simpa only [Q, unpair_joinNat] using
    hg (joinNat i (joinNat j (joinNat k (joinNat l e))))

/-- The zeroth rows impose the intersection requirements for the
countably many pairs below B. Successor rows impose independence. -/
private noncomputable def forbidden (B : Lang) : Nat → Nat → Nat → Nat → Nat → Lang → Prop
  | 0, j, k, l, e, G =>
      ¬ R (below B l) (below B k) ∧ Computes e (sumL (below B k) (col j G)) (below B l)
  | i+1, j, k, l, e, G =>
      i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ Computes e (others B j k l G) (col i G)

theorem markers (b : D) : ∃ c, Markers b c := by
  obtain ⟨B, rfl⟩ := ord.exists_deg b
  have small (i j k l e : Nat) : Thin (forbidden B i j k l e) := by
    cases i with
    | zero => exact thin_meet (below B k) (below B l) j e
    | succ i => exact thin_independent B i j k l e
  obtain ⟨G, safe⟩ := avoid_five (forbidden B) small
  refine ⟨fun i => deg (col i G), ?_, ?_⟩
  · intro i j k l hij hik hil h
    obtain ⟨e, he⟩ := numbered.mp (show R (col i G) (others B j k l G) from h)
    exact safe (i+1) j k l e ⟨hij, hik, hil, he⟩
  · intro i x w
    obtain ⟨X, rfl⟩ := ord.exists_deg x
    obtain ⟨W, rfl⟩ := ord.exists_deg w
    change R X B → R W B → R W (sumL X (col i G)) → R W X
    intro hx hw hr
    obtain ⟨k, rfl⟩ := below_surj hx
    obtain ⟨l, rfl⟩ := below_surj hw
    obtain ⟨e, he⟩ := numbered.mp hr
    exact Classical.byContradiction fun h => safe 0 i k l e ⟨h, he⟩

end Robust.Coding
