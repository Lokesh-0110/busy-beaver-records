import Robust.Atoms
import Robust.Composite
import Robust.LoopCompiler

/-!
# The numbering theorem

For every derivation, obtain a finite program index and a polynomial
allowance which suffices pointwise. Increase this polynomial to a single
power clock, reserving one extra turn for the final answer. This proves
adequacy of the concrete numbering with no implementation premise.
-/

namespace Robust.VM
open Data (width)
variable {D : Lang}

theorem real_finite (F : Lang) (n : Nat) (h : ∀ w : Word, n ≤ w.length → F w = false) :
    Realizes D F := by
  induction n generalizing F with
  | zero =>
    rw [show F = fun _ => false from funext fun w => h w (Nat.zero_le _)]
    exact real_const _
  | succ n ih =>
    have sub (b : Bool) : Realizes D (fun w : Word => F (b :: w)) :=
      ih _ fun w hw => h _ (Nat.succ_le_succ hw)
    let Q := Word × Bool × Word
    have b₁ : PolyBound (fun z : Q => z.2) := by
      refine ⟨.arg, ?_⟩
      rintro ⟨x,y⟩
      rw [Data.width_pair]
      exact Nat.le_add_left _ _
    have b₂ : PolyBound (fun z : Q => z.2.2) := by
      refine ⟨.arg, ?_⟩
      rintro ⟨x,b,y⟩
      unfold Q at *
      simp only [Data.width_pair, Budget.eval]
      omega
    have tail : Realizes D (fun z : Q => z.2.2) := real_comp b₁ real_snd real_snd
    have branch : Realizes D (fun z : Q =>
        if z.2.1 then F (true::z.2.2) else F (false::z.2.2)) :=
      real_cond (real_comp b₁ real_fst real_snd)
        (real_comp (f := fun w => F (true :: w)) b₂ (sub true) tail)
        (real_comp (f := fun w => F (false :: w)) b₂ (sub false) tail)
    have trie := real_wordCase (p := fun w : Word => w)
      ⟨.arg, fun _ => Nat.le_refl _⟩ real_ident (real_const (F [])) branch
    have eq : (fun w : Word => match w with
      | [] => F []
      | b::t => if b then F (true::t) else F (false::t)) = F := by
      funext w
      cases w with
      | nil => rfl
      | cons b t => cases b <;> rfl
    rw [← eq]
    exact trie

theorem compile {α β : Type} [Data α] [Data β] {f : α → β}
    (hf : Fast library D f) : Realizes D f := by
  induction hf with
  | ident => exact real_ident
  | const b => exact real_const b
  | fst => exact real_fst
  | snd => exact real_snd
  | pair _ _ a b => exact real_pair a b
  | comp _ g a b => exact real_comp (g.polyBoundOf next_bound) a b
  | cond _ _ _ a b c => exact real_cond a b c
  | wordCase p _ _ a b c => exact real_wordCase (p.polyBoundOf next_bound) a b c
  | optCase p _ _ a b c => exact real_optCase (p.polyBoundOf next_bound) a b c
  | someB => exact real_someB
  | add => exact real_add
  | pad => exact real_pad
  | le => exact real_le
  | eqN => exact real_eqN
  | div4 => exact real_div4
  | mod4 => exact real_mod4
  | lg => exact real_lg
  | pow k => exact real_pow k
  | len => exact real_len
  | cons => exact real_cons
  | eqW => exact real_eqW
  | enc n => exact real_enc n
  | leftW => exact real_leftW
  | rightW => exact real_rightW
  | finite F n h => exact real_finite F n h
  | ask => exact real_ask
  | next e => exact real_next e
  | stack e _ a => exact real_stack e a
  | universal _ a => exact real_universal a
  | wordAt => exact real_wordAt
  | wordCount => exact real_wordCount
  | pred => exact real_pred
  | loop _ _ start n inc a b c d =>
    exact real_loop (start.polyBoundOf next_bound) (n.polyBoundOf next_bound) a b c d inc

theorem complete {X : Lang} (h : Fast library D X) : ∃ i, X = library.run i D := by
  obtain ⟨e,p,hp⟩ := compile h
  obtain ⟨k,hk⟩ := (Budget.add p (.fixed 1)).clock
  refine ⟨joinNat e k, ?_⟩
  funext x
  have r := hk x.length
  simp only [Budget.eval] at r
  rw [replay, tree, Tree.run_convert]
  simp only [price, unpair_joinNat, clock]
  exact (congrArg Value.asBit
    (hp x ((x.length+2)^k-1) (by rw [Data.width_word]; omega))).symm

theorem adequate : Adequate library where
  complete := complete
  sound D i w t b h := by
    rw [trial_eq] at h
    split at h
    · exact (Option.some.inj h).symm
    · contradiction
  eventual D i w := ⟨price i w, fun n h => by rw [trial_eq, if_pos h]⟩

end Robust.VM
