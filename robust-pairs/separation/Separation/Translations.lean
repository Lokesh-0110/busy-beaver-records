import Separation.Steps

/-!
# Varying a translation continuously with other oracles

We pull comeager sets back through open maps. In particular the paired
translation below is open even when the two masks depend on the extra
coordinates. This enables working on the product throughout.
-/
namespace Sep

variable {α β γ : Type} [Space α] [Space β] [Space γ]

theorem cont_bits {f : α → Real} (h : ∀ i, Cont (fun x => f x i)) : Cont f := by
  intro x n
  have e (i : Nat) := h i x n
  obtain ⟨m, hm⟩ := finiteBound n (fun i => Classical.choose (e i))
  exact ⟨m,fun y hy i hi => Classical.choose_spec (e i) y (ag_mono (Nat.le_of_lt (hm i hi)) hy)⟩

theorem cont_shift : Cont shift := fun _ n => ⟨n+1,fun _ h i hi => h (i+1) (by omega)⟩
theorem cont_tail (m : Nat) : Cont (tail m) :=
  fun _ n => ⟨m+n,fun _ h i hi => h (m+i) (by omega)⟩
theorem cont_pad (l : Nat) : Cont (pad l) := by
  intro x n
  refine ⟨n,fun y h i hi => ?_⟩
  change pad l x i = pad l y i
  simp only [pad]
  split
  · rfl
  · exact h _ (by omega)

theorem cont_vote (δ : Real) : Cont (vote δ) := by
  intro x n
  refine ⟨0,fun y h => ?_⟩
  change x = y at h
  subst y
  exact ag_refl _

theorem cont_enc (r : Nat) (δ : Real) : Cont (enc r δ) := by
  intro x n
  refine ⟨n,fun y h i hi => ?_⟩
  have e : x (i/r) = y (i/r) := h _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hi)
  simp only [enc,e]
  exact ag_refl _

theorem cont_query : Cont (fun x : Duo => query x.1 x.2) := by
  apply cont_bits
  intro i x n
  obtain ⟨m, hm⟩ := address_cont i x.2
  refine ⟨max m (addr i x.2 + 1), fun y hy => ?_⟩
  have e := hm y.2 (fun t ht => hy.2 t (by omega))
  change x.1 (addr i x.2) = y.1 (addr i y.2)
  rw [← e]
  exact hy.1 _ (by omega)

theorem cont_mix : Cont mix := (cont_shift.comp cont_fst).add cont_snd
theorem cont_key : Cont key := cont_fst.add cont_mix

theorem Spreads.comp {f : β → γ} {g : α → β} (hf : Spreads f) (hg : Spreads g) :
    Spreads (fun x => f (g x)) := by
  intro x n
  obtain ⟨m,hm⟩ := hg x n
  obtain ⟨l,hl⟩ := hf (g x) m
  refine ⟨l,fun z hz => ?_⟩
  obtain ⟨y,hy,rfl⟩ := hl z hz
  obtain ⟨x',hx',rfl⟩ := hm y hy
  exact ⟨x',hx',rfl⟩

theorem spreads_fst : Spreads (@Prod.fst α β) :=
  fun x n => ⟨n, fun y hy => ⟨(y,x.2),⟨hy,ag_refl _⟩,rfl⟩⟩

theorem Cont.spreads_of_involutive {f : α → α} (hf : Cont f) (e : ∀ x, f (f x) = x) :
    Spreads f := by
  intro x n
  obtain ⟨m,hm⟩ := hf (f x) n
  refine ⟨m, fun y hy => ⟨f y,?_,e y⟩⟩
  simpa only [e] using hm y hy

def translate (g : Duo) (T v : Real) : Duo := (add g.1 T, add g.2 v)

theorem undo (x y : Real) : add (add x y) y = x := by
  funext i
  simp [add,Bool.xor_assoc]

theorem pullTranslate {P : Duo → Prop} (h : Generic P) {T v : Duo → Real}
    (a : Cont T) (b : Cont v) :
    Generic (fun w : World => P (translate w.1 (T w.2) (v w.2))) := by
  let f (w : World) : World := (translate w.1 (T w.2) (v w.2),w.2)
  have hf : Cont f := (((cont_fst.comp cont_fst).add (a.comp cont_snd)).pair
    ((cont_snd.comp cont_fst).add (b.comp cont_snd))).pair cont_snd
  have he : ∀ x, f (f x) = x := by
    intro x
    simp [f, translate, undo]
  exact h.pull (cont_fst.comp hf) (spreads_fst.comp (hf.spreads_of_involutive he))

theorem pullAdd {P : Real → Prop} (h : Generic P) {T : Duo → Real} (a : Cont T) :
    Generic (fun w : World => P (add w.1.1 (T w.2))) :=
  pullTranslate (h.pull cont_fst spreads_fst) a (cont_const zero)

def Quiet (n : Nat) (x : Real) := ∀ i, i < n → x i = false

theorem Quiet.mono {n m : Nat} {x : Real} (h : Quiet n x) (le : m ≤ n) :
    Quiet m x := fun i hi => h i (by omega)

theorem Quiet.shift {n : Nat} {x : Real} (h : Quiet (n+1) x) :
    Quiet n (Sep.shift x) := fun i hi => h _ (by omega)

theorem Quiet.add {n : Nat} {x y : Real} (h : Quiet n x) (k : Quiet n y) :
    Quiet n (Sep.add x y) := by
  intro i hi
  simp [Sep.add, h i hi, k i hi]

theorem Quiet.agree {n : Nat} {x : Real} (h : Quiet n x) (y : Real) :
    ag n y (Sep.add y x) := by
  intro i hi
  change y i = (y i ^^ x i)
  simp [h i hi]

theorem Quiet.pad {n : Nat} {x : Real} (h : Quiet n x) (l : Nat) :
    Quiet n (Sep.pad l x) := by
  intro i hi
  unfold Sep.pad
  split
  · rfl
  · exact h _ (by omega)

theorem Quiet.enc {n r : Nat} {δ : Real} (h : Quiet n δ) (le : n ≤ r) (Z : Real) :
    Quiet n (Sep.enc r δ Z) := by
  intro i hi
  simp [Sep.enc, Nat.mod_eq_of_lt (show i < r by omega),h i hi]

theorem Quiet.vote {n : Nat} {δ : Real} (h : Quiet (n+1) δ) (b : Bool) :
    Quiet n (Sep.vote δ b) := by
  intro i hi
  simp [Sep.vote, h.shift i hi]

end Sep
