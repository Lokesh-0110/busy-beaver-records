import Robust.ClassicDegrees
import Robust.Normal
import Robust.Number

/-!
# Ordinary Turing degrees

A relative enumerable predicate has a polynomial verifier and a word
witness of arbitrary length. This presentation lets us compose searches
and prove transitivity before passing to the quotient. The equivalence
with deterministic multitape oracle machines is stated in Transfer.lean.
-/

namespace Robust.Coding

abbrev R := TRed VM.library
abbrev F := Fast VM.library

def CE (Y : Lang) (P : Word → Prop) : Prop :=
  ∃ v : Word × Word → Bool, F Y v ∧ ∀ x, P x ↔ ∃ w, v (x,w) = true

def Box (n : Nat) (G U : Lang) := ∀ w : Word, w.length < n → U w = G w

theorem CE.unary {Y : Lang} {P : Word → Prop} (h : CE Y P) :
    ∃ v : Lang, F Y v ∧ ∀ x, P x ↔ ∃ t, v (encode x (List.replicate t false) 0) = true := by
  obtain ⟨v,hv,s⟩ := h
  refine ⟨fun z => (words (right z).length).any (fun w => v (left z,w)),
    .anyW (.comp .len .rightW) (.comp hv (.pair (.comp .leftW .fst) .snd)), ?_⟩
  intro x
  simp only [left_encode, right_encode, List.length_replicate, List.any_eq_true, s]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨n,hn⟩ := words_cover w
    exact ⟨n,w,hn n (Nat.le_refl _),hw⟩
  · rintro ⟨_,w,_,hw⟩
    exact ⟨w,hw⟩

theorem of_ce {X Y : Lang} (h : ∀ b, CE Y (fun x => X x = b)) : R X Y := by
  obtain ⟨u,hu,s⟩ := (h true).unary
  obtain ⟨v,hv,t⟩ := (h false).unary
  exact (search_iff _ _ _).mp ⟨u,v,hu,hv,s,t⟩

theorem re_true {X Y : Lang} (h : R X Y) : CE Y (fun x => X x = true) := by
  obtain ⟨v,_,hv,_,s,_⟩ := (search_iff _ _ _).mpr h
  refine ⟨fun z => v (encode z.1 (List.replicate z.2.length false) 0),
    .comp hv (.comp (.enc 0) (.pair .fst (.comp .pad (.comp .len .snd)))), ?_⟩
  intro x
  simp only [s]
  exact ⟨fun ⟨t,ht⟩ => ⟨List.replicate t false, by simpa using ht⟩,
    fun ⟨w,hw⟩ => ⟨w.length,hw⟩⟩

theorem transR {X Y Z : Lang} (h : R X Y) (k : R Y Z) : R X Z := by
  obtain ⟨yes,no,fy,fn,sy,sn⟩ := (search_iff _ _ _).mpr h
  have aux (v : Lang) (f : F Y v) :
      CE Z (fun x => ∃ t, v (encode x (List.replicate t false) 0) = true) := by
    obtain ⟨u,hu,e⟩ := re_true (TRed.pre VM.adequate f k)
    refine ⟨fun z => u (encode z.1 (List.replicate (left z.2).length false) 0, right z.2),
      .comp hu (.pair (.comp (.enc 0) (.pair .fst (.comp .pad (.comp .len
        (.comp .leftW .snd))))) (.comp .rightW .snd)), ?_⟩
    intro x
    simp only [e]
    constructor
    · rintro ⟨t,w,hw⟩
      exact ⟨encode (List.replicate t false) w 0, by simpa using hw⟩
    · rintro ⟨z,hz⟩
      exact ⟨(left z).length,right z,hz⟩
  apply of_ce
  intro b
  cases b
  · simp only [sn]
    exact aux no fn
  · simp only [sy]
    exact aux yes fy

def ord : DegreeOrder R sumL where
  refl _ := .of_PRed .ask
  trans := transR
  lub A B _ := ⟨fun h => ⟨TRed.pre VM.adequate (fast_left A B) h, TRed.pre VM.adequate (fast_right A B) h⟩,
    fun h => TRed.sum h.1 h.2⟩

abbrev D := ord.Degree
abbrev deg := ord.deg
abbrev le := ord.le
abbrev sup := ord.sup

def Markers (b : D) (c : Nat → D) :=
  (∀ i j k l, i ≠ j → i ≠ k → i ≠ l → ¬ le (c i) (sup b (sup (c j) (sup (c k) (c l))))) ∧
  (∀ i x w, le x b → le w b → le w (sup x (c i)) → le w x)

def Hit (g h x : D) : Prop :=
  ∃ w, le w (sup x g) ∧ le w (sup x h) ∧ ¬ le w x

structure Code where
  b : D
  g : D
  h : D

def Picks (p : Code) (x : D) :=
  le x p.b ∧ Hit p.g p.h x ∧ ∀ y, le y x → Hit p.g p.h y → le x y

def ACodes : Prop := ∀ a : Nat → D, (∀ i j, le (a i) (a j) → a i = a j) →
  ∃ p, ∀ x, Picks p x ↔ ∃ i, a i = x

def Bounds : Prop := ∀ a : Nat → D, ∃ b, ∀ i, le (a i) b

end Robust.Coding
