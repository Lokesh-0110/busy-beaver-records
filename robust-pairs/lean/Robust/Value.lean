import Robust.Growth

/-!
# Values and elementary instructions of the clocked interpreter

The interpreter accepts arbitrary program indices, so projections have
defaults on malformed inputs. Compiled code applies them to the shapes
specified by the source operations.
-/
namespace Robust.VM

inductive Value where
  | bit (b : Bool)
  | word (w : Word)
  | num (n : Nat)
  | opt (b : Option Bool)
  | pair (x y : Value)
  deriving Repr, DecidableEq

namespace Value

def fst : Value → Value
  | .pair x _ => x
  | _ => .num 0

def snd : Value → Value
  | .pair _ y => y
  | _ => .num 0

def asBit : Value → Bool
  | .bit b => b
  | _ => false

def asWord : Value → Word
  | .word w => w
  | _ => []

def asNum : Value → Nat
  | .num n => n
  | _ => 0

def asOpt : Value → Option Bool
  | .opt b => b
  | _ => none

def width : Value → Nat
  | .bit _ => 1
  | .word w => w.length
  | .num n => n
  | .opt _ => 2
  | .pair x y => x.width + y.width

/-- Charge a tag at every node, including empty words and zero counters. -/
def mass : Value → Nat
  | .bit _ => 2
  | .word w => w.length + 1
  | .num n => n + 1
  | .opt _ => 3
  | .pair x y => x.mass + y.mass + 1

@[simp] theorem fst_pair (x y : Value) : (pair x y).fst = x := rfl
@[simp] theorem snd_pair (x y : Value) : (pair x y).snd = y := rfl
@[simp] theorem asBit_bit (b : Bool) : (bit b).asBit = b := rfl
@[simp] theorem asWord_word (w : Word) : (word w).asWord = w := rfl
@[simp] theorem asNum_num (n : Nat) : (num n).asNum = n := rfl
@[simp] theorem asOpt_opt (b : Option Bool) : (opt b).asOpt = b := rfl

end Value

def overhead : SortCode → Nat
  | .prod s t => overhead s + overhead t + 1
  | _ => 1

def ofShape : (s : SortCode) → s.denote → Value
  | .bit, b => .bit b
  | .word, w => .word w
  | .counter, n => .num n
  | .result, b => .opt b
  | .prod s t, p => .pair (ofShape s p.1) (ofShape t p.2)

def val {α : Type} [a : Data α] (x : α) : Value :=
  ofShape a.shape (cast a.represent x)

@[simp] theorem val_bit (b : Bool) : val b = .bit b := rfl
@[simp] theorem val_word (w : Word) : val w = .word w := rfl
@[simp] theorem val_num (n : Nat) : val n = .num n := rfl
@[simp] theorem val_opt (b : Option Bool) : val b = .opt b := rfl

@[simp] theorem val_pair {α β : Type} [a : Data α] [b : Data β] (x : α) (y : β) :
    val (x,y) = .pair (val x) (val y) := by
  cases a with
  | mk s hs =>
    cases b with
    | mk t ht =>
      subst α
      subst β
      rfl

theorem width_ofShape (s : SortCode) (x : s.denote) :
    (ofShape s x).width = s.width x := by
  induction s with
  | bit | word | counter | result => rfl
  | prod s t hs ht => simp [ofShape, Value.width, SortCode.width, hs, ht]

@[simp] theorem width_val {α : Type} [a : Data α] (x : α) :
    (val x).width = Data.width x :=
  width_ofShape a.shape (cast a.represent x)

theorem mass_ofShape (s : SortCode) (x : s.denote) :
    (ofShape s x).mass = s.width x + overhead s := by
  induction s with
  | bit | word | counter | result => rfl
  | prod s t hs ht =>
    simp only [ofShape, Value.mass, SortCode.width, hs, ht, overhead]
    omega

@[simp] theorem mass_val {α : Type} [a : Data α] (x : α) :
    (val x).mass = Data.width x + overhead a.shape :=
  mass_ofShape a.shape (cast a.represent x)

/-! ## Literal encodings -/

def bitCode (b : Bool) : Nat := if b then 1 else 0

def optCode : Option Bool → Nat
  | none => 0
  | some b => bitCode b + 1

def decodeOpt : Nat → Option Bool
  | 0 => none
  | n+1 => some (decide (n ≠ 0))

@[simp] theorem decodeOpt_optCode (b : Option Bool) : decodeOpt (optCode b) = b := by
  match b with
  | none | some true | some false => rfl

/-- Zero terminates a word. The even and odd successors of the tail
code doubled distinguish the two possible leading bits. -/
def wordCode : Word → Nat
  | [] => 0
  | b :: w => 2 * wordCode w + bitCode b + 1

private def decodeAux : Nat → Nat → Word
  | 0, _ => []
  | _ + 1, 0 => []
  | k + 1, n + 1 => decide (n % 2 = 1) :: decodeAux k (n / 2)

def decodeWord (n : Nat) : Word := decodeAux n n

theorem decodeWord_length (n : Nat) : (decodeWord n).length ≤ n := by
  suffices h : ∀ k m, (decodeAux k m).length ≤ k from h n n
  intro k
  induction k with
  | zero => exact fun _ => Nat.le_refl _
  | succ k ih =>
    rintro (_ | m)
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (ih (m / 2))

@[simp] theorem decodeWord_wordCode (w : Word) : decodeWord (wordCode w) = w := by
  suffices h : ∀ k, wordCode w ≤ k → decodeAux k (wordCode w) = w from
    h _ (Nat.le_refl _)
  induction w with
  | nil =>
    rintro (_ | k) _ <;> rfl
  | cons b w ih =>
    intro k bound
    simp only [wordCode] at bound ⊢
    cases k with
    | zero => omega
    | succ k =>
      have div : (2 * wordCode w + bitCode b) / 2 = wordCode w := by
        cases b <;> simp only [bitCode, if_true, Bool.false_eq_true, if_false] <;> omega
      have mod : decide ((2 * wordCode w + bitCode b) % 2 = 1) = b := by
        cases b <;> simp [bitCode] <;> omega
      rw [decodeAux, div, mod, ih k (by omega)]

/-! ## Instructions without oracle calls -/

/-- The first four tags load literals. For power and encoding the argument
is the exponent and the padding length respectively. Powers saturate at
the machine's cap, even if the program contains a large exponent. -/
def atom (tag arg cap : Nat) (v : Value) : Value :=
  match tag with
  | 0 => .bit (decide (arg ≠ 0))
  | 1 => .word (decodeWord arg)
  | 2 => .num arg
  | 3 => .opt (decodeOpt arg)
  | 4 => v.fst
  | 5 => v.snd
  | 6 => .opt (some v.asBit)
  | 7 => .num (v.fst.asNum + v.snd.asNum)
  | 8 => .word (List.replicate v.asNum false)
  | 9 => .bit (decide (v.fst.asNum ≤ v.snd.asNum))
  | 10 => .bit (decide (v.fst.asNum = v.snd.asNum))
  | 11 => .num (v.asNum / 4)
  | 12 => .num (v.asNum % 4)
  | 13 => .num v.asNum.log2
  | 14 => .num (capPow (v.asWord.length + 2) arg cap)
  | 15 => .num v.asWord.length
  | 16 => .word (v.fst.asBit :: v.snd.asWord)
  | 17 => .bit (decide (v.fst.asWord = v.snd.asWord))
  | 18 => .word (encode v.fst.asWord v.snd.asWord arg)
  | 19 => .word (left v.asWord)
  | 20 => .word (right v.asWord)
  | 21 => .word ((words v.fst.asNum).getD v.snd.asNum [])
  | 22 => .num (words v.asNum).length
  | 23 => .num v.asNum.pred
  | _ => .bit false

@[simp] theorem atom_bit (b : Bool) (cap : Nat) (v : Value) :
    atom 0 (bitCode b) cap v = .bit b := by cases b <;> rfl

@[simp] theorem atom_word (w : Word) (cap : Nat) (v : Value) :
    atom 1 (wordCode w) cap v = .word w := by simp [atom]

@[simp] theorem atom_num (n cap : Nat) (v : Value) :
    atom 2 n cap v = .num n := rfl

@[simp] theorem atom_opt (b : Option Bool) (cap : Nat) (v : Value) :
    atom 3 (optCode b) cap v = .opt b := by simp [atom]

theorem atom_pow (k cap : Nat) (w : Word) (h : clock k w ≤ cap) :
    atom 14 k cap (val w) = val (clock k w) := by
  change Value.num (capPow (w.length + 2) k cap) = .num (clock k w)
  unfold clock at h ⊢
  rw [capPow_eq, Nat.min_eq_right h]

theorem Value.mass_fst_le (v : Value) : v.fst.mass ≤ v.mass := by
  cases v <;> simp [fst, mass] <;> omega

theorem Value.mass_snd_le (v : Value) : v.snd.mass ≤ v.mass := by
  cases v <;> simp [snd, mass] <;> omega

theorem Value.num_le_mass (v : Value) : v.asNum ≤ v.mass := by
  cases v <;> simp [asNum, mass]

theorem Value.word_le_mass (v : Value) : v.asWord.length ≤ v.mass := by
  cases v <;> simp [asWord, mass]

theorem Value.words_le_mass (v : Value) : v.fst.asWord.length + v.snd.asWord.length ≤ v.mass := by
  cases v with
  | pair a b =>
    exact Nat.le_trans (Nat.add_le_add a.word_le_mass b.word_le_mass) (Nat.le_succ _)
  | _ => exact Nat.zero_le _

/-- This bound applies even to an arbitrary tag, argument and input shape.
The only dependence on a variable exponent is through the clock cap. -/
theorem mass_atom (tag arg cap : Nat) (v : Value) :
    (atom tag arg cap v).mass ≤ 2 * v.mass + arg + cap + 3 := by
  have hw := v.word_le_mass
  have hs := v.words_le_mass
  have hn := v.num_le_mass
  have hl := v.mass_fst_le
  have hr := v.mass_snd_le
  have hn₁ := v.fst.num_le_mass
  have hn₂ := v.snd.num_le_mass
  have hd := decodeWord_length arg
  have hv := Nat.div_le_self v.asNum 4
  have hg := Nat.log2_le_self v.asNum
  have hp := Nat.min_le_left cap ((v.asWord.length + 2) ^ arg)
  have hlw := splitMark_width v.asWord
  have hrw := splitMark_width (splitMark v.asWord).2
  have hget := words_getD_width v.fst.asNum v.snd.asNum
  have hc := words_length v.asNum
  unfold atom
  split <;>
    (try simp only [Value.mass, List.length_replicate, List.length_cons, encode_length,
      capPow_eq, left, right, Nat.pred_eq_sub_one]) <;> omega

end Robust.VM
