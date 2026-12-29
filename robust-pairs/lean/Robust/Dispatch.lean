import Robust.Recursive
import Robust.ValueFP
import Robust.Feed
import Robust.StackProbe

/-! # The interpreter as a sequence of calls and returns -/
namespace Robust.Low.Sim
open VM

abbrev Reply := Bool × Value × Word
abbrev State := (Nat × Nat × Value × Word) × (Nat × Nat × Value × Word) × Reply
abbrev Act := Action State Reply

def frame (b e : Nat) (v : Value) (h : Word) (j i : Nat) (u : Value) (w : Word)
    (z : Reply := default) : State := ((b,e,v,h),(j,i,u,w),z)
def start (b e : Nat) (v : Value) (h : Word) := frame b e v h 0 0 blank []
def resume (p : State × Reply) : State := (p.1.1,p.1.2.1,p.2)
def ret (v : Value) (h : Word) : Act := finish (true,v,h)
def more (b e : Nat) (v : Value) (h : Word) (c : State) : Act := call (start b e v h) c
def pass (b e : Nat) (v : Value) (h : Word) : Act :=
  more b e v h (frame 0 0 blank [] 3 0 blank [])

def subAsk (r a : Nat) (v : Value) (h : Word) (i : Nat) (w : Word) : Act :=
  let c := frame r a v h 6 i blank w
  if i = 0 then call (frame v.snd.asNum (unpair a).1 v.fst w 11 0 blank []) c
  else more (ticks v.fst.asNum v.snd.fst.asWord r - 1) (unpair v.fst.asNum).1
    (.word v.snd.fst.asWord) w c

def subAnswer (r a : Nat) (v : Value) (h : Word) (i : Nat) (w : Word) (z : Reply) : Act :=
  if z.1 then ret (if i = 0 then z.2.1 else .opt (some z.2.1.asBit)) h
  else more r (if i = 0 then (unpair a).2 else a) (.word z.2.2) h (frame r a v h 7 i blank w)

def subAgain (r a : Nat) (v : Value) (i : Nat) (w : Word) (z : Reply) : Act :=
  if z.1 then subAsk r a v z.2.2 i (w ++ [z.2.1.asBit]) else finish z

def loopAct (r a : Nat) (v : Value) (h : Word) (i k : Nat) (s : Value) : Act :=
  if k = 0 then pass r (unpair (unpair a).2).1 (.pair v s) h
  else more r (unpair a).1 (.pair v (.pair (.num i) s)) h
    (frame r a v [] 10 i (.num (k-1)) [])

def loopFuel (r a : Nat) (v : Value) (z : Reply) : Act :=
  if z.1 then
    if z.2.1.asNum ≤ r then
      more r (unpair (unpair (unpair a).2).2).1 v z.2.2
        (frame r a v [] 9 z.2.1.asNum blank [])
    else ret blank z.2.2
  else finish z

def loopInit (r a : Nat) (v : Value) (k : Nat) (z : Reply) : Act :=
  if z.1 then loopAct r a v z.2.2 0 k z.2.1 else finish z

def loopNext (r a : Nat) (v : Value) (i : Nat) (u : Value) (z : Reply) : Act :=
  if z.1 then
    if z.2.1.fst.asBit then ret z.2.1.snd.fst z.2.2
    else loopAct r a v z.2.2 (i+1) u.asNum z.2.1.snd.snd
  else finish z

def raw (t e : Nat) (v : Value) (h : Word) : Act :=
  let z := (stackTree e v.asWord t).feed h
  finish (z.1,.opt z.2.1,z.2.2)

def initial (r tag a : Nat) (v : Value) (h : Word) : Act :=
  let f := (unpair a).1
  let g := (unpair a).2
  match tag with
  | 0 => ret (atom f g r v) h
  | 1 => ret v h
  | 2 => more r f v h (frame r g v [] 1 0 blank [])
  | 3 => more r g v h (frame r f v [] 4 3 blank [])
  | 4 => more r f v h (frame r g v [] 4 4 blank [])
  | 5 => more r f v h (frame r g v [] 4 5 blank [])
  | 6 => more r f v h (frame r g v [] 4 6 blank [])
  | 7 => if h.isEmpty then finish (false,blank,v.asWord) else ret (.bit (h.headD false)) h.tail
  | 8 => if v.fst.asWord.length + v.snd.asNum ≤ r then subAsk r a v h 0 [] else ret blank h
  | 9 => if ticks a v.fst.asWord r ≤ r then
      more (ticks a v.fst.asWord r - 1) f (.word v.fst.asWord) v.snd.asWord.reverse
        (frame 0 0 blank h 5 0 blank [])
    else ret (.pair (.bit true) (.word [false])) h
  | 10 => if ticks v.fst.asNum v.snd.fst.asWord v.snd.snd.asNum ≤ v.snd.snd.asNum
      then subAsk r a v h 1 [] else ret (.opt none) h
  | _ => more r (unpair (unpair g).2).2 v h (frame r a v [] 8 0 blank [])

def bindNext (r a : Nat) (v : Value) (i : Nat) (z : Reply) : Act :=
  let q := z.2.1
  let h := z.2.2
  let c := (unpair a).1
  let d := (unpair a).2
  if z.1 then
    if i = 3 then pass r a q h
    else if i = 4 then pass r (if q.asBit then c else d) v h
    else if i = 5 then
      if q.asWord.isEmpty then pass r c v h
      else pass r d (.pair v (.pair (.bit (q.asWord.headD false)) (.word q.asWord.tail))) h
    else if q.asOpt.isSome then pass r d (.pair v (.bit (q.asOpt.getD false))) h
    else pass r c v h
  else finish z

def stage (j b e : Nat) (v : Value) (h : Word) (i : Nat) (u : Value) (w : Word) (z : Reply) : Act :=
  match j with
  | 0 =>
    if b = 0 then ret blank h
    else if e ≤ share b then
      if v.mass ≤ share b then initial (share b) (unpair e).1 (unpair e).2 v h
      else ret blank h
    else ret blank h
  | 1 => if z.1 then more b e v z.2.2 (frame 0 0 blank [] 2 0 z.2.1 []) else finish z
  | 2 => if z.1 then ret (.pair u z.2.1) z.2.2 else finish z
  | 3 => finish z
  | 4 => bindNext b e v i z
  | 5 => ret (.pair (.bit z.1) (.word (if z.1 then [z.2.1.asBit] else z.2.2))) h
  | 6 => subAnswer b e v h i w z
  | 7 => subAgain b e v i w z
  | 8 => loopFuel b e v z
  | 9 => loopInit b e v i z
  | 10 => loopNext b e v i u z
  | _ => raw b e v h

def op (x : State) : Act :=
  stage x.2.1.1 x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1.2.1
    x.2.1.2.2.1 x.2.1.2.2.2 x.2.2

@[simp] theorem op_frame (j b e : Nat) (v : Value) (h : Word) (i : Nat) (u : Value)
    (w : Word) (z : Reply) :
    op (frame b e v h j i u w z) = stage j b e v h i u w z := rfl

@[simp] theorem resume_frame (j b e : Nat) (v : Value) (h : Word) (i : Nat) (u : Value)
    (w : Word) (z z' : Reply) :
    resume (frame b e v h j i u w z',z) = frame b e v h j i u w z := rfl

end Robust.Low.Sim
