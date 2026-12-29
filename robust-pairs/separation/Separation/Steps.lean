import Separation.Query
import Separation.Meas
import Separation.Dense

namespace Sep

abbrev Duo := Real × Real
abbrev World := Duo × Duo

def zero : Real := fun _ => false
def pad (l : Nat) (x : Real) : Real := fun i => if i < l then false else x (i-l)
def vote (δ : Real) (b : Bool) : Real := fun i => b && shift δ i
def tail (n : Nat) (Z : Real) : Real := fun i => Z (n+i)
def mix (g : Duo) := add (shift g.1) g.2
def key (g : Duo) := add g.1 (mix g)

def Move (F p q : Real → Real) (g : Duo) (T v : Real) :=
  F (add g.1 (add (shift T) v)) =
  q (join (p (join (F (add g.1 T)) (F (add g.2 v)))) (F (key g)))

def Works (F p q : Real → Real) (r j : Nat) (δ : Real) (g : Duo) (Z : Real) :=
  F (add g.1 (enc r δ Z)) j = Z 0 ∧
  Move F p q g (enc r δ Z) (vote δ (Z 0)) ∧
  ∀ l, Move F p q g (pad (l+1) (enc r δ (shift Z))) zero

def Cost (p : Real → Real) (c : Nat) :=
  ∀ n x y, ag (tier (n+c)) x y → ag (tier n) (p x) (p y)

def Init (F a : Real → Real) (r : Nat) (δ : Real) (w : World) :=
  F (add w.1.1 (enc r δ (query w.2.1 w.2.2))) =
  a (join (F w.1.1) (join (F w.2.1) (F w.2.2)))

def Good (F p q a : Real → Real) (r j : Nat) (δ : Real) (w : World) :=
  Init F a r δ w ∧ ∀ m, Works F p q r j δ w.1 (tail m (query w.2.1 w.2.2))

end Sep
