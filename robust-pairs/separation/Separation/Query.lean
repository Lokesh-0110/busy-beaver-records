import Separation.Base
import Separation.Counting

namespace Sep

def shift (x : Real) : Real := fun i => x (i+1)
def enc (r : Nat) (δ Z : Real) : Real := fun i => Z (i/r) && δ (i%r)
def query (X Y : Real) : Real := fun n => X (addr n Y)

def Fast (M : Model) := ∀ i, ∃ c : Nat, ∀ n x y, ag (tier (n+c)) x y →
  ag (tier n) (M.run i x) (M.run i y)

structure Rich (M : Model) : Prop where
  sh : ∀ x, M.le (shift x) x
  ask : ∀ r, 0 < r → ∀ δ X Y, M.le (enc r δ (query X Y)) (join X Y)
end Sep
