import Sections
import HostTerm
import ConNF.NF.NFUArith

open Filter
noncomputable section
namespace NFTransfer

/-- There are towers of every standard height along u. -/
structure Bundle where
  J : Type
  u : Ultrafilter J
  H : J → Host
  T : ∀ j, (H j).Tower
  l : ∀ j, ℕ → (H j).W
  grow : ∀ m n, m < n → ∀ᶠ j in u, (T j).flat.Lt (l j m) (l j n)

/-- Arithmetic of each host with the same source model as coordinate system. -/
structure Calib {V : Type} [Nonempty V] (M : NFUCut.Model V) [Fact M.Infinity] (B : Bundle) where
  num : ∀ j, M.Num → (B.H j).W
  ar : ∀ j, (B.H j).Arith M.expN (num j)

end NFTransfer
