import WeaveLink
import GeoFull
import ProofFull

namespace PowerEight
open Fan.Lane.Weave

/-- The odd cases with n mod 5 equal to 0, 2 or 3. -/
theorem odd_split5 {n c : ℕ} (ho : n%2=1) (hc : Coeff c) (h1 : n%5≠1) (h4 : n%5≠4) :
    Good n c :=
  split_odd Num.full (B:=Num.stock) ⟨Num.checked,Num.rootKey⟩ ho hc h1 h4

#print axioms odd_split5
end PowerEight
