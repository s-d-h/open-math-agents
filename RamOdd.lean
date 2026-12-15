import RamLink
import RamTree
import RamGeo

namespace PowerEight
open Fan.Lane.Weave

theorem odd_ram11 {n : ℕ} {t : ℤ} (ho : n%2=1) (ht : 0<t) (h3 : t%3≠0)
    (h5 : 5 ∣ 6*(n:ℤ)-t^2) (h11 : Fan.Lane.Grid.Split11 (6*(n:ℤ)-t^2))
    (hn : 100000000 ≤ n) (hi : 100*t^2 < 6*(n:ℤ)) : Cone n t :=
  Ramified.ram_cone Num.Ram.allGeo Num.Ram.allTree Num.Ram.first
    OMAmo302465R1H1Legendre.legendre_three_squares ho ht h3 h5 h11 hn hi

#print axioms odd_ram11
end PowerEight
