import Award
import Subtotal

namespace PowerEight
open Fan.Lane.Weave

theorem proved : Target := Fan.Arc.combine Num.fullBill
theorem last_even : ∀ n c : ℕ, Coeff c → EvenRemainder n c → Cone n (required c) :=
  only_even_left.mp proved
theorem cubes : CubeTarget := cubes_of_powers proved

#print axioms last_even
#print axioms proved
#print axioms cubes
end PowerEight

theorem OMA.solution :
    ∀ c : ℕ, c = 1 ∨ c = 2 ∨ c = 4 → ∀ n : ℕ, ∃ x y z w : ℕ, y ≤ z ∧
      x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      ((c : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, (c : ℤ) * (2 * x + y - z) = 8 ^ j) :=
  PowerEight.proved
#print axioms OMA.solution
