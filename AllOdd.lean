import OddLink
import Pages

/-!
All odd integers in OEIS A284343 (i), with the odd part of A273432 (i)
and a reduction of the unrestricted target to a bounded even problem.
-/
namespace PowerEight

theorem allOdd {n c : ℕ} (ho : n%2=1) (hc : Coeff c) : Good n c :=
  odd_of_table Fan.Lane.Shore.Scan.tested ho hc

/-- OEIS A284343 (i) with its quantifier restricted to odd numbers. -/
theorem odd_statement :
    ∀ c : ℕ, c=1 ∨ c=2 ∨ c=4 → ∀ n : ℕ, n%2=1 →
      ∃ x y z w : ℕ, y≤z ∧ x^2+y^2+z^2+w^2=n ∧
        ((c:ℤ)*(2*x+y-z)=0 ∨ ∃ j : ℕ, (c:ℤ)*(2*x+y-z)=8^j) :=
  fun _ hc _ ho => allOdd ho hc

/-- This discharges the earlier named subproblem, including every size. -/
theorem odd_case_done : OddCase := fun _ ho _ _ _ hc => allOdd ho hc

/-- The odd part of OEIS A273432 (i). -/
theorem odd_cubes {n : ℕ} {c : ℤ} (ho : n%2=1)
    (hc : c ∈ ({1,2,4} : Finset ℤ)) :
    ∃ x y z w : ℕ, y ≤ z ∧ n = x^2 + y^2 + z^2 + w^2 ∧
      ∃ m : ℕ, c * (2 * (x:ℤ) + y - z) = (m:ℤ)^3 := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hc
  obtain ⟨x,y,z,w,le,h,g⟩ := allOdd ho (c:=c.toNat) (by unfold Coeff;omega)
  rw [Int.toNat_of_nonneg (by omega : 0≤c)] at g
  refine ⟨x,y,z,w,le,h.symm,?_⟩
  rcases g with g|⟨j,e⟩
  · exact ⟨0,by simpa using g⟩
  · refine ⟨2^j,?_⟩
    rw [e];push_cast;rw [← pow_mul,mul_comm,pow_mul];rfl

/-- Doubling the four coordinates preserves the result after cycling c. -/
theorem odd_times_four_pow {n c : ℕ} (ho : n%2=1) (hc : Coeff c) (a : ℕ) :
    Good (4^a*n) c := by
  induction a generalizing c with
  | zero => simpa using allOdd ho hc
  | succ a ih =>
    rw [pow_succ',mul_assoc]
    rcases hc with rfl|rfl|rfl
    · exact scale_two 1 2 0 (by decide) (ih (c:=2) (by unfold Coeff;decide))
    · exact scale_two 2 4 0 (by decide) (ih (c:=4) (by unfold Coeff;decide))
    · exact scale_two 4 1 1 (by decide) (ih (c:=1) (by unfold Coeff;decide))

/-- The surviving inputs of the older reduction, now entirely even. -/
def EvenRemainder (m c : ℕ) :=
  100000000 ≤ m ∧ m%16=10 ∧ m<Cutoff ∧
  ¬Wide.Five (6*(m:ℤ)-(required c)^2) ∧
  ¬Fan.P11.Split (6*(m:ℤ)-(required c)^2) ∧
  (∀ p : ℕ, p%2=1 → p≠1 → ¬(p:ℤ)^2 ∣ 6*(m:ℤ)-(required c)^2) ∧
  ¬PrimeCase (6*(m:ℤ)-(required c)^2)

theorem fails_even {n c : ℕ} (hc : Coeff c) (no : ¬Good n c) :
    ∃ a m d : ℕ, n=4^a*m ∧ Coeff d ∧ EvenRemainder m d ∧ ¬Good m d := by
  obtain ⟨a,m,d,e,f,t,⟨_,s⟩,p,_⟩ := descent11 hc no
  have l : 100000000 ≤ m := le_of_not_gt fun u => t (verified100 u f)
  rcases s with s|⟨h,k,x,y,z⟩
  · exact (t (allOdd s.1 f)).elim
  · exact ⟨a,m,d,e,f,⟨l,h,k,x,y,z,p h⟩,t⟩

theorem only_even_left : Target ↔
    ∀ m c : ℕ, Coeff c → EvenRemainder m c → Cone m (required c) := by
  constructor
  · exact fun t m c hc h => (shifted_iff h.2.1 hc).mp (t c hc m)
  intro h c hc n
  by_contra e
  obtain ⟨_,m,d,_,f,r,t⟩ := fails_even hc e
  exact t ((shifted_iff r.2.1 f).mpr (h m d f r))

#print axioms allOdd
#print axioms odd_statement
#print axioms odd_case_done
#print axioms odd_cubes
#print axioms odd_times_four_pow
#print axioms fails_even
#print axioms only_even_left

end PowerEight
