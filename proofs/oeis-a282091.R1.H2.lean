import OMAReductions.R_oeis_a282091_R1

-- Dirichlet's proof of Legendre's theorem. Helpers and proof from the project.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e625c62f73a778ab94d76c67aaa1b8d9d5645ac8/proofs/oeis-a003679.R2.H1.lean#L36-L252 (via LTS Wiki)
namespace ThreeSquares

/-- The ternary form with coefficients `a b c` (squares) and `d e f` (halves of the mixed terms). -/
def Q (a b c d e f x y z : ℤ) : ℤ :=
  a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + 2 * d * y * z + 2 * e * x * z + 2 * f * x * y

/-- Every value of the form is a sum of three squares. -/
def P (a b c d e f : ℤ) : Prop :=
  ∀ x y z : ℤ, ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = Q a b c d e f x y z

theorem round_ex (f a : ℤ) (ha : 0 < a) : ∃ k : ℤ, -a ≤ 2 * (f + k * a) ∧ 2 * (f + k * a) ≤ a := by
  have h1 := Int.emod_add_mul_ediv (2 * f + a) (2 * a)
  have h2 := Int.emod_nonneg (2 * f + a) (by omega : (2 * a) ≠ 0)
  have h3 := Int.emod_lt_of_pos (2 * f + a) (by omega : 0 < 2 * a)
  refine ⟨-((2 * f + a) / (2 * a)), ?_, ?_⟩ <;> linarith

/-- Reduction of positive ternary forms of determinant one (Gauss, in Dirichlet's short form). -/
theorem red : ∀ n : ℕ, ∀ a b c d e f : ℤ, 0 < a → 0 < a * b - f ^ 2 →
    a * b * c + 2 * d * e * f - a * d ^ 2 - b * e ^ 2 - c * f ^ 2 = 1 →
    (a + (a * b - f ^ 2)).toNat ≤ n → P a b c d e f := by
  intro n
  induction n with
  | zero => intro a b c d e f ha hA _ hn; omega
  | succ n ih =>
    intro a b c d e f ha hA hdet hn
    by_cases h1 : 4 * (a * b - f ^ 2) < 3 * a ^ 2
    · obtain ⟨k, hk1, hk2⟩ := round_ex f a ha
      have hf2 : 4 * (f + k * a) ^ 2 ≤ a ^ 2 := by nlinarith
      have hab : a * (b + 2 * k * f + k ^ 2 * a) = (a * b - f ^ 2) + (f + k * a) ^ 2 := by ring
      have hb' : 0 < b + 2 * k * f + k ^ 2 * a := by
        have : 0 < a * (b + 2 * k * f + k ^ 2 * a) := by nlinarith [sq_nonneg (f + k * a)]
        exact (mul_pos_iff_of_pos_left ha).mp this
      have hlt : b + 2 * k * f + k ^ 2 * a < a := by
        by_contra hc
        have : a * a ≤ a * (b + 2 * k * f + k ^ 2 * a) := by nlinarith
        nlinarith
      have key := ih (b + 2 * k * f + k ^ 2 * a) a c e (d + k * e) (f + k * a) hb'
        (by nlinarith) (by linear_combination hdet) (by
          have : (b + 2 * k * f + k ^ 2 * a) * a - (f + k * a) ^ 2 = a * b - f ^ 2 := by ring
          rw [this]; omega)
      intro x y z
      obtain ⟨u, v, w, h⟩ := key y (x - k * y) z
      exact ⟨u, v, w, by rw [h]; unfold Q; ring⟩
    · by_cases h2 : 4 * a < 3 * (a * b - f ^ 2) ^ 2
      · obtain ⟨k, hk1, hk2⟩ := round_ex (a * d - e * f) (a * b - f ^ 2) hA
        have hH2 : 4 * (a * d - e * f + k * (a * b - f ^ 2)) ^ 2 ≤ (a * b - f ^ 2) ^ 2 := by
          nlinarith
        have hid : (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2)
            = a + (a * d - e * f + k * (a * b - f ^ 2)) ^ 2 := by
          linear_combination a * hdet
        have hpos : 0 < a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 := by
          have : 0 < (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2) := by
            nlinarith [sq_nonneg (a * d - e * f + k * (a * b - f ^ 2))]
          exact (mul_pos_iff_of_pos_left hA).mp this
        have hlt : a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 < a * b - f ^ 2 := by
          by_contra hc
          have : (a * b - f ^ 2) * (a * b - f ^ 2)
              ≤ (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2) := by
            nlinarith
          nlinarith
        have key := ih a (c + 2 * k * d + k ^ 2 * b) b (d + k * b) f (e + k * f) ha hpos
          (by linear_combination hdet) (by omega)
        intro x y z
        obtain ⟨u, v, w, h⟩ := key x z (y - k * z)
        exact ⟨u, v, w, by rw [h]; unfold Q; ring⟩
      · have ha1 : a = 1 := by
          by_contra hne
          have h2a : 2 ≤ a := by omega
          have h3 : 3 ≤ a * b - f ^ 2 := by nlinarith
          nlinarith
        subst ha1
        have hA1 : 1 * b - f ^ 2 = 1 := by nlinarith
        have hb : b = 1 + f ^ 2 := by linarith
        subst hb
        intro x y z
        exact ⟨x + f * y + e * z, y + (d - e * f) * z, z, by unfold Q; linear_combination (-(z ^ 2)) * hdet⟩

open scoped NumberTheorySymbols
open ZMod

/-- Dirichlet's construction: a positive ternary form of determinant one that represents `m`. -/
theorem of_sqrt (m δ t s : ℤ) (hδ : 0 < δ) (hb : 0 < δ * m - 1)
    (h : t ^ 2 + δ = (δ * m - 1) * s) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  have hs : 0 < s := by
    have : 0 < (δ * m - 1) * s := by nlinarith [sq_nonneg t]
    exact (mul_pos_iff_of_pos_left hb).mp this
  have hA : s * (δ * m - 1) - t ^ 2 = δ := by linarith
  have key := red _ s (δ * m - 1) m 0 1 t hs (by rw [hA]; exact hδ)
    (by linear_combination m * hA) le_rfl
  obtain ⟨u, v, w, h⟩ := key 0 0 1
  exact ⟨u, v, w, by rw [h]; unfold Q; ring⟩

/-- From a Jacobi symbol equal to one at a prime to a square root. -/
theorem sqrt_of_jac (δ p : ℕ) (hp : p.Prime) (h : J(-(δ : ℤ) | p) = 1) :
    ∃ t s : ℤ, t ^ 2 + δ = p * s := by
  have := Fact.mk hp
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one h
  obtain ⟨t, rfl⟩ := ZMod.intCast_surjective r
  have : ((t ^ 2 + δ : ℤ) : ZMod p) = 0 := by
    push_cast at hr ⊢
    rw [sq, ← hr]; ring
  obtain ⟨s, hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp this
  exact ⟨t, s, hs⟩

/-- The symbol in the even case: `δ = 1 mod 4`, `p = 1 mod 4`, `δ ∣ p + 1`. -/
theorem jacE (δ p : ℕ) (hδ : δ % 4 = 1) (hp : p % 4 = 1) (hd : δ ∣ p + 1) :
    J(-(δ : ℤ) | p) = 1 := by
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  have hδo : Odd δ := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.neg _ hpo, χ₄_nat_one_mod_four hp, one_mul,
    jacobiSym.quadratic_reciprocity_one_mod_four hδ hpo]
  have : J((p : ℤ) | δ) = J(-1 | δ) := by
    apply jacobiSym.mod_left'
    exact Int.ModEq.eq ((Int.modEq_iff_dvd).mpr (by
      have : (δ : ℤ) ∣ ((p + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hd
      have h2 : (-1 - (p : ℤ)) = -((p + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [h2]; exact (dvd_neg).mpr this))
  rw [this, jacobiSym.at_neg_one hδo, χ₄_nat_one_mod_four hδ]

/-- The symbol in the odd case: `δ = 1, 3 mod 8`, `δ ∣ 2 p + 1`. -/
theorem jacO (δ p : ℕ) (hδ : δ % 8 = 1 ∨ δ % 8 = 3) (hd : δ ∣ 2 * p + 1)
    (h4 : p % 4 = 1 ∨ (δ % 4 = 3 ∧ p % 4 = 3)) : J(-(δ : ℤ) | p) = 1 := by
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  have hδo : Odd δ := Nat.odd_iff.mpr (by omega)
  have h1 : J((p : ℤ) | δ) = 1 := by
    have e1 : J(-2 * (p : ℤ) | δ) = J(1 | δ) := by
      apply jacobiSym.mod_left'
      exact Int.ModEq.eq ((Int.modEq_iff_dvd).mpr (by
        have : (δ : ℤ) ∣ ((2 * p + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hd
        have h2 : (1 - (-2 * (p : ℤ))) = ((2 * p + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [h2]; exact this))
    rw [jacobiSym.mul_left, jacobiSym.at_neg_two hδo, jacobiSym.one_left,
      χ₈'_nat_eq_if_mod_eight] at e1
    have h2 : δ % 2 ≠ 0 := by omega
    rcases hδ with h | h <;> simpa [h, h2] using e1
  have h2 := jacobiSym.quadratic_reciprocity_if (a := δ) (b := p) (by omega) (by omega)
  rw [jacobiSym.neg _ hpo, ← h2, h1]
  rcases h4 with h | ⟨h, h'⟩
  · rw [χ₄_nat_one_mod_four h]
    have : ¬ (δ % 4 = 3 ∧ p % 4 = 3) := by omega
    simp [this]
  · rw [χ₄_nat_three_mod_four h']
    simp [h, h']

theorem cop4 (r : ℕ) (h : r % 2 = 1) : Nat.Coprime r 4 := by
  have e := Nat.gcd_rec 4 r
  show Nat.gcd r 4 = 1
  rw [Nat.gcd_comm, e]
  rcases (by omega : r % 4 = 1 ∨ r % 4 = 3) with h | h <;> rw [h] <;> norm_num

/-- The case `m = 2 mod 4`. -/
theorem caseE (m : ℕ) (hm : m % 4 = 2) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  have hc : Nat.Coprime (m - 1) (4 * m) := by
    apply Nat.Coprime.mul_right (cop4 _ (by omega))
    apply Nat.isCoprime_iff_coprime.mp
    refine ⟨-1, 1, ?_⟩
    have : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    rw [this]; ring
  obtain ⟨p, -, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (q := 4 * m) (by omega) hc
  have h1 : p % (4 * m) = m - 1 := by
    rw [hmod, Nat.mod_eq_of_lt (by omega)]
  have h2 := Nat.div_add_mod p (4 * m)
  rw [h1] at h2
  set j := p / (4 * m) with hj
  obtain ⟨x, hx⟩ : ∃ x, x = m * j := ⟨_, rfl⟩
  have h3 : p = 4 * x + (m - 1) := by rw [hx]; linarith
  have hδm : (4 * j + 1) * m = p + 1 := by
    have : (4 * j + 1) * m = 4 * x + m := by rw [hx]; ring
    omega
  have hJ := jacE (4 * j + 1) p (by omega) (by omega) ⟨m, hδm.symm⟩
  obtain ⟨t, s, hts⟩ := sqrt_of_jac _ p hp hJ
  have hz : ((4 * j + 1 : ℕ) : ℤ) * m - 1 = p := by
    have : (((4 * j + 1) * m : ℕ) : ℤ) = ((p + 1 : ℕ) : ℤ) := by rw [hδm]
    push_cast at this ⊢; linarith
  exact of_sqrt m ((4 * j + 1 : ℕ) : ℤ) t s (by positivity)
    (by rw [hz]; exact_mod_cast hp.pos) (by rw [hz]; exact hts)

/-- The odd cases: with `c * m = 2 * r + 1`, `c = 1, 3 mod 8` fitting the class of `m`. -/
theorem caseO (m c r : ℕ) (hcm : c * m = 2 * r + 1) (hc : c = 1 ∨ c = 3) (hr : r % 2 = 1)
    (h4 : r % 4 = 1 ∨ (c = 3 ∧ r % 4 = 3)) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hcm; omega
    · exact h
  have hcop : Nat.Coprime r (4 * m) := by
    apply Nat.Coprime.mul_right (cop4 _ hr)
    apply Nat.isCoprime_iff_coprime.mp
    refine ⟨-2, c, ?_⟩
    have : ((c * m : ℕ) : ℤ) = ((2 * r + 1 : ℕ) : ℤ) := by rw [hcm]
    push_cast at this; linarith
  obtain ⟨p, -, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (q := 4 * m) (by omega) hcop
  have h1 : p % (4 * m) = r := by
    rw [hmod, Nat.mod_eq_of_lt (by rcases hc with h | h <;> subst h <;> omega)]
  have h2 := Nat.div_add_mod p (4 * m)
  rw [h1] at h2
  set j := p / (4 * m) with hj
  obtain ⟨x, hx⟩ : ∃ x, x = m * j := ⟨_, rfl⟩
  have h3 : p = 4 * x + r := by rw [hx]; linarith
  have hδm : (8 * j + c) * m = 2 * p + 1 := by
    have : (8 * j + c) * m = 8 * x + c * m := by rw [hx]; ring
    omega
  have hJ := jacO (8 * j + c) p (by omega) ⟨m, hδm.symm⟩ (by omega)
  obtain ⟨t, s, hts⟩ := sqrt_of_jac _ p hp hJ
  have hz : ((8 * j + c : ℕ) : ℤ) * m - 1 = 2 * p := by
    have : (((8 * j + c) * m : ℕ) : ℤ) = ((2 * p + 1 : ℕ) : ℤ) := by rw [hδm]
    push_cast at this ⊢; linarith
  have hδ0 : (0 : ℤ) < ((8 * j + c : ℕ) : ℤ) := by
    have : 0 < 8 * j + c := by omega
    exact_mod_cast this
  have hb : (0 : ℤ) < ((8 * j + c : ℕ) : ℤ) * m - 1 := by
    rw [hz]; have := hp.pos; positivity
  obtain ⟨l, hl⟩ : ∃ l : ℤ, (p : ℤ) = 2 * l + 1 := ⟨(x : ℤ) * 2 + (r / 2 : ℕ), by omega⟩
  rcases Int.even_or_odd' s with ⟨k, rfl | rfl⟩
  · exact of_sqrt m _ t k hδ0 hb (by rw [hz, hts]; ring)
  · exact of_sqrt m _ (t + p) (k + t + l + 1) hδ0 hb (by
      rw [hz]; linear_combination hts + (p : ℤ) * hl)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e625c62f73a778ab94d76c67aaa1b8d9d5645ac8/proofs/oeis-a003679.R2.H1.lean#L253-L278 (via LTS Wiki)
theorem three_squares : ∀ m : ℕ, (¬∃ s t : ℕ, m = 4 ^ s * (8 * t + 7)) →
    ∃ u v w : ℕ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · exact ⟨0, 0, 0, by rw [h0]; rfl⟩
    by_cases h4 : m % 4 = 0
    · obtain ⟨k, hk⟩ : ∃ k, m = 4 * k := ⟨m / 4, by omega⟩
      obtain ⟨u, v, w, h⟩ := ih k (by omega) (by
        rintro ⟨s, t, hst⟩
        exact hm ⟨s + 1, t, by rw [hk, hst]; ring⟩)
      exact ⟨2 * u, 2 * v, 2 * w, by rw [hk, ← h]; ring⟩
    · have h7 : m % 8 ≠ 7 := fun h => hm ⟨0, m / 8, by omega⟩
      have key : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
        by_cases he : m % 4 = 2
        · exact caseE m he
        · by_cases h3 : m % 8 = 3
          · exact caseO m 1 ((m - 1) / 2) (by omega) (Or.inl rfl) (by omega) (by omega)
          · exact caseO m 3 ((3 * m - 1) / 2) (by omega) (Or.inr rfl) (by omega) (by omega)
      obtain ⟨u, v, w, h⟩ := key
      refine ⟨u.natAbs, v.natAbs, w.natAbs, ?_⟩
      apply Int.natCast_inj.mp
      push_cast [Int.natCast_natAbs, sq_abs]
      exact h

end ThreeSquares

/-!
The ordered clause of A282091. Use the Legendre three-square criterion on 3n,
3n-1 or 3(n/16)-4. The inverse modulo 3 gives a signed sum 0, 1 or 2.
The key extra point for ordering is that in the last case all three entries
are even, so the signed sum is a unit after dividing them by two.
For the related unordered theorem see Sun, arXiv:1701.05868, Theorem 1.3(ii).
-/
namespace OrderedCube282091

private theorem pick_sign (a : ℤ) :
    ∃ b : ℤ, b^2 = a^2 ∧ (b%3=0 ∨ b%3=1) ∧ b^2%3 = b%3 := by
  have h : ∃ b : ℤ, b^2 = a^2 ∧ (b%3=0 ∨ b%3=1) := by
    by_cases ha : a%3=2
    · exact ⟨-a, by ring, by omega⟩
    · exact ⟨a,rfl,by omega⟩
  obtain ⟨b,hb,hr⟩ := h
  refine ⟨b,hb,hr,?_⟩
  rw [sq, Int.mul_emod]
  rcases hr with h|h <;> rw [h] <;> decide

private theorem orient {a b c t n : ℤ} (ht : t=1 ∨ t=2)
    (ha : a%3=0) (hb : b%3=1) (hc : c%3=1) (hn : a^2+b^2+c^2+t^2=3*n) :
    ∃ u v r : ℤ, u^2+v^2+r^2+t^2=3*n ∧
      (t+u-r)%3=0 ∧ (t+v-u)%3=0 ∧ (t+r-v)%3=0 ∧ (u+v+r)%3=0 := by
  rcases ht with h|h
  · exact ⟨a,-b,c, by rw [neg_sq]; exact hn, by omega, by omega, by omega, by omega⟩
  · exact ⟨a,b,-c, by rw [neg_sq]; exact hn, by omega, by omega, by omega, by omega⟩

private theorem aligned {n t : ℤ} (ht : t=0 ∨ t=1 ∨ t=2)
    (h : ∃ a b c : ℤ, a^2+b^2+c^2+t^2=3*n) :
    ∃ u v r : ℤ, u^2+v^2+r^2+t^2=3*n ∧
      (t+u-r)%3=0 ∧ (t+v-u)%3=0 ∧ (t+r-v)%3=0 ∧ (u+v+r)%3=0 := by
  obtain ⟨x,y,z,hn⟩ := h
  obtain ⟨a,ha,ra,sa⟩ := pick_sign x
  obtain ⟨b,hb,rb,sb⟩ := pick_sign y
  obtain ⟨c,hc,rc,sc⟩ := pick_sign z
  rw [← ha, ← hb, ← hc] at hn
  rcases ht with ht|ht
  · subst t
    norm_num at hn
    have he : a%3=b%3 ∧ b%3=c%3 := by omega
    exact ⟨a,b,c,by simpa using hn, by omega, by omega, by omega, by omega⟩
  · have ht' : t^2=1 ∨ t^2=4 := by rcases ht with h|h <;> rw [h] <;> decide
    rcases ra with ha|ha
    · exact orient ht ha (by omega) (by omega) hn
    rcases rb with hb|hb
    · exact orient (c := c) ht hb ha (by omega) (by rw [add_comm (b^2)]; exact hn)
    exact orient ht (show c%3=0 by omega) ha hb (by linarith)

/-- Invert the three differences, including the common offset w. -/
theorem inverse {n t : ℤ} (ht : t=0 ∨ t=1 ∨ t=2)
    (h : ∃ a b c : ℤ, a^2+b^2+c^2+t^2=3*n) :
    ∃ x y z w : ℤ, x+y+z=t ∧ x^2+y^2+z^2+w^2=n := by
  obtain ⟨a,b,c,hn,hx,hy,hz,hw⟩ := aligned ht h
  let x := (t+a-c)/3
  let y := (t+b-a)/3
  let z := (t+c-b)/3
  let w := (a+b+c)/3
  have ex : 3*x=t+a-c := by unfold x; omega
  have ey : 3*y=t+b-a := by unfold y; omega
  have ez : 3*z=t+c-b := by unfold z; omega
  have ew : 3*w=a+b+c := by unfold w; omega
  refine ⟨x,y,z,w,by omega,?_⟩
  have e : 9*(x^2+y^2+z^2+w^2)=9*n := by
    calc
      _ = (3*x)^2+(3*y)^2+(3*z)^2+(3*w)^2 := by ring
      _ = 3*(a^2+b^2+c^2+t^2) := by rw [ex,ey,ez,ew]; ring
      _ = 9*n := by rw [hn]; ring
  omega


private theorem parity_sq (u : ℤ) : u^2%4=u%2 := by
  have h : u%2=u%4%2 := by omega
  rw [h, sq, Int.mul_emod]
  have h₀ : 0 ≤ u%4 := by omega
  have h₁ : u%4 < 4 := by omega
  generalize u%4 = r at *
  interval_cases r <;> decide


private theorem sort_roots (x y z : ℤ) :
    ∃ u v r : ℤ, u.natAbs ≤ v.natAbs ∧ v.natAbs ≤ r.natAbs ∧
      u+v+r=x+y+z ∧ u^2+v^2+r^2=x^2+y^2+z^2 := by
  rcases le_total x.natAbs y.natAbs with h|h
  · rcases le_total y.natAbs z.natAbs with i|i
    · exact ⟨x,y,z,h,i,rfl,rfl⟩
    rcases le_total x.natAbs z.natAbs with j|j
    · exact ⟨x,z,y,j,i,by ring,by ring⟩
    exact ⟨z,x,y,j,h,by ring,by ring⟩
  · rcases le_total x.natAbs z.natAbs with i|i
    · exact ⟨y,x,z,h,i,by ring,by ring⟩
    rcases le_total y.natAbs z.natAbs with j|j
    · exact ⟨y,z,x,j,i,by ring,by ring⟩
    exact ⟨z,y,x,j,h,by ring,by ring⟩

/-- Once sorted by magnitude, the triangle defect is the signed sum up to sign.
This works for a unit sum. For a double sum, parity lets us use the same argument. -/
private theorem gap {u v r t : ℤ} (hu : u.natAbs ≤ v.natAbs) (hv : v.natAbs ≤ r.natAbs)
    (hs : u+v+r=t) (ht : t=0 ∨ t=1 ∨ (t=2 ∧ u%2=0 ∧ v%2=0 ∧ r%2=0)) :
    (u.natAbs:ℤ)+v.natAbs-r.natAbs=t ∨ (u.natAbs:ℤ)+v.natAbs-r.natAbs= -t := by
  rcases ht with h|h|h <;> omega

private theorem even_roots {u v r w : ℤ} {n : ℕ} (hs : u+v+r=2)
    (hn : u^2+v^2+r^2+w^2=n) (h : n%4=1) : u%2=0 ∧ v%2=0 ∧ r%2=0 := by
  have a := parity_sq u
  have b := parity_sq v
  have c := parity_sq r
  have d := parity_sq w
  omega

private def Good (n : ℕ) : Prop :=
  ∃ x y z w : ℕ, x ≤ y ∧ y ≤ z ∧ (∃ c : ℤ, (x:ℤ)+y-z=c^3) ∧ x^2+y^2+z^2+w^2=n

private theorem recover (n m e : ℕ) (t : ℤ) (sum : (m:ℤ)+t^2=3*n)
    (ht : t=0 ∨ t=1 ∨ (t=2 ∧ n%4=1)) (hc : ∃ c : ℤ, (e:ℤ)*t=c^3)
    (roots : ∃ a b c : ℕ, a^2+b^2+c^2=m) : Good (e^2*n) := by
  obtain ⟨a,b,c,h⟩ := roots
  have hz : (a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2=m := by exact_mod_cast h
  obtain ⟨x,y,z,w,hs,hn⟩ := inverse (n:=(n:ℤ)) (t:=t) (by omega) ⟨a,b,c,by rw [hz,sum]⟩
  obtain ⟨u,v,r,hu,hv,h₁,h₂⟩ := sort_roots x y z
  rw [← h₁] at hs
  rw [← h₂] at hn
  have hg := gap hu hv hs (by
    rcases ht with h|h|⟨h,k⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h,even_roots (hs.trans h) hn k⟩))
  have norm : u.natAbs^2+v.natAbs^2+r.natAbs^2+w.natAbs^2=n := by
    apply Int.natCast_inj.mp
    simp only [Nat.cast_add, Nat.cast_pow, Int.natAbs_sq]
    exact hn
  refine ⟨e*u.natAbs,e*v.natAbs,e*r.natAbs,e*w.natAbs,Nat.mul_le_mul_left e hu,
    Nat.mul_le_mul_left e hv,?_,?_⟩
  · obtain ⟨c,hc⟩ := hc
    simp only [Nat.cast_mul]
    rw [← mul_add, ← mul_sub]
    rcases hg with h|h
    · exact ⟨c,by rw [h,hc]⟩
    · exact ⟨-c,by rw [h,mul_neg,hc]; ring⟩
  · rw [← norm]
    ring


private theorem ok {m : ℕ} (hm : m%8=3 ∨ m%8=6) :
    ¬ ∃ r k : ℕ, m=4^r*(8*k+7) := by
  rintro ⟨_|r,k,h⟩
  · simp only [pow_zero,one_mul] at h
    omega
  · rw [pow_succ', mul_assoc] at h
    omega

private theorem scale {n : ℕ} (h : Good n) : Good (64*n) := by
  obtain ⟨x,y,z,w,hx,hz,⟨t,ht⟩,hn⟩ := h
  refine ⟨8*x,8*y,8*z,8*w,by omega,by omega,⟨2*t,?_⟩,?_⟩
  · push_cast
    calc
      _ = 8*((x:ℤ)+y-z) := by ring
      _ = _ := by rw [ht]; ring
  · rw [← hn]
    ring

/-- Unless 3n is exceptional, use sum zero. An exceptional 3n forces n to be
5 modulo 8, 4 modulo 8, 80 modulo 128, or a multiple of 64. -/
theorem ordered_cube
    (leg : ∀ m : ℕ, (¬ ∃ r k : ℕ, m=4^r*(8*k+7)) → ∃ a b c : ℕ, a^2+b^2+c^2=m) :
    OMA.R_oeis_a282091_R1.H2 := by
  intro n
  change Good n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n=0
    · subst n
      exact ⟨0,0,0,0,le_rfl,le_rfl,⟨0,by norm_num⟩,rfl⟩
    by_cases hd : n%64=0
    · have eq : 64*(n/64)=n := by omega
      rw [← eq]
      exact scale (ih (n/64) (by omega))
    by_cases bad : ∃ r k : ℕ, 3*n=4^r*(8*k+7)
    · obtain ⟨r,k,eq⟩ := bad
      have unit : n%8=5 ∨ n%8=4 → Good n := by
        intro hm
        simpa only [one_pow,one_mul] using recover n (3*n-1) 1 1 (by norm_num; omega)
          (by omega) ⟨1,by norm_num⟩ (leg _ (ok (by omega)))
      match r with
      | 0 =>
        norm_num at eq
        exact unit (by omega)
      | 1 =>
        norm_num at eq
        exact unit (by omega)
      | 2 =>
        norm_num at eq
        let u := n/16
        have hu : n=16*u ∧ u%8=5 := by unfold u; omega
        have h := recover u (3*u-4) 4 2 (by norm_num; omega) (by omega)
          ⟨2,by norm_num⟩ (leg _ (ok (by omega)))
        rw [hu.1]
        exact h
      | r+3 =>
        rw [pow_add, mul_comm (4^r), mul_assoc] at eq
        norm_num at eq
        omega
    simpa only [one_pow,one_mul] using
      recover n (3*n) 1 0 (by simp) (by omega) ⟨0,by simp⟩ (leg _ bad)

end OrderedCube282091

theorem OMA.solution : OMA.R_oeis_a282091_R1.H2 := by
  exact OrderedCube282091.ordered_cube ThreeSquares.three_squares
