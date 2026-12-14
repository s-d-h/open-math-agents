import OMAReductions.R_mo_302465_R1_H2_R1
import Mathlib

/-!
# Square factors in the ternary progression from Sun's four-square question

Every non-squarefree n ≡ 1 (mod 8) is represented by ⟨1,32,32⟩.
For a squarefree core m > 1, an auxiliary split prime q ≡ 3 (mod 4)
interchanges the two classes of ordinary three-square representations.
An integral rotation then handles p² for either class of odd primes p.
The remaining squarefree inputs split into prime and composite values,
each with a two-square criterion on a shifted residual.

The three-square theorem below is reused with a fresh namespace.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e625c62f73a778ab94d76c67aaa1b8d9d5645ac8/reductions/mo-302465.R1.H2.R2.lean#L21-L590 (via LTS Wiki)
-- Port: Legendre three-square theorem from proofs/Erdos1107.erdos_1107.variants.two.R2.H1.lean
-- Step Erdos1107.erdos_1107.variants.two.R2.H1: Legendre's three-square theorem (sufficiency).
-- Reuses the squarefree three-square core (via Dirichlet and Minkowski) from the merged
-- proofs proofs/OeisA241898.conjecture_2.lean and proofs/oeis-a377224.R1.H1.lean, adding the
-- strong-induction 4^a reduction and n = 0 case for all natural numbers not of the form 4^a * (8*b + 7).

open MeasureTheory

namespace OMAmo302465R1H2R1H2R1Legendre

/-- Reduction of the three-square theorem to squarefree numbers. -/
theorem three_squares_of_squarefree
    (T : ∀ m : ℕ, Squarefree m →
      (m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) → (∃ x y z : ℕ, x^2+y^2+z^2=m)) :
    ∀ k : ℕ, (k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3 ∨ k % 8 = 5 ∨ k % 8 = 6) → (∃ x y z : ℕ, x^2+y^2+z^2=k) := by
  intro k hk
  obtain ⟨m, s, hsm, hm⟩ := Nat.sq_mul_squarefree k
  have hs : s % 2 = 1 := by
    by_contra hs
    obtain ⟨t, rfl⟩ : ∃ t, s = 2 * t := ⟨s / 2, by omega⟩
    have : k = 4 * (t ^ 2 * m) := by rw [← hsm]; ring
    omega
  have hs8 : s ^ 2 % 8 = 1 := by
    have h8 : s % 8 = 1 ∨ s % 8 = 3 ∨ s % 8 = 5 ∨ s % 8 = 7 := by omega
    rcases h8 with h | h | h | h <;> simp [Nat.pow_mod, h]
  have hmk : m % 8 = k % 8 := by
    rw [← hsm, Nat.mul_mod, hs8]; simp
  obtain ⟨x, y, z, hxyz⟩ := T m hm (by omega)
  exact ⟨s * x, s * y, s * z, by rw [← hsm, ← hxyz]; ring⟩

lemma dvd_of_dvd_sq_add (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (m R : ℤ)
    (hmR : (p : ℤ) ∣ m - R ^ 2) (hpm : ¬ (p : ℤ) ∣ m) (e y : ℤ)
    (h : (p : ℤ) ∣ e ^ 2 + m * y ^ 2) : (p : ℤ) ∣ e ∧ (p : ℤ) ∣ y := by
  have hm' : (m : ZMod p) = (R : ZMod p) ^ 2 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (m - R ^ 2) p).mpr hmR
    push_cast at h0
    linear_combination h0
  have hR : (R : ZMod p) ≠ 0 := by
    intro hR
    apply hpm
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hm', hR]
    simp
  have h' : (e : ZMod p) ^ 2 + (R : ZMod p) ^ 2 * (y : ZMod p) ^ 2 = 0 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (e ^ 2 + m * y ^ 2) p).mpr h
    push_cast at h0
    rw [hm'] at h0
    exact h0
  have hy : (y : ZMod p) = 0 := by
    by_contra hy
    have hRy : (R : ZMod p) * (y : ZMod p) ≠ 0 := mul_ne_zero hR hy
    have hsq : IsSquare (-1 : ZMod p) := by
      refine ⟨(e : ZMod p) * ((R : ZMod p) * (y : ZMod p))⁻¹, ?_⟩
      field_simp
      linear_combination -h'
    exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp
  have he : (e : ZMod p) = 0 := by
    rw [hy] at h'
    simpa using h'
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd e p).mp he,
    (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy⟩

lemma even_padicValNat_sq_add (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (m R : ℤ)
    (hmR : (p : ℤ) ∣ m - R ^ 2) (hpm : ¬ (p : ℤ) ∣ m) :
    ∀ (N : ℕ) (e y : ℤ), (N : ℤ) = e ^ 2 + m * y ^ 2 → Even (padicValNat p N) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro e y hN
    by_cases hN0 : N = 0
    · subst hN0; simp
    by_cases hpN : p ∣ N
    · have hpN' : (p : ℤ) ∣ e ^ 2 + m * y ^ 2 := by rw [← hN]; exact_mod_cast hpN
      obtain ⟨⟨e', rfl⟩, ⟨y', rfl⟩⟩ := dvd_of_dvd_sq_add p hp m R hmR hpm e y hpN'
      have hpp : p.Prime := Fact.out
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hpp.ne_zero
      have hdvd : (p ^ 2 : ℕ) ∣ N := by
        have : ((p ^ 2 : ℕ) : ℤ) ∣ (N : ℤ) :=
          ⟨e' ^ 2 + m * y' ^ 2, by rw [hN]; push_cast; ring⟩
        exact_mod_cast this
      obtain ⟨N', rfl⟩ := hdvd
      have hN'0 : N' ≠ 0 := by rintro rfl; simp at hN0
      have hN' : (N' : ℤ) = e' ^ 2 + m * y' ^ 2 := by
        have h2 : (p : ℤ) ^ 2 * (N' : ℤ) = (p : ℤ) ^ 2 * (e' ^ 2 + m * y' ^ 2) := by
          have := hN; push_cast at this; linear_combination this
        exact mul_left_cancel₀ (pow_ne_zero 2 hp0) h2
      have hlt : N' < p ^ 2 * N' := by
        have h1 : 1 < p ^ 2 := Nat.one_lt_pow (by norm_num) hpp.one_lt
        nlinarith [Nat.pos_of_ne_zero hN'0]
      have hev := ih N' hlt e' y' hN'
      rw [padicValNat.mul (pow_ne_zero 2 hpp.ne_zero) hN'0, padicValNat.prime_pow]
      exact Even.add even_two hev
    · rw [padicValNat.eq_zero_of_not_dvd hpN]; exact Even.zero

lemma form_is_two_squares (m Q : ℕ) (hQ0 : 0 < Q) (hm : Squarefree m) (hQm : m ∣ Q + 1)
    (hQ : ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) (G : ℕ) (R e y : ℤ)
    (h1 : (m : ℤ) = R ^ 2 + G) (h2 : (Q : ℤ) * G = e ^ 2 + m * y ^ 2) (h3 : (m : ℤ) ∣ R - e) :
    ∃ u w : ℕ, G = u ^ 2 + w ^ 2 := by
  rw [Nat.eq_sq_add_sq_iff]
  intro p hp hp4
  obtain ⟨hpp, hpG, hG0⟩ := Nat.mem_primeFactors.mp hp
  have : Fact p.Prime := ⟨hpp⟩
  have hpG' : (p : ℤ) ∣ (G : ℤ) := by exact_mod_cast hpG
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
  have hp0 : (p : ℤ) ≠ 0 := hprime.ne_zero
  have hpm : ¬ (p : ℤ) ∣ m := by
    intro hpm
    have hpR : (p : ℤ) ∣ R := by
      have hR2 : (p : ℤ) ∣ R ^ 2 := by
        have : R ^ 2 = m - G := by linear_combination -h1
        rw [this]; exact dvd_sub hpm hpG'
      exact hprime.dvd_of_dvd_pow hR2
    have hpe : (p : ℤ) ∣ e := by
      have hRe : (p : ℤ) ∣ R - e := dvd_trans hpm h3
      have h := dvd_sub hpR hRe
      simpa using h
    obtain ⟨R', rfl⟩ := hpR
    obtain ⟨e', rfl⟩ := hpe
    obtain ⟨G', hG'⟩ := hpG'
    obtain ⟨m', hm'⟩ := hpm
    have e1 : m' = p * R' ^ 2 + G' := by
      apply mul_left_cancel₀ hp0
      rw [← hm', h1, hG']; ring
    have e2 : G' * (Q - y ^ 2) = p * (e' ^ 2 + R' ^ 2 * y ^ 2) := by
      apply mul_left_cancel₀ hp0
      have h2' := h2
      rw [hG', hm', e1] at h2'
      linear_combination h2'
    have hdvd : (p : ℤ) ∣ G' * (Q - y ^ 2) := ⟨_, e2⟩
    rcases hprime.dvd_or_dvd hdvd with hG'p | hQy
    · have hm'p : (p : ℤ) ∣ m' := by rw [e1]; exact dvd_add (dvd_mul_right _ _) hG'p
      obtain ⟨m'', rfl⟩ := hm'p
      have hsq : p * p ∣ m := by
        have : ((p * p : ℕ) : ℤ) ∣ (m : ℤ) := ⟨m'', by rw [hm']; push_cast; ring⟩
        exact_mod_cast this
      have hu := hm p hsq
      rw [Nat.isUnit_iff] at hu
      exact hpp.one_lt.ne' hu
    · have hQ1 : (p : ℤ) ∣ (Q : ℤ) + 1 := by
        have hmQ : (m : ℤ) ∣ ((Q + 1 : ℕ) : ℤ) := by exact_mod_cast hQm
        have hpm' : (p : ℤ) ∣ (m : ℤ) := ⟨m', hm'⟩
        have := dvd_trans hpm' hmQ
        simpa using this
      have hy1 : (p : ℤ) ∣ y ^ 2 + 1 := by
        have h := dvd_sub hQ1 hQy
        have e : (Q : ℤ) + 1 - (Q - y ^ 2) = y ^ 2 + 1 := by ring
        rwa [e] at h
      have hz : ((y : ZMod p)) ^ 2 + 1 = 0 := by
        have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (y ^ 2 + 1) p).mpr hy1
        push_cast at h; exact h
      have hsq : IsSquare (-1 : ZMod p) := ⟨(y : ZMod p), by linear_combination -hz⟩
      exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp4
  have hmR : (p : ℤ) ∣ m - R ^ 2 := by
    have : (m : ℤ) - R ^ 2 = G := by linear_combination h1
    rw [this]; exact hpG'
  have hev := even_padicValNat_sq_add p hp4 m R hmR hpm (Q * G) e y (by push_cast; exact h2)
  rw [padicValNat.mul hQ0.ne' hG0, padicValNat.eq_zero_of_not_dvd (hQ p hpp hp4), zero_add] at hev
  exact hev

lemma mink (m Q : ℕ) (b : ℤ) (hm0 : 0 < m) (hQ0 : 0 < Q) :
    ∃ x y z : ℤ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧
      (Q : ℤ) * (Q * x + b * y + m * z) ^ 2 + (Q * x + b * y) ^ 2 + m * y ^ 2 < 2 * m * Q := by
  classical
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ0
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
  obtain ⟨a, ha0, ha2⟩ : ∃ a : ℝ, 0 < a ∧ a ^ 2 = Q :=
    ⟨Real.sqrt Q, Real.sqrt_pos.mpr hQr, Real.sq_sqrt hQr.le⟩
  obtain ⟨c, hc0, hc2⟩ : ∃ c : ℝ, 0 < c ∧ c ^ 2 = m :=
    ⟨Real.sqrt m, Real.sqrt_pos.mpr hmr, Real.sq_sqrt hmr.le⟩
  obtain ⟨r, hr0, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = 2 * m * Q :=
    ⟨Real.sqrt (2 * m * Q), Real.sqrt_pos.mpr (by positivity), Real.sq_sqrt (by positivity)⟩
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![a * Q, a * b, a * m; Q, b, 0; 0, c, 0]
  have hdet : M.det = a * c * m * Q := by
    simp [M, Matrix.det_fin_three]
    ring
  let f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := Matrix.toLin' M
  have hfdet : LinearMap.det f = a * c * m * Q := by
    rw [LinearMap.det_toLin', hdet]
  have hdpos : 0 < a * c * m * Q := by positivity
  let g : (Fin 3 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap
  let B : Set (Fin 3 → ℝ) := g ⁻¹' (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r)
  let s : Set (Fin 3 → ℝ) := f ⁻¹' B
  have hBvol : volume B = ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3) := by
    have h1 := (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
      (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin 3))) (ε := r)).nullMeasurableSet
    rw [EuclideanSpace.volume_ball_fin_three] at h1
    exact h1
  have hsvol : volume s =
      ENNReal.ofReal |(a * c * m * Q)⁻¹| * (ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3)) := by
    have h1 := Measure.addHaar_preimage_linearMap (volume : Measure (Fin 3 → ℝ)) (f := f)
      (by rw [hfdet]; exact hdpos.ne') B
    rw [hfdet, hBvol] at h1
    exact h1
  have fund := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) (volume : Measure (Fin 3 → ℝ))
  have hF : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) = 1 := by
    rw [ZSpan.fundamentalDomain_pi_basisFun, volume_pi, Measure.pi_pi]
    simp
  have h_symm : ∀ v ∈ s, -v ∈ s := by
    intro v hv
    simp only [s, B, Set.mem_preimage, mem_ball_zero_iff, map_neg, norm_neg] at hv ⊢
    exact hv
  have h_conv : Convex ℝ s :=
    ((convex_ball (0 : EuclideanSpace ℝ (Fin 3)) r).linear_preimage g).linear_preimage f
  have hvol : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) *
      2 ^ Module.finrank ℝ (Fin 3 → ℝ) < volume s := by
    rw [hF, hsvol, Module.finrank_fin_fun, one_mul, ← ENNReal.ofReal_pow hr0.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    have h8 : (2 : ENNReal) ^ 3 = ENNReal.ofReal 8 := by norm_num
    rw [h8, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    rw [abs_of_pos (by positivity)]
    have hac : (a * c) ^ 2 = m * Q := by rw [mul_pow, ha2, hc2]; ring
    have hr3 : r ^ 3 = 2 * (a * c) ^ 2 * r := by
      have : r ^ 3 = r ^ 2 * r := by ring
      rw [this, hr2, hac]; ring
    have hrac : 14 / 10 * (a * c) < r := by
      have h0 : 0 < a * c := by positivity
      by_contra hcon
      have hcon' := not_lt.mp hcon
      have h1 : r ^ 2 ≤ (14 / 10 * (a * c)) ^ 2 := by gcongr
      have h2 : (14 / 10 * (a * c)) ^ 2 = 196 / 100 * ((m : ℝ) * Q) := by
        rw [mul_pow, hac]; norm_num
      have hmQ : 0 < (m : ℝ) * Q := by positivity
      rw [hr2, h2] at h1
      nlinarith
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hden : a * c * m * Q = (a * c) ^ 3 := by
      have : a * c * m * Q = (a * c) * (m * Q) := by ring
      rw [this, ← hac]; ring
    rw [hden, hr3]
    have h0 : 0 < a * c := by positivity
    rw [show ((a * c) ^ 3)⁻¹ * (2 * (a * c) ^ 2 * r * (Real.pi * 4 / 3)) =
      (8 * (r * Real.pi)) / (3 * (a * c)) by field_simp; ring]
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hcount : Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))).toAddSubgroup := by
    change Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3))))
    infer_instance
  obtain ⟨x, hx0, hxs⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure fund h_symm h_conv hvol
  have hxmem := x.2
  have hint := ((Pi.basisFun ℝ (Fin 3)).mem_span_iff_repr_mem ℤ (x : Fin 3 → ℝ)).mp hxmem
  obtain ⟨n0, hn0⟩ := hint 0
  obtain ⟨n1, hn1⟩ := hint 1
  obtain ⟨n2, hn2⟩ := hint 2
  rw [Pi.basisFun_repr] at hn0 hn1 hn2
  simp only [algebraMap_int_eq, eq_intCast] at hn0 hn1 hn2
  refine ⟨n0, n1, n2, ?_, ?_⟩
  · rintro ⟨h0, h1, h2⟩
    apply hx0
    apply Subtype.ext
    funext i
    fin_cases i
    · simp [← hn0, h0]
    · simp [← hn1, h1]
    · simp [← hn2, h2]
  · have hnorm : ‖g (f (x : Fin 3 → ℝ))‖ < r := by
      simpa [s, B] using hxs
    have hsq : ‖g (f (x : Fin 3 → ℝ))‖ ^ 2 < r ^ 2 := by
      gcongr
    rw [EuclideanSpace.real_norm_sq_eq, hr2, Fin.sum_univ_three] at hsq
    have e0 : (g (f (x : Fin 3 → ℝ))) 0 = a * Q * n0 + a * b * n1 + a * m * n2 := by
      simp [g, f, M, dotProduct, Fin.sum_univ_three, hn0, hn1, hn2]
    have e1 : (g (f (x : Fin 3 → ℝ))) 1 = Q * n0 + b * n1 := by
      simp [g, f, M, dotProduct, Fin.sum_univ_three, hn0, hn1]
    have e2 : (g (f (x : Fin 3 → ℝ))) 2 = c * n1 := by
      simp [g, f, M, dotProduct, Fin.sum_univ_three, hn1]
    rw [e0, e1, e2] at hsq
    have key : ((Q : ℝ) * (Q * n0 + b * n1 + m * n2) ^ 2 + (Q * n0 + b * n1) ^ 2 + m * n1 ^ 2) <
        2 * m * Q := by
      have : (a * Q * n0 + a * b * n1 + a * m * n2) ^ 2 + (Q * n0 + b * n1) ^ 2 + (c * n1) ^ 2 =
          (Q : ℝ) * (Q * n0 + b * n1 + m * n2) ^ 2 + (Q * n0 + b * n1) ^ 2 + m * n1 ^ 2 := by
        rw [← ha2, ← hc2]; ring
      rw [← this]; exact hsq
    exact_mod_cast key

/-- The heart of the three-square theorem: from the auxiliary data `Q, b, h` to a
representation of the squarefree number `m`. -/
lemma three_squares_core (m Q : ℕ) (b h : ℤ) (hm0 : 0 < m) (hQ0 : 0 < Q) (hm : Squarefree m)
    (hQm : m ∣ Q + 1) (hQ : ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q)
    (hb : (Q : ℤ) * h = b ^ 2 + m) : (∃ x y z : ℕ, x^2+y^2+z^2=m) := by
  obtain ⟨x, y, z, hne, hlt⟩ := mink m Q b hm0 hQ0
  have hQz : (0 : ℤ) < Q := by exact_mod_cast hQ0
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm0
  obtain ⟨e, he⟩ : ∃ e : ℤ, e = Q * x + b * y := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℤ, R = e + m * z := ⟨_, rfl⟩
  obtain ⟨Gi, hGi⟩ : ∃ Gi : ℤ, Gi = Q * x ^ 2 + 2 * b * x * y + h * y ^ 2 := ⟨_, rfl⟩
  have hlt' : (Q : ℤ) * R ^ 2 + e ^ 2 + m * y ^ 2 < 2 * m * Q := by
    rw [hR, he]; exact hlt
  have hQG : (Q : ℤ) * Gi = e ^ 2 + m * y ^ 2 := by
    rw [hGi, he]; linear_combination y ^ 2 * hb
  have hG0 : 0 ≤ Gi := by
    by_contra hneg
    have h1 : (Q : ℤ) * Gi < 0 := mul_neg_of_pos_of_neg hQz (lt_of_not_ge hneg)
    have h2 : 0 ≤ e ^ 2 + (m : ℤ) * y ^ 2 := by positivity
    linarith
  have hF2 : R ^ 2 + Gi < 2 * m := by
    by_contra hcon
    have h1 : (Q : ℤ) * (2 * m) ≤ Q * (R ^ 2 + Gi) :=
      mul_le_mul_of_nonneg_left (not_lt.mp hcon) hQz.le
    nlinarith
  have hFpos : 0 < R ^ 2 + Gi := by
    by_contra hcon
    have hR2 : R ^ 2 = 0 := by nlinarith [sq_nonneg R]
    have hGi0 : Gi = 0 := by nlinarith [sq_nonneg R]
    have hR0 : R = 0 := by simpa using hR2
    have hsum : e ^ 2 + (m : ℤ) * y ^ 2 = 0 := by rw [← hQG, hGi0]; ring
    have hy0 : y = 0 := by
      by_contra hy
      have h1 : 0 < y ^ 2 := by positivity
      have h2 : 0 < (m : ℤ) * y ^ 2 := mul_pos hmz h1
      nlinarith [sq_nonneg e]
    have he0 : e = 0 := by
      rw [hy0] at hsum
      have : e ^ 2 = 0 := by linarith
      simpa using this
    have hx0 : x = 0 := by
      rw [he0, hy0] at he
      have h1 : (Q : ℤ) * x = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hQz.ne'
      · exact h2
    have hz0 : z = 0 := by
      rw [hR0, he0] at hR
      have h1 : (m : ℤ) * z = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hmz.ne'
      · exact h2
    exact hne ⟨hx0, hy0, hz0⟩
  obtain ⟨k, hk⟩ := hQm
  have hk' : (Q : ℤ) + 1 = m * k := by exact_mod_cast hk
  have hmF : (m : ℤ) ∣ R ^ 2 + Gi := by
    have h1 : (m : ℤ) ∣ Q * (R ^ 2 + Gi) := by
      refine ⟨k * e ^ 2 + 2 * Q * e * z + Q * m * z ^ 2 + y ^ 2, ?_⟩
      rw [hR]
      linear_combination hQG + e ^ 2 * hk'
    have hcop : IsCoprime (m : ℤ) (Q : ℤ) := ⟨k, -1, by linear_combination -hk'⟩
    exact hcop.dvd_of_dvd_mul_left h1
  have hFm : R ^ 2 + Gi = m := by
    obtain ⟨t, ht⟩ := hmF
    have ht0 : 0 < t := by
      by_contra hcon
      have : (m : ℤ) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hmz.le (not_lt.mp hcon)
      linarith
    have ht2 : t < 2 := by
      by_contra hcon
      have : (m : ℤ) * 2 ≤ m * t := mul_le_mul_of_nonneg_left (not_lt.mp hcon) hmz.le
      linarith
    have ht1 : t = 1 := by omega
    rw [ht, ht1, mul_one]
  obtain ⟨G, hG⟩ : ∃ G : ℕ, (G : ℤ) = Gi := ⟨Gi.toNat, Int.toNat_of_nonneg hG0⟩
  obtain ⟨u, w, huw⟩ := form_is_two_squares m Q hQ0 hm ⟨k, hk⟩ hQ G R e y
    (by rw [hG]; exact hFm.symm) (by rw [hG]; exact hQG) ⟨z, by rw [hR]; ring⟩
  refine ⟨R.natAbs, u, w, ?_⟩
  have hcast : ((R.natAbs ^ 2 + u ^ 2 + w ^ 2 : ℕ) : ℤ) = (m : ℤ) := by
    have hG' : (G : ℤ) = (u : ℤ) ^ 2 + (w : ℤ) ^ 2 := by exact_mod_cast huw
    push_cast
    rw [sq_abs]
    linarith
  exact_mod_cast hcast

/-- A square root of `-m` modulo `q` gives an integer `b` with `q ∣ b ^ 2 + m`. -/
lemma exists_sq_add_dvd (q : ℕ) (m : ℤ) (hsq : IsSquare ((-m : ℤ) : ZMod q)) :
    ∃ b : ℤ, (q : ℤ) ∣ b ^ 2 + m := by
  obtain ⟨r, hr⟩ := hsq
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective r
  refine ⟨b, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at hr ⊢
  linear_combination -hr

/-- If `m ∣ a + 1` then the Jacobi symbols of `a` and `-1` over `m` agree. -/
lemma jacobi_eq_neg_one (a : ℤ) (m : ℕ) (hdvd : (m : ℤ) ∣ a + 1) :
    jacobiSym a m = jacobiSym (-1) m := by
  apply jacobiSym.mod_left'
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
  apply Int.emod_eq_zero_of_dvd
  have : a - -1 = a + 1 := by ring
  rw [this]; exact hdvd

/-- Case `m ≡ 1 (mod 4)`. -/
lemma exists_aux_one (m : ℕ) (hm4 : m % 4 = 1) :
    ∃ (Q : ℕ) (b h : ℤ), 0 < Q ∧ m ∣ Q + 1 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) ∧
      (Q : ℤ) * h = b ^ 2 + m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 1 := ⟨m / 4, by omega⟩
  have hcop : IsCoprime (8 * (j : ℤ) + 1) ((4 * (4 * j + 1) : ℕ) : ℤ) :=
    ⟨-(8 * j + 3), 4 * j + 1, by push_cast; ring⟩
  obtain ⟨q, -, hq, hqc⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hqc
  push_cast at ht
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = (4 * j + 1) * t := ⟨_, rfl⟩
  have hq4 : q % 4 = 1 := by
    have : (q : ℤ) = 8 * j + 1 - 4 * T := by rw [hT]; linear_combination -ht
    omega
  have hdvd : ((4 * j + 1 : ℕ) : ℤ) ∣ (q : ℤ) + 1 :=
    ⟨2 - 4 * t, by push_cast; linear_combination -ht⟩
  have : Fact q.Prime := ⟨hq⟩
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hmodd : Odd (4 * j + 1) := Nat.odd_iff.mpr (by omega)
  have hJ : jacobiSym (-((4 * j + 1 : ℕ) : ℤ)) q = 1 := by
    have h1 : -((4 * j + 1 : ℕ) : ℤ) = (-1) * ((4 * j + 1 : ℕ) : ℤ) := by ring
    rw [h1, jacobiSym.mul_left, jacobiSym.at_neg_one hqodd, ZMod.χ₄_nat_one_mod_four hq4,
      jacobiSym.quadratic_reciprocity_one_mod_four' hmodd hq4,
      jacobi_eq_neg_one _ _ hdvd, jacobiSym.at_neg_one hmodd,
      ZMod.χ₄_nat_one_mod_four (by omega)]
    norm_num
  obtain ⟨b, h, hbh⟩ := exists_sq_add_dvd q _ (ZMod.isSquare_of_jacobiSym_eq_one hJ)
  refine ⟨q, b, h, hq.pos, ?_, ?_, by rw [hbh]⟩
  · have : ((4 * j + 1 : ℕ) : ℤ) ∣ ((q + 1 : ℕ) : ℤ) := by push_cast; push_cast at hdvd; exact hdvd
    exact_mod_cast this
  · intro p hp hp4 hpq
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
    omega

/-- Case `m ≡ 2 (mod 4)`. -/
lemma exists_aux_two (m : ℕ) (hm4 : m % 4 = 2) :
    ∃ (Q : ℕ) (b h : ℤ), 0 < Q ∧ m ∣ Q + 1 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) ∧
      (Q : ℤ) * h = b ^ 2 + m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 2 := ⟨m / 4, by omega⟩
  have hcop : IsCoprime (4 * (j : ℤ) + 1) ((4 * (4 * j + 2) : ℕ) : ℤ) :=
    ⟨4 * j + 1, -j, by push_cast; ring⟩
  obtain ⟨q, -, hq, hqc⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hqc
  push_cast at ht
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = (2 * j + 1) * t := ⟨_, rfl⟩
  have hqT : (q : ℤ) = 4 * j + 1 - 8 * T := by rw [hT]; linear_combination -ht
  have hq4 : q % 4 = 1 := by omega
  have hdvd : ((4 * j + 2 : ℕ) : ℤ) ∣ (q : ℤ) + 1 :=
    ⟨1 - 4 * t, by push_cast; linear_combination -ht⟩
  have hdvd1 : ((2 * j + 1 : ℕ) : ℤ) ∣ (q : ℤ) + 1 :=
    ⟨2 * (1 - 4 * t), by push_cast; linear_combination -ht⟩
  have : Fact q.Prime := ⟨hq⟩
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hm1odd : Odd (2 * j + 1) := Nat.odd_iff.mpr (by omega)
  have hJ : jacobiSym (-((4 * j + 2 : ℕ) : ℤ)) q = 1 := by
    have h1 : -((4 * j + 2 : ℕ) : ℤ) = (-1) * (2 * ((2 * j + 1 : ℕ) : ℤ)) := by push_cast; ring
    rw [h1, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.at_neg_one hqodd,
      ZMod.χ₄_nat_one_mod_four hq4, jacobiSym.at_two hqodd,
      jacobiSym.quadratic_reciprocity_one_mod_four' hm1odd hq4,
      jacobi_eq_neg_one _ _ hdvd1, jacobiSym.at_neg_one hm1odd,
      ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₄_nat_eq_if_mod_four]
    have hj : j % 2 = 0 ∨ j % 2 = 1 := by omega
    rcases hj with hj | hj
    · have e1 : q % 8 = 1 := by omega
      have e2 : (2 * j + 1) % 4 = 1 := by omega
      have e3 : q % 2 = 1 := by omega
      have e4 : (2 * j + 1) % 2 = 1 := by omega
      simp [e1, e2, e3, e4]
    · have e1 : q % 8 = 5 := by omega
      have e2 : (2 * j + 1) % 4 = 3 := by omega
      have e3 : q % 2 = 1 := by omega
      have e4 : (2 * j + 1) % 2 = 1 := by omega
      simp [e1, e2, e3, e4]
  obtain ⟨b, h, hbh⟩ := exists_sq_add_dvd q _ (ZMod.isSquare_of_jacobiSym_eq_one hJ)
  refine ⟨q, b, h, hq.pos, ?_, ?_, by rw [hbh]⟩
  · have : ((4 * j + 2 : ℕ) : ℤ) ∣ ((q + 1 : ℕ) : ℤ) := by push_cast; push_cast at hdvd; exact hdvd
    exact_mod_cast this
  · intro p hp hp4 hpq
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
    omega

/-- Case `m ≡ 3 (mod 8)`. -/
lemma exists_aux_three (m : ℕ) (hm8 : m % 8 = 3) :
    ∃ (Q : ℕ) (b h : ℤ), 0 < Q ∧ m ∣ Q + 1 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) ∧
      (Q : ℤ) * h = b ^ 2 + m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 8 * j + 3 := ⟨m / 8, by omega⟩
  have hcop : IsCoprime (4 * (j : ℤ) + 1) ((4 * (8 * j + 3) : ℕ) : ℤ) :=
    ⟨8 * j + 1, -j, by push_cast; ring⟩
  obtain ⟨q, -, hq, hqc⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hqc
  push_cast at ht
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = (8 * j + 3) * t := ⟨_, rfl⟩
  have hqT : (q : ℤ) = 4 * j + 1 - 4 * T := by rw [hT]; linear_combination -ht
  have hq4 : q % 4 = 1 := by omega
  have hdvd : ((8 * j + 3 : ℕ) : ℤ) ∣ 2 * (q : ℤ) + 1 :=
    ⟨1 - 8 * t, by push_cast; linear_combination -2 * ht⟩
  have : Fact q.Prime := ⟨hq⟩
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hmodd : Odd (8 * j + 3) := Nat.odd_iff.mpr (by omega)
  have hJq : jacobiSym (q : ℤ) (8 * j + 3) = 1 := by
    have h2 : jacobiSym (2 * (q : ℤ)) (8 * j + 3) = jacobiSym (-1) (8 * j + 3) :=
      jacobi_eq_neg_one _ _ hdvd
    rw [jacobiSym.mul_left, jacobiSym.at_two hmodd, jacobiSym.at_neg_one hmodd,
      ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₄_nat_eq_if_mod_four] at h2
    have e1 : (8 * j + 3) % 8 = 3 := by omega
    have e2 : (8 * j + 3) % 4 = 3 := by omega
    have e3 : (8 * j + 3) % 2 = 1 := by omega
    simp [e1, e2, e3] at h2
    linarith
  have hJ : jacobiSym (-((8 * j + 3 : ℕ) : ℤ)) q = 1 := by
    have h1 : -((8 * j + 3 : ℕ) : ℤ) = (-1) * ((8 * j + 3 : ℕ) : ℤ) := by ring
    rw [h1, jacobiSym.mul_left, jacobiSym.at_neg_one hqodd, ZMod.χ₄_nat_one_mod_four hq4,
      jacobiSym.quadratic_reciprocity_one_mod_four' hmodd hq4, hJq]
    norm_num
  obtain ⟨b0, hb0⟩ := exists_sq_add_dvd q _ (ZMod.isSquare_of_jacobiSym_eq_one hJ)
  -- make `b` odd
  obtain ⟨b, hbodd, hb⟩ : ∃ b : ℤ, b % 2 = 1 ∧ (q : ℤ) ∣ b ^ 2 + ((8 * j + 3 : ℕ) : ℤ) := by
    by_cases hpar : b0 % 2 = 1
    · exact ⟨b0, hpar, hb0⟩
    · refine ⟨b0 + q, by omega, ?_⟩
      obtain ⟨c, hc⟩ := hb0
      exact ⟨c + 2 * b0 + q, by linear_combination hc⟩
  have h2dvd : (2 : ℤ) ∣ b ^ 2 + ((8 * j + 3 : ℕ) : ℤ) := by
    obtain ⟨k, hk⟩ : ∃ k, b = 2 * k + 1 := ⟨b / 2, by omega⟩
    exact ⟨2 * k ^ 2 + 2 * k + 4 * j + 2, by rw [hk]; push_cast; ring⟩
  have hcop2 : IsCoprime (2 : ℤ) (q : ℤ) := by
    obtain ⟨s, hs⟩ : ∃ s : ℤ, (q : ℤ) = 2 * s + 1 := ⟨(q : ℤ) / 2, by omega⟩
    exact ⟨-s, 1, by rw [hs]; ring⟩
  obtain ⟨h, hh⟩ := hcop2.mul_dvd h2dvd hb
  refine ⟨2 * q, b, h, by have := hq.pos; omega, ?_, ?_, by push_cast at hh ⊢; linarith⟩
  · have : ((8 * j + 3 : ℕ) : ℤ) ∣ ((2 * q + 1 : ℕ) : ℤ) := by
      push_cast; push_cast at hdvd; exact hdvd
    exact_mod_cast this
  · intro p hp hp4 hpq
    rcases (Nat.Prime.dvd_mul hp).mp hpq with h2 | h2
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp hq).mp h2
      omega

/-- **Legendre's three-square theorem** for squarefree numbers. -/
theorem three_squares_squarefree (m : ℕ) (hm : Squarefree m)
    (h8 : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) : (∃ x y z : ℕ, x^2+y^2+z^2=m) := by
  have hm0 : 0 < m := by omega
  have hcases : m % 4 = 1 ∨ m % 4 = 2 ∨ m % 8 = 3 := by omega
  rcases hcases with h | h | h
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_one m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_two m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_three m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb

/-- Full sufficiency of Legendre's three-square theorem for all `n : ℕ`. -/
theorem legendre_three_squares :
    ∀ n : ℕ, (∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) → (∃ x y z : ℕ, x^2+y^2+z^2=n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hne
    rcases n.eq_zero_or_pos with rfl | hpos
    · exact ⟨0, 0, 0, by norm_num⟩
    by_cases h4 : 4 ∣ n
    · obtain ⟨m, rfl⟩ := h4
      have hm_lt : m < 4 * m := by omega
      have hm_ne : ∀ a b : ℕ, m ≠ 4 ^ a * (8 * b + 7) := by
        intro a b hm
        apply hne (a + 1) b
        rw [hm, pow_succ]
        ring
      obtain ⟨x, y, z, hxyz⟩ := ih m hm_lt hm_ne
      exact ⟨2 * x, 2 * y, 2 * z, by linarith [hxyz]⟩
    · have hmod8 : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6 := by
        have hnot4 : n % 4 ≠ 0 := fun h0 => h4 (Nat.dvd_of_mod_eq_zero h0)
        have hnot7 : n % 8 ≠ 7 := by
          intro h7
          apply hne 0 (n / 8)
          simp only [pow_zero, one_mul]
          omega
        omega
      exact three_squares_of_squarefree three_squares_squarefree n hmod8

end OMAmo302465R1H2R1H2R1Legendre

namespace OMA.R_mo_302465_R1_H2_R1_H2_R1

-- Reusing the norm descent from https://github.com/lefttosolve2/open-math-agents/pull/290116
open Quaternion

private theorem round_coord (x k : ℤ) (hk : 0 < k) :
    ∃ t : ℤ, 4*(x-k*t)^2 ≤ k^2 ∧
      (4*(x-k*t)^2 = k^2 → 2*(x-k*t) = -k) := by
  let t := (2*x+k)/(2*k)
  have hlo := Int.emod_nonneg (2*x+k) (by omega : 2*k≠0)
  have hhi := Int.emod_lt_of_pos (2*x+k) (by omega : 0<2*k)
  have h := Int.emod_add_mul_ediv (2*x+k) (2*k)
  change _ + 2*k*t = _ at h
  have h₁ : 0 ≤ k+2*(x-k*t) := by linarith
  have h₂ : 0 < k-2*(x-k*t) := by linarith
  refine ⟨t,?_,?_⟩
  · nlinarith [mul_nonneg h₁ h₂.le]
  intro he
  by_contra hne
  have h₃ : 0 < k+2*(x-k*t) := by omega
  nlinarith [mul_pos h₃ h₂]

/-- The sole obstruction to strict rounding in dimension four occurs at
four simultaneous half-integers. In that case the squared length is a
multiple of the square of the denominator. -/
private theorem round_norm (h : ℍ[ℤ]) (k : ℤ) (hk : 0 < k) :
    ∃ l : ℍ[ℤ], normSq (h-k • l) < k^2 ∨ (k^2 ∣ normSq h ∧ k%2=0) := by
  obtain ⟨a,ha,ea⟩ := round_coord h.re k hk
  obtain ⟨b,hb,eb⟩ := round_coord h.imI k hk
  obtain ⟨c,hc,ec⟩ := round_coord h.imJ k hk
  obtain ⟨d,hd,ed⟩ := round_coord h.imK k hk
  refine ⟨⟨a,b,c,d⟩,?_⟩
  rw [normSq_def',normSq_def']
  change (h.re-k*a)^2+(h.imI-k*b)^2+(h.imJ-k*c)^2+(h.imK-k*d)^2 < k^2 ∨ _
  by_cases lt : (h.re-k*a)^2+(h.imI-k*b)^2+(h.imJ-k*c)^2+(h.imK-k*d)^2 < k^2
  · exact Or.inl lt
  specialize ea (by omega)
  specialize eb (by omega)
  specialize ec (by omega)
  specialize ed (by omega)
  right
  refine ⟨?_,by omega⟩
  refine ⟨a^2-a+(b^2-b)+(c^2-c)+(d^2-d)+1,?_⟩
  apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
  linear_combination (2*h.re+2*k*a-k)*ea + (2*h.imI+2*k*b-k)*eb +
    (2*h.imJ+2*k*c-k)*ec + (2*h.imK+2*k*d-k)*ed

private theorem minus_multiple (h l : ℍ[ℤ]) (k : ℤ) (hk : k ∣ normSq h) :
    k ∣ normSq (h-k • l) := by
  obtain ⟨s,hs⟩ := hk
  refine ⟨s+k*normSq l-2*(h*star l).re,?_⟩
  rw [sub_eq_add_neg,normSq_add,normSq_neg,normSq_smul,hs]
  simp only [star_neg,Quaternion.star_smul,mul_neg,mul_smul_comm,re_neg,re_smul,smul_eq_mul]
  ring

private theorem norm_descent {q : ℕ} (hp : q.Prime) (b : ℍ[ℤ]) (k : ℕ)
    (hk : 0 < k) (hlt : k < q) (h z : ℍ[ℤ])
    (hm : normSq h = (k:ℤ)*q) (he : h*b = (q:ℤ) • z) :
    ∃ g y : ℍ[ℤ], normSq g = q ∧ g*b = (q:ℤ) • y := by
  induction k using Nat.strong_induction_on generalizing h z with
  | h k ih =>
    by_cases h1 : k=1
    · exact ⟨h,z,by simpa [h1] using hm,he⟩
    have hq : 0 < (q:ℤ) := by exact_mod_cast hp.pos
    have hki : 0 < (k:ℤ) := by omega
    have nd : ¬ (k:ℤ)^2 ∣ normSq h := by
      rintro ⟨l,hl⟩
      rw [hm,sq,mul_assoc] at hl
      have d : (k:ℤ) ∣ q := ⟨l,mul_left_cancel₀ hki.ne' hl⟩
      rcases (Nat.dvd_prime hp).mp (Int.natCast_dvd_natCast.mp d) with e|e <;> omega
    obtain ⟨l,hl⟩ := round_norm h k hki
    have hr := hl.resolve_right (fun e => nd e.1)
    let r := h-(k:ℤ) • l
    have hr0 : 0 < normSq r := by
      refine lt_of_le_of_ne normSq_nonneg ?_
      intro hv
      have eq := sub_eq_zero.mp (normSq_eq_zero.mp hv.symm : h-(k:ℤ) • l=0)
      exact nd ⟨normSq l,by rw [eq,normSq_smul]⟩
    let g := (Quaternion.coe (q:ℤ)) - star l*h
    have hg : g*b = (q:ℤ) • (b-star l*z) := by
      unfold g
      rw [sub_mul,mul_assoc,he,mul_smul_comm,coe_mul_eq_smul,smul_sub]
    have gr : star r*h=(k:ℤ) • g := by
      unfold r g
      rw [star_sub,Quaternion.star_smul,sub_mul,star_mul_self,hm,Quaternion.coe_mul,
        coe_mul_eq_smul,smul_mul_assoc,smul_sub]
    have hd : (q:ℤ) ∣ normSq (star l*h) := by
      rw [map_mul,hm]
      exact ⟨normSq (star l)*k,by ring⟩
    have hgdiv : (q:ℤ) ∣ normSq g := by
      rw [← normSq_neg]
      unfold g
      rw [neg_sub, ← mul_one ((Quaternion.coe (q:ℤ))),coe_mul_eq_smul]
      exact minus_multiple _ _ _ hd
    obtain ⟨j,hj⟩ := hgdiv
    have hjr : normSq r = (k:ℤ)*j := by
      have eq := congrArg normSq gr
      rw [map_mul,normSq_star,hm,normSq_smul,hj] at eq
      apply mul_right_cancel₀ (mul_pos hki hq).ne'
      rw [eq]
      ring
    change normSq r < _ at hr
    rw [hjr] at hr0 hr
    have hj0 := pos_of_mul_pos_right hr0 hki.le
    rw [sq] at hr
    have hjlt := (mul_lt_mul_iff_right₀ hki).mp hr
    lift j to ℕ using hj0.le
    exact ih j (by omega) (by omega) (by omega) g (b-star l*z)
      (by rw [hj,mul_comm]) hg

/-- Lift an isotropic quaternion modulo q to a right factor of norm q.
The real component being a unit modulo q rules out the zero remainder. -/
private theorem divisor {q : ℕ} (hp : q.Prime) (ho : q%2=1)
    (b : ℍ[ℤ]) (hb : (q:ℤ) ∣ normSq b) (hu : ¬ (q:ℤ) ∣ b.re) :
    ∃ g y : ℍ[ℤ], normSq g = q ∧ g*b = (q:ℤ) • y := by
  have hq : 0 < (q:ℤ) := by exact_mod_cast hp.pos
  obtain ⟨l,hl⟩ := round_norm (star b) q hq
  have lt := hl.resolve_right (fun he => by omega)
  let r := star b - (q:ℤ) • l
  have pos : 0 < normSq r := by
    refine lt_of_le_of_ne normSq_nonneg ?_
    intro hv
    have ee := sub_eq_zero.mp (normSq_eq_zero.mp hv.symm : star b - (q:ℤ) • l=0)
    have er := congrArg QuaternionAlgebra.re ee
    rw [re_star,re_smul,smul_eq_mul] at er
    exact hu ⟨l.re,er⟩
  have hr : (q:ℤ) ∣ normSq r := minus_multiple _ _ _ (by rw [normSq_star]; exact hb)
  obtain ⟨k,hk⟩ := hr
  change normSq r < _ at lt
  rw [hk] at pos lt
  have hk0 := pos_of_mul_pos_right pos hq.le
  rw [sq] at lt
  have hkq := (mul_lt_mul_iff_right₀ hq).mp lt
  lift k to ℕ using hk0.le
  obtain ⟨u,hu⟩ := hb
  apply norm_descent hp b k (by omega) (by omega) r (Quaternion.coe u - l*b)
    (by rw [hk,mul_comm])
  unfold r
  rw [sub_mul,star_mul_self,hu,Quaternion.coe_mul,coe_mul_eq_smul,smul_mul_assoc,smul_sub]

/-- A nontrivial odd squarefree core has a quadratic nonresidue.
Choose it independently at one prime and take 1 at all the others. -/
private theorem nonres {m : ℕ} (hm : Squarefree m) (ho : m%8=1) (hn : m≠1) :
    ∃ r : ℕ, r.Coprime m ∧ jacobiSym r m = -1 := by
  obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd hn
  obtain ⟨k,rfl⟩ := hpm
  have pk := Nat.coprime_of_squarefree_mul hm
  have po : p ≠ 2 := by intro h; subst p; omega
  have kn : k ≠ 0 := by intro h; simp [h] at ho
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨s,hs⟩ := FiniteField.exists_nonsquare (show ringChar (ZMod p) ≠ 2 by rwa [ZMod.ringChar_zmod_n])
  have hs0 : s ≠ 0 := fun e => hs (e.symm ▸ IsSquare.zero)
  have sc : s.val.Coprime p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    exact hs0 (by simpa using (ZMod.natCast_eq_zero_iff s.val p).mpr h)
  obtain ⟨r,rp,rk⟩ := Nat.chineseRemainder pk s.val 1
  refine ⟨r, Nat.coprime_mul_iff_right.mpr ⟨?_,?_⟩, ?_⟩
  · exact rp.gcd_eq.trans sc
  · exact rk.gcd_eq.trans (Nat.coprime_one_left _)
  rw [jacobiSym.mul_right' _ hp.ne_zero kn]
  have j : jacobiSym r p = -1 := by
    apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
    push_cast
    rw [(ZMod.natCast_eq_natCast_iff r s.val p).mpr rp,ZMod.natCast_zmod_val]
    exact hs
  have k1 : jacobiSym r k = jacobiSym 1 k := by
    apply jacobiSym.mod_left'
    have e : (r:ℤ) % (k:ℤ) = ((1:ℕ):ℤ) % (k:ℤ) := by exact_mod_cast (show r%k=1%k from rk)
    simpa using e
  rw [j,k1,jacobiSym.one_left,mul_one]

/-- A split prime in the class 3 mod 4 will exchange the two kinds of
three-square representations. Dirichlet lets us take it larger than m. -/
private theorem aux_prime {m : ℕ} (hm : Squarefree m) (ho : m%8=1) (hn : m≠1) :
    ∃ (q : ℕ) (t : ℤ), q.Prime ∧ q%4=3 ∧ (q:ℤ) ∣ t^2+m ∧ ¬ (q:ℤ) ∣ t := by
  obtain ⟨r,hr,hj⟩ := nonres hm ho hn
  have m4 : m.Coprime 4 := by
    have h : m.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
    exact h.pow_right 2
  obtain ⟨a,am,a4⟩ := Nat.chineseRemainder m4 r 3
  have ca : a.Coprime (m*4) := Nat.coprime_mul_iff_right.mpr
    ⟨am.gcd_eq.trans hr,a4.gcd_eq.trans (by decide : Nat.Coprime 3 4)⟩
  obtain ⟨q,hqm,hq,ha⟩ := Nat.forall_exists_prime_gt_and_modEq m (by omega) ca
  have eq := (ha.of_dvd (dvd_mul_right m 4)).trans am
  have q4 : q%4=3 := (ha.of_dvd (dvd_mul_left 4 m)).trans a4
  have qo : Odd q := Nat.odd_iff.mpr (by omega)
  have jq : jacobiSym q m = jacobiSym r m := by
    apply jacobiSym.mod_left'
    exact_mod_cast (show q%m=r%m from eq)
  have J : jacobiSym (-(m:ℤ)) q = 1 := by
    rw [jacobiSym.neg _ qo,ZMod.χ₄_nat_three_mod_four q4,
        jacobiSym.quadratic_reciprocity_one_mod_four (by omega) qo, jq, hj]
    norm_num
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨t,ht⟩ := OMAmo302465R1H2R1H2R1Legendre.exists_sq_add_dvd q (m:ℤ)
    (ZMod.isSquare_of_jacobiSym_eq_one J)
  refine ⟨q,t,hq,q4,ht,?_⟩
  intro d
  have dm : (q:ℤ) ∣ (m:ℤ) := (dvd_add_right (dvd_pow d (by decide : 2≠0))).mp ht
  exact (not_le_of_gt hqm) (Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp dm))

private theorem sq4 (x : ℤ) : x^2%4 = x%2 := by
  have e := Int.emod_add_mul_ediv x 2
  have h : x^2 = (x%2)^2 + 4 * (x/2*(x%2+x/2)) := by
    linear_combination -(x+x%2+2*(x/2))*e
  have : x%2=0 ∨ x%2=1 := by omega
  rcases this with h'|h' <;> rw [h'] at h ⊢ <;> norm_num at h <;> omega

private theorem sq8 (x : ℤ) :
    (x%2=1 ∧ x^2%8=1) ∨ (x%4=0 ∧ x^2%8=0) ∨ (x%4=2 ∧ x^2%8=4) := by
  have e := Int.emod_add_mul_ediv x 4
  have h : x^2 = (x%4)^2 + 8 * (x/4*(x%4+2*(x/4))) := by
    linear_combination -(x+x%4+4*(x/4))*e
  have lo : 0 ≤ x%4 := by omega
  have hi : x%4 < 4 := by omega
  interval_cases x%4 <;> norm_num at h <;> omega

private theorem parity (u v : ℤ) : u*v%2 = (u%2)*(v%2) := by
  rw [Int.mul_emod]
  have hv : v%2=0 ∨ v%2=1 := by omega
  rcases hv with h|h <;> simp [h]

private theorem offdiag (a b c d : ℤ) (h : (a^2+b^2+c^2+d^2)%4=3) :
    (b*c+a*d)%2=1 ∧ (b*d-a*c)%2=1 := by
  have e : a%2+b%2+c%2+d%2=3 := by
    have := sq4 a
    have := sq4 b
    have := sq4 c
    have := sq4 d
    omega
  have cases : ((b%2)*(c%2) + (a%2)*(d%2))%2=1 ∧ ((b%2)*(d%2)-(a%2)*(c%2))%2=1 := by
    have ha : a%2=0 ∨ a%2=1 := by omega
    have hb : b%2=0 ∨ b%2=1 := by omega
    have hc : c%2=0 ∨ c%2=1 := by omega
    rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases hc with hc|hc <;>
      simp only [ha,hb,hc] at e ⊢ <;> omega
  have h₁ := parity b c
  have h₂ := parity a d
  have h₃ := parity b d
  have h₄ := parity a c
  omega

set_option maxHeartbeats 800000 in
/-- The last two coordinates of an Euler rotation. The input and output
are scaled by q only when the quaternion is a left divisor. -/
private theorem rows (g w : ℍ[ℤ]) (x y z t q k : ℤ)
    (hq : q ≠ 0) (hg : normSq g=q*k)
    (h : g*(@id ℍ[ℤ] ⟨t,x,y,z⟩)=q • w) :
    ∃ X Y Z : ℤ, X^2+Y^2+Z^2=k^2*(x^2+y^2+z^2) ∧
      q*Y=normSq g*y + 2*((g.imI*g.imJ+g.re*g.imK)*x -
        (g.imI^2+g.imK^2)*y + (g.imJ*g.imK-g.re*g.imI)*z) ∧
      q*Z=normSq g*z + 2*((g.imI*g.imK-g.re*g.imJ)*x +
        (g.imJ*g.imK+g.re*g.imI)*y - (g.imI^2+g.imJ^2)*z) := by
  let s := w*star g
  have e : g*(@id ℍ[ℤ] ⟨t,x,y,z⟩)*star g = q • s := by rw [h,smul_mul_assoc]
  have er : q*s.re = normSq g*t := by
    rw [← smul_eq_mul, ← re_smul, ← e, normSq_def']
    simp only [imI_mul,imJ_mul,imK_mul,re_mul,imI_star,imJ_star,imK_star,re_star]
    dsimp only [id]
    ring
  refine ⟨s.imI,s.imJ,s.imK,?_,?_,?_⟩
  · have en := congrArg normSq e
    rw [map_mul,map_mul,normSq_star,normSq_smul,normSq_def' s,
      normSq_def' (@id ℍ[ℤ] ⟨t,x,y,z⟩),hg] at en
    dsimp only [id] at en
    rw [hg] at er
    apply mul_left_cancel₀ (pow_ne_zero 2 hq)
    linear_combination -en - (q*s.re+q*k*t)*er
  · rw [← smul_eq_mul, ← imJ_smul, ← e,normSq_def']
    simp only [imI_mul,imJ_mul,imK_mul,re_mul,imI_star,imJ_star,imK_star,re_star]
    dsimp only [id]
    ring
  · rw [← smul_eq_mul, ← imK_smul, ← e,normSq_def']
    simp only [imI_mul,imJ_mul,imK_mul,re_mul,imI_star,imJ_star,imK_star,re_star]
    dsimp only [id]
    ring

private theorem row_mod (p u v w x y z : ℤ) (hp : p%2=1) (hu : u%2=1)
    (hx : x%2=1) (hy : y%2=0) (hz : z%2=0) :
    (p*y + 2*(u*x+v*y+w*z))%4=(y+2)%4 := by
  have e : (p-1)*y=4*((p/2)*(y/2)) := by
    have h₁ : p-1=2*(p/2) := by omega
    have h₂ : y=2*(y/2) := by omega
    linear_combination y*h₁+2*(p/2)*h₂
  have ex := parity u x
  have ey := parity v y
  have ez := parity w z
  rw [hu,hx] at ex
  rw [hy,mul_zero] at ey
  rw [hz,mul_zero] at ez
  rw [sub_mul,one_mul] at e
  omega

private theorem both_classes {m : ℕ} (hm : Squarefree m) (ho : m%8=1) (hn : m≠1)
    (i : ℤ) (hi : i=0 ∨ i=2) :
    ∃ x y z : ℤ, x^2+y^2+z^2=(m:ℤ) ∧ x%2=1 ∧ y%4=i ∧ z%4=i := by
  have hmod : (m:ℤ)%8=1 := by exact_mod_cast ho
  obtain ⟨a,b,c,h⟩ := OMAmo302465R1H2R1H2R1Legendre.legendre_three_squares m (by
    intro r s he
    cases r with
    | zero => simp at he; omega
    | succ r =>
      have : 4 ∣ m := ⟨4^r*(8*s+7),by rw [he,pow_succ]; ring⟩
      omega)
  have h₀ : (a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2=m := by exact_mod_cast h
  obtain ⟨x,y,z,he,hx⟩ : ∃ x y z : ℤ, x^2+y^2+z^2=(m:ℤ) ∧ x%2=1 := by
    by_cases ha : (a:ℤ)%2=1
    · exact ⟨a,b,c,h₀,ha⟩
    by_cases hb : (b:ℤ)%2=1
    · exact ⟨b,a,c,by linarith,hb⟩
    refine ⟨c,a,b,by linarith,?_⟩
    have := sq4 a
    have := sq4 b
    have := sq4 c
    omega
  clear h₀ h a b c
  have eo : (y%4=0 ∧ z%4=0) ∨ (y%4=2 ∧ z%4=2) := by
    have := sq8 x
    have := sq8 y
    have := sq8 z
    omega
  by_cases eq : y%4=i
  · exact ⟨x,y,z,he,hx,eq,by omega⟩
  obtain ⟨q,t,hp,hq,hd,hu⟩ := aux_prime hm ho hn
  let B : ℍ[ℤ] := ⟨t,x,y,z⟩
  have div : (q:ℤ) ∣ normSq B := by
    rw [normSq_def']
    change (q:ℤ) ∣ t^2+x^2+y^2+z^2
    rw [add_assoc (t^2) (x^2),add_assoc (t^2),he]
    exact hd
  obtain ⟨g,w,hg,hw⟩ := divisor hp (by omega) B div hu
  obtain ⟨X,Y,Z,en,ey,ez⟩ := rows g w x y z t q 1 (by omega) (by simpa using hg) hw
  rw [one_pow,one_mul,he] at en
  have h4 : (q:ℤ)%4=3 := by exact_mod_cast hq
  have ho' : (q:ℤ)%2=1 := by omega
  have od := offdiag g.re g.imI g.imJ g.imK (by rw [← normSq_def',hg]; exact h4)
  rw [hg,sub_eq_add_neg,← neg_mul] at ey
  rw [hg] at ez
  have hY := row_mod q _ (-(g.imI^2+g.imK^2)) (g.imJ*g.imK-g.re*g.imI)
    x y z ho' od.1 hx (by omega) (by omega)
  have hZ := row_mod q _ (-(g.imI^2+g.imJ^2)) (g.imJ*g.imK+g.re*g.imI)
    x z y ho' od.2 hx (by omega) (by omega)
  rw [← ey,Int.mul_emod (q:ℤ) Y,h4] at hY
  have ez' : (q:ℤ)*Z = (q:ℤ)*z + 2*((g.imI*g.imK-g.re*g.imJ)*x +
      -(g.imI^2+g.imJ^2)*z + (g.imJ*g.imK+g.re*g.imI)*y) := by rw [ez]; ring
  rw [← ez',Int.mul_emod (q:ℤ) Z,h4] at hZ
  refine ⟨X,Y,Z,en,?_,by omega,by omega⟩
  have := sq4 X
  have := sq4 Y
  have := sq4 Z
  omega

/-- For p = 1 mod 8, apply Legendre to p-4 = 5 mod 8. Exactly one
coordinate is odd, one is twice an odd number and one is a multiple of 4.
For p = 5 mod 8 the ordinary two-square theorem already suffices. -/
private theorem orient {p : ℕ} (hp : p.Prime) (h : p%4=1) :
    ∃ g : ℍ[ℤ], normSq g=p ∧ g.re%2=1 ∧ g.imI%2=0 ∧
      g.imJ%4=2 ∧ g.imK%4=0 := by
  have h₀ : (p:ℤ)%4=1 := by exact_mod_cast h
  by_cases h5 : p%8=5
  · have h₅ : (p:ℤ)%8=5 := by exact_mod_cast h5
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨a,c,e⟩ := Nat.Prime.sq_add_sq (show p%4≠3 by omega)
    have eq : (a:ℤ)^2+(c:ℤ)^2=p := by exact_mod_cast e
    have := sq8 a
    have := sq8 c
    by_cases ha : (a:ℤ)%2=1
    · exact ⟨⟨a,0,c,0⟩,by
        change normSq (@id ℍ[ℤ] ⟨a,0,c,0⟩) = (p:ℤ)
        rw [normSq_def']
        simpa [id] using eq,ha,rfl,by dsimp; omega,rfl⟩
    · refine ⟨⟨c,0,a,0⟩,?_,by dsimp; omega,rfl,by dsimp; omega,rfl⟩
      change normSq (@id ℍ[ℤ] ⟨c,0,a,0⟩) = (p:ℤ)
      rw [normSq_def']
      simpa [id,add_comm] using eq
  have := hp.two_le
  have he : (p-4)%8=5 := by omega
  obtain ⟨a,b,d,es⟩ := OMAmo302465R1H2R1H2R1Legendre.legendre_three_squares (p-4) (by
    intro r s heq
    cases r with
    | zero => simp at heq; omega
    | succ r =>
      have : 4 ∣ (p-4) := ⟨4^r*(8*s+7),by rw [heq,pow_succ]; ring⟩
      omega)
  have eq : (a:ℤ)^2+(b:ℤ)^2+(d:ℤ)^2=((p-4:ℕ):ℤ) := by exact_mod_cast es
  have hv : ((p-4:ℕ):ℤ)%8=5 := by exact_mod_cast he
  have := sq8 a
  have := sq8 b
  have := sq8 d
  obtain ⟨u,v,w,hu,hv,hw,hs⟩ :
      ∃ u v w : ℤ, u%2=1 ∧ v%4=2 ∧ w%4=0 ∧ u^2+v^2+w^2+4=(p:ℤ) := by
    by_cases ha : (a:ℤ)%2=1
    · by_cases hb : (b:ℤ)%4=2
      · exact ⟨a,b,d,ha,hb,by omega,by omega⟩
      · exact ⟨a,d,b,ha,by omega,by omega,by omega⟩
    by_cases hb : (b:ℤ)%2=1
    · by_cases ha' : (a:ℤ)%4=2
      · exact ⟨b,a,d,hb,ha',by omega,by omega⟩
      · exact ⟨b,d,a,hb,by omega,by omega,by omega⟩
    by_cases ha' : (a:ℤ)%4=2
    · exact ⟨d,a,b,by omega,ha',by omega,by omega⟩
    · exact ⟨d,b,a,by omega,by omega,by omega,by omega⟩
  refine ⟨⟨u,v,2,w⟩,?_,hu,show v%2=0 by omega,rfl,hw⟩
  change normSq (@id ℍ[ℤ] ⟨u,v,2,w⟩) = (p:ℤ)
  rw [normSq_def']
  change u^2+v^2+(2:ℤ)^2+w^2=_
  linarith

private theorem pack {M X Y Z : ℤ} (hs : X^2+Y^2+Z^2=M) (hy : Y%4=0)
    (he : (Y-Z)%8=0) : ∃ w y z : ℤ, M=w^2+32*y^2+32*z^2 := by
  obtain ⟨u,hu⟩ : (8:ℤ) ∣ Y+Z := by omega
  obtain ⟨v,hv⟩ : (8:ℤ) ∣ Y-Z := by omega
  refine ⟨X,u,v,?_⟩
  have ey : Y=4*u+4*v := by omega
  have ez : Z=4*u-4*v := by omega
  rw [←hs,ey,ez]
  ring

private theorem mul4 (x y : ℤ) (hy : y%4=0) : x*y%4=0 := by
  rw [Int.mul_emod,hy,mul_zero]
  decide

private theorem diag8 (p y : ℤ) (hp : p%2=1) (hy : y%4=0) :
    p*y%8=y%8 := by
  have h : p*y-y=8*((p/2)*(y/4)) := by
    have h₁ : p-1=2*(p/2) := by omega
    have h₂ : y=4*(y/4) := by omega
    linear_combination y*h₁+2*(p/2)*h₂
  omega

/-- When p ≡ 1 mod 4 the rotation changes just one of the even
coordinates by 4 mod 8. If they already match, use scalar multiplication. -/
private theorem lift_one {p m : ℕ} (hp : p.Prime) (h : p%4=1) (x y z : ℤ)
    (hs : x^2+y^2+z^2=(m:ℤ)) (hx : x%2=1) (hy : y%4=0) (hz : z%4=0) :
    ∃ a b c : ℤ, (p:ℤ)^2*m=a^2+32*b^2+32*c^2 := by
  by_cases he : (y-z)%8=0
  · obtain ⟨a,b,c,eq⟩ := pack hs hy he
    exact ⟨p*a,p*b,p*c,by rw [eq]; ring⟩
  obtain ⟨g,hg,ha,hb,hc,hd⟩ := orient hp h
  have ho : (p:ℤ)%2=1 := by omega
  obtain ⟨X,Y,Z,en,ey,ez⟩ := rows g (g*(@id ℍ[ℤ] ⟨0,x,y,z⟩)) x y z 0 1 p
    (by decide) (by rw [one_mul]; exact hg) (by rw [one_smul])
  rw [hs] at en
  rw [one_mul,hg] at ey ez
  have h₁ : g.imI*g.imJ%4=0 := by
    rw [Int.mul_emod,hc]
    omega
  have h₂ := mul4 g.re g.imK hd
  have h₃ := mul4 g.imI g.imK hd
  have h₄ : g.re*g.imJ%4=2 := by
    rw [Int.mul_emod,hc]
    omega
  have ux : (g.imI*g.imJ+g.re*g.imK)*x%4=0 := by
    rw [mul_comm, mul4 _ _ (by omega)]
  have vx : (g.imI*g.imK-g.re*g.imJ)*x%4=2 := by
    rw [Int.mul_emod, show (g.imI*g.imK-g.re*g.imJ)%4=2 by omega]
    omega
  have := diag8 p y ho hy
  have := diag8 p z ho hz
  have := mul4 (g.imI^2+g.imK^2) y hy
  have := mul4 (g.imJ*g.imK-g.re*g.imI) z hz
  have := mul4 (g.imJ*g.imK+g.re*g.imI) y hy
  have := mul4 (g.imI^2+g.imJ^2) z hz
  exact pack en (by omega) (by omega)

/-- Changing the sign of y switches the discrepancy by 4 modulo 8. -/
private theorem lift_three {p m : ℕ} (hp : p.Prime) (h : p%4=3) (x y z : ℤ)
    (hs : x^2+y^2+z^2=(m:ℤ)) (hx : x%2=1) (hy : y%4=2) (hz : z%4=2) :
    ∃ a b c : ℤ, (p:ℤ)^2*m=a^2+32*b^2+32*c^2 := by
  obtain ⟨a,b,c,d,hn⟩ := hp.sum_four_squares
  let g : ℍ[ℤ] := ⟨a,b,c,d⟩
  have hg : normSq g=(p:ℤ) := by
    rw [normSq_def']
    change (a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2+(d:ℤ)^2=_
    exact_mod_cast hn
  have odd : (p:ℤ)%2=1 := by omega
  have od := offdiag g.re g.imI g.imJ g.imK (by
    rw [← normSq_def',hg]; exact_mod_cast h)
  obtain ⟨X,Y,Z,en,ey,ez⟩ := rows g (g*(@id ℍ[ℤ] ⟨0,x,y,z⟩)) x y z 0 1 p
    (by decide) (by rw [one_mul]; exact hg) (by rw [one_smul])
  rw [hs] at en
  rw [one_mul,hg] at ey ez
  have hY : Y%4=0 := by
    have hh := row_mod p _ (-(g.imI^2+g.imK^2)) (g.imJ*g.imK-g.re*g.imI)
      x y z odd od.1 hx (by omega) (by omega)
    rw [ey,sub_eq_add_neg,←neg_mul]
    exact hh.trans (by omega)
  have hZ : Z%4=0 := by
    have hh := row_mod p _ (-(g.imI^2+g.imJ^2)) (g.imJ*g.imK+g.re*g.imI)
      x z y odd od.2 hx (by omega) (by omega)
    rw [ez, show (g.imI*g.imK-g.re*g.imJ)*x+(g.imJ*g.imK+g.re*g.imI)*y-
      (g.imI^2+g.imJ^2)*z = (g.imI*g.imK-g.re*g.imJ)*x+
      -(g.imI^2+g.imJ^2)*z+(g.imJ*g.imK+g.re*g.imI)*y by ring]
    exact hh.trans (by omega)
  by_cases same : (Y-Z)%8=0
  · exact pack en hY same
  obtain ⟨X',Y',Z',en',ey',ez'⟩ := rows g (g*(@id ℍ[ℤ] ⟨0,x,-y,z⟩)) x (-y) z 0 1 p
    (by decide) (by rw [one_mul]; exact hg) (by rw [one_smul])
  rw [neg_sq,hs] at en'
  rw [one_mul,hg] at ey' ez'
  have eY : Y'-Y = -2*((p:ℤ)*y)+4*((g.imI^2+g.imK^2)*y) := by rw [ey',ey]; ring
  have eZ : Z'-Z = -4*((g.imJ*g.imK+g.re*g.imI)*y) := by rw [ez',ez]; ring
  have hp2 : (p:ℤ)*y%4=2 := by rw [Int.mul_emod,hy]; omega
  have := parity (g.imI^2+g.imK^2) y
  have := parity (g.imJ*g.imK+g.re*g.imI) y
  have he : y%2=0 := by omega
  simp only [he,mul_zero] at *
  exact pack en' (by omega) (by omega)

/-- In the entire residue class 1 mod 8, every exception to the
diagonal ternary form (1,32,32) is squarefree. -/
theorem repeated (n : ℕ) (ho : n%8=1) (hr : ¬ Squarefree n) :
    ∃ w y z : ℤ, (n:ℤ)=w^2+32*y^2+32*z^2 := by
  obtain ⟨m,s,hs,hm⟩ := Nat.sq_mul_squarefree n
  have hs1 : s≠1 := by
    intro h
    simp [h] at hs
    exact hr (hs ▸ hm)
  have hso : s%2=1 := by
    by_contra h
    have hd : 2 ∣ s := by omega
    have : 2 ∣ n := hs ▸ dvd_mul_of_dvd_left (dvd_pow hd (by decide : 2≠0)) _
    omega
  have he : s^2%8=1 := by
    have t := sq8 s
    have : (s:ℤ)^2%8=1 := by omega
    exact_mod_cast this
  have mo : m%8=1 := by
    rw [←hs,Nat.mul_mod,he,one_mul,Nat.mod_mod] at ho
    exact ho
  by_cases me : m=1
  · subst m
    simp at hs
    exact ⟨s,0,0,by simp [←hs]⟩
  obtain ⟨p,hp,hps⟩ := Nat.exists_prime_and_dvd hs1
  have po : p%2=1 := by
    have hd : ¬ 2 ∣ p := fun e => (show ¬2 ∣ s by omega) (e.trans hps)
    omega
  have rep : ∃ a b c : ℤ, (p:ℤ)^2*m=a^2+32*b^2+32*c^2 := by
    by_cases p₁ : p%4=1
    · obtain ⟨x,y,z,e,hx,hy,hz⟩ := both_classes hm mo me 0 (Or.inl rfl)
      exact lift_one hp p₁ x y z e hx hy hz
    · obtain ⟨x,y,z,e,hx,hy,hz⟩ := both_classes hm mo me 2 (Or.inr rfl)
      exact lift_three hp (by omega) x y z e hx hy hz
  obtain ⟨a,b,c,e⟩ := rep
  obtain ⟨r,rfl⟩ := hps
  refine ⟨r*a,r*b,r*c,?_⟩
  rw [←hs]
  push_cast
  linear_combination (r:ℤ)^2*e

/-- Roots of 49 modulo 32 are ±7 modulo 16. With that sign convention
the remaining two-square problem is an ordinary factorization test. -/
private theorem from_shift {n : ℕ} {t : ℤ} {r : ℕ}
    (he : (n:ℤ)=(16*t+7)^2+32*r)
    (hf : ∀ q ∈ r.primeFactors, q%4=3 → Even (padicValNat q r)) :
    ∃ w y z : ℤ, (n:ℤ)=w^2+32*y^2+32*z^2 := by
  obtain ⟨u,v,hu⟩ := Nat.eq_sq_add_sq_iff.mpr hf
  refine ⟨16*t+7,u,v,?_⟩
  rw [he,hu]
  push_cast
  ring

/-- Prime values left after testing the nine shifts closest to zero. -/
def H1 : Prop :=
  ∀ a b n : ℕ, 3≤a → (a,b)≠(3,0) → n+15=4^a*(8*b+7) → n.Prime →
    (∀ t : ℤ, |t|≤4 → ∀ r : ℕ, (n:ℤ)=(16*t+7)^2+32*r →
      ∃ q ∈ r.primeFactors, q%4=3 ∧ ¬ Even (padicValNat q r)) →
    ∃ (t : ℤ) (r : ℕ), (n:ℤ)=(16*t+7)^2+32*r ∧
      ∀ q ∈ r.primeFactors, q%4=3 → Even (padicValNat q r)

/-- Composite squarefree values left after the same tests. -/
def H2 : Prop :=
  ∀ a b n : ℕ, 3≤a → (a,b)≠(3,0) → n+15=4^a*(8*b+7) → Squarefree n → ¬n.Prime →
    (∀ t : ℤ, |t|≤4 → ∀ r : ℕ, (n:ℤ)=(16*t+7)^2+32*r →
      ∃ q ∈ r.primeFactors, q%4=3 ∧ ¬ Even (padicValNat q r)) →
    ∃ (t : ℤ) (r : ℕ), (n:ℤ)=(16*t+7)^2+32*r ∧
      ∀ q ∈ r.primeFactors, q%4=3 → Even (padicValNat q r)

theorem main : H1 → H2 → OMA.R_mo_302465_R1_H2_R1.H2 := by
  intro h₁ h₂ a b ha hab
  obtain ⟨k,hk⟩ : 64 ∣ 4^a*(8*b+7) :=
    dvd_mul_of_dvd_left (show 4^3 ∣ 4^a from pow_dvd_pow 4 ha) _
  have hk0 : k ≠ 0 := by
    intro h
    have : 0 < 4^a*(8*b+7) := by positivity
    rw [h] at hk
    omega
  let n := 4^a*(8*b+7)-15
  have he : n+15=4^a*(8*b+7) := by unfold n; omega
  have hn : n%8=1 := by omega
  have cast : ((4 ^ a * (8 * b + 7) + 1 : ℕ) : ℤ) - 16 = (n:ℤ) := by omega
  rw [cast]
  by_cases hs : Squarefree n
  · by_cases bad : ∀ t : ℤ, |t|≤4 → ∀ r : ℕ, (n:ℤ)=(16*t+7)^2+32*r →
        ∃ q ∈ r.primeFactors, q%4=3 ∧ ¬ Even (padicValNat q r)
    · obtain ⟨t,r,eq,hf⟩ := (em n.Prime).elim
        (fun hp => h₁ a b n ha hab he hp bad) (fun hp => h₂ a b n ha hab he hs hp bad)
      exact from_shift eq hf
    · push Not at bad
      obtain ⟨t,_,r,eq,hf⟩ := bad
      exact from_shift eq hf
  exact repeated n hn hs

end OMA.R_mo_302465_R1_H2_R1_H2_R1
