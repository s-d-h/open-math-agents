import Mathlib

/-!
A284343 (i) and A273432 (i), partial results.

See PowerEight.tallEven and PowerEight.tallEven_cubes for the unconditional
theorems on all n congruent to 2 mod 4 with n at least 729^164.
PowerEight.partial5 reduces the full conjecture to OddCase and BoundedTen.
-/

section
namespace PowerEight
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a279522.R1.H2.R1.H2.lean (via LTS Wiki)
-- The three-square theorem below is from merged proofs/mo-302465.R1.H1.lean.
-- Port: Legendre three-square theorem from proofs/Erdos1107.erdos_1107.variants.two.R2.H1.lean
-- Step Erdos1107.erdos_1107.variants.two.R2.H1: Legendre's three-square theorem (sufficiency).
-- Reuses the squarefree three-square core (via Dirichlet and Minkowski) from the merged
-- proofs proofs/OeisA241898.conjecture_2.lean and proofs/oeis-a377224.R1.H1.lean, adding the
-- strong-induction 4^a reduction and n = 0 case for all natural numbers not of the form 4^a * (8*b + 7).

open MeasureTheory

namespace OMAmo302465R1H1Legendre

/-- Reduction of the three-square theorem to squarefree numbers. -/
theorem three_squares_of_squarefree
    (T : ∀ m : ℕ, Squarefree m →
      (m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) → (∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m)) :
    ∀ k : ℕ, (k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3 ∨ k % 8 = 5 ∨ k % 8 = 6) → (∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = k) := by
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
    (hb : (Q : ℤ) * h = b ^ 2 + m) : (∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m) := by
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
    (h8 : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) : (∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m) := by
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
    ∀ n : ℕ, (∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) → (∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n) := by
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

end OMAmo302465R1H1Legendre
end PowerEight
end

section
namespace PowerEight

def Target : Prop :=
    ∀ c : ℕ, c = 1 ∨ c = 2 ∨ c = 4 → ∀ n : ℕ, ∃ x y z w : ℕ, y ≤ z ∧
      x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      ((c : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, (c : ℤ) * (2 * x + y - z) = 8 ^ j)

-- The exact first conjunct in statements/oeis-a273432.lean.
def CubeTarget : Prop :=
    (∀ c ∈ ({1, 2, 4} : Finset ℤ), ∀ n : ℕ, ∃ x y z w : ℕ, y ≤ z ∧
      n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      ∃ m : ℕ, c * (2 * (x : ℤ) + y - z) = (m : ℤ) ^ 3)

theorem cubes_of_powers (h : Target) : CubeTarget := by
  intro c hc n
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  have hc' : c.toNat = 1 ∨ c.toNat = 2 ∨ c.toNat = 4 := by omega
  obtain ⟨x,y,z,w,hle,he,hp⟩ := h c.toNat hc' n
  rw [Int.toNat_of_nonneg (show 0 ≤ c by omega)] at hp
  refine ⟨x,y,z,w,hle,he.symm,?_⟩
  rcases hp with hp | ⟨j,hj⟩
  · exact ⟨0,by simpa using hp⟩
  · refine ⟨2^j,?_⟩
    rw [hj]
    push_cast
    rw [← pow_mul,mul_comm,pow_mul]
    rfl

def Rep (n : ℕ) (s : ℤ) : Prop :=
  ∃ x y z w : ℕ, y ≤ z ∧ x^2+y^2+z^2+w^2 = n ∧ 2*(x:ℤ)+y-z=s

def Cone (n : ℕ) (s : ℤ) : Prop :=
  ∃ A B W : ℤ, 6*(n:ℤ)-s^2=2*A^2+3*B^2+6*W^2 ∧
    3 ∣ A+s ∧ B%2=s%2 ∧ 0 ≤ 2*A-s ∧ 2*A-s ≤ 3*B

theorem cone_of_rep {n : ℕ} {s : ℤ} (h : Rep n s) : Cone n s := by
  obtain ⟨x,y,z,w,h1,rfl,rfl⟩ := h
  refine ⟨3*(x:ℤ)-(2*x+y-z),y+z,w,?_,by omega,by omega,by omega,by omega⟩
  push_cast
  ring

theorem rep_of_cone {n : ℕ} {s : ℤ} (hs : 0 ≤ s) (h : Cone n s) : Rep n s := by
  obtain ⟨A,B,W,hn,ha,hb,hl,hu⟩ := h
  let x := (A+s)/3
  let y := (B+s)/2-x
  let z := B-y
  have h1 : A=3*x-s := by unfold x; omega
  have h2 : 2*x+y-z=s := by unfold z y; omega
  have h3 : B=y+z := by unfold z;omega
  have h4 : 0 ≤ x := by omega
  have h5 : 0 ≤ y := by omega
  have h6 : y ≤ z := by omega
  refine ⟨x.toNat,y.toNat,z.toNat,W.natAbs,by omega,?_,?_⟩
  · apply Int.ofNat_inj.mp
    push_cast
    rw [Int.toNat_of_nonneg h4,Int.toNat_of_nonneg h5,Int.toNat_of_nonneg (h5.trans h6),
      sq_abs]
    rw [h1,h3,← h2] at hn
    linarith only [hn]
  · omega

/-- The progression 10 modulo 16 admits no linear value divisible by eight. -/
theorem strict {n : ℕ} (hn : n%16=10) {s : ℤ} (h : Rep n s) : ¬8 ∣ s := by
  have obs : ∀ u v w : ZMod 16, 3*u^2+2*v^2+w^2 ≠ 10 := by decide +kernel
  obtain ⟨x,y,z,w,_,he,hs⟩ := h
  rintro ⟨k,hk⟩
  have hint : (x:ℤ)^2+y^2+z^2+w^2=n := by exact_mod_cast he
  rw [show (z:ℤ)=2*x+y-8*k by omega] at hint
  have e : 3*(x:ℤ)^2+2*((x:ℤ)+y)^2+w^2=n+16*(k*(2*x+y-4*k)) := by
    linarith only [hint]
  apply obs x (x+y) w
  have eq := congrArg (fun i : ℤ => (i:ZMod 16)) e
  have h16 : (16:ZMod 16)=0 := by decide
  have hn' : (n:ZMod 16)=10 := by
    rw [← ZMod.natCast_mod n 16,hn]
    norm_num
  push_cast at eq
  simpa only [h16,hn',zero_mul,add_zero] using eq

def Good (n c : ℕ) : Prop :=
  ∃ x y z w : ℕ, y ≤ z ∧ x^2+y^2+z^2+w^2 = n ∧
    ((c:ℤ)*(2*x+y-z)=0 ∨ ∃ j : ℕ, (c:ℤ)*(2*x+y-z)=8^j)

lemma forced {n c : ℕ} (hn : n%16=10) (hc : c=1 ∨ c=2 ∨ c=4) (h : Good n c) :
    Rep n (if c=1 then 1 else if c=2 then 4 else 2) := by
  obtain ⟨x,y,z,w,hy,he,hp⟩ := h
  let s := 2*(x:ℤ)+y-z
  have rep : Rep n s := ⟨x,y,z,w,hy,he,rfl⟩
  have h8 := strict hn rep
  have hs : (c:ℤ)*s=1 ∨ (c:ℤ)*s=8 := by
    change (c:ℤ)*s=0 ∨ ∃ j : ℕ, (c:ℤ)*s=8^j at hp
    rcases hp with hp|⟨_|_|j,hp⟩
    · rcases hc with rfl|rfl|rfl <;> norm_num at hp <;> omega
    · exact Or.inl hp
    · exact Or.inr hp
    · have h64 : (64:ℤ) ∣ c*s := ⟨8^j,by rw [hp];ring⟩
      rcases hc with rfl|rfl|rfl <;> norm_num at h64 <;> omega
  convert rep using 1
  rcases hc with rfl|rfl|rfl <;> norm_num at hs ⊢ <;> omega

def Coeff (c : ℕ) := c=1 ∨ c=2 ∨ c=4
def required (c : ℕ) : ℤ := if c=1 then 1 else if c=2 then 4 else 2

lemma good_of_rep {n c : ℕ} {s : ℤ} (h : Rep n s)
    (ht : c*s=0 ∨ ∃ j : ℕ, c*s=8^j) : Good n c := by
  obtain ⟨x,y,z,w,hy,he,rfl⟩ := h
  exact ⟨x,y,z,w,hy,he,ht⟩

lemma good_req {n c : ℕ} (hc : Coeff c) (h : Rep n (required c)) : Good n c := by
  apply good_of_rep h
  right
  rcases hc with rfl|rfl|rfl
  · exact ⟨0,by decide⟩
  · exact ⟨1,by decide⟩
  · exact ⟨1,by decide⟩

/-- On this progression our problem and the shifted ordered ternary problem
are equivalent, with exactly the prescribed shift. -/
theorem shifted_iff {n c : ℕ} (hn : n%16=10) (hc : Coeff c) :
    Good n c ↔ Cone n (required c) := by
  refine ⟨fun h => cone_of_rep (forced hn hc h),fun h => good_req hc (rep_of_cone ?_ h)⟩
  unfold required
  split_ifs <;> decide

def Ordered (n : ℕ) := ∃ u v w : ℕ, u ≤ v ∧ n=w^2+2*v^2+3*u^2

theorem zero_iff {n : ℕ} : Rep n 0 ↔ Ordered n := by
  constructor
  · rintro ⟨x,y,z,w,_,rfl,h⟩
    exact ⟨x,x+y,w,by omega,by rw [show z=2*x+y by omega];ring⟩
  · rintro ⟨u,v,w,hu,rfl⟩
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hu
    exact ⟨u,y,2*u+y,w,by omega,by ring,by omega⟩

def Special (n : ℕ) := n ∈ ({7,13,23,65,127,157,322,407} : Finset ℕ)

lemma sporadic {n c : ℕ} (hn : Special n) (hc : Coeff c) : Good n c := by
  simp only [Special,Finset.mem_insert,Finset.mem_singleton] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hc with rfl|rfl|rfl
  · exact ⟨1,1,2,1,by decide,by decide,Or.inr ⟨0,by decide⟩⟩
  · exact ⟨2,1,1,1,by decide,by decide,Or.inr ⟨1,by decide⟩⟩
  · exact ⟨1,1,1,2,by decide,by decide,Or.inr ⟨1,by decide⟩⟩
  · exact ⟨2,0,3,0,by decide,by decide,Or.inr ⟨0,by decide⟩⟩
  · exact ⟨2,0,0,3,by decide,by decide,Or.inr ⟨1,by decide⟩⟩
  · exact ⟨1,2,2,2,by decide,by decide,Or.inr ⟨1,by decide⟩⟩
  · exact ⟨1,2,3,3,by decide,by decide,Or.inr ⟨0,by decide⟩⟩
  · exact ⟨2,3,3,1,by decide,by decide,Or.inr ⟨1,by decide⟩⟩
  · exact ⟨1,3,3,2,by decide,by decide,Or.inr ⟨1,by decide⟩⟩
  · exact ⟨2,3,6,4,by decide,by decide,Or.inr ⟨0,by decide⟩⟩
  · exact ⟨3,2,4,6,by decide,by decide,Or.inr ⟨1,by decide⟩⟩
  · exact ⟨1,0,0,8,by decide,by decide,Or.inr ⟨1,by decide⟩⟩
  · exact ⟨1,1,2,11,by decide,by decide,Or.inr ⟨0,by decide⟩⟩
  · exact ⟨2,1,1,11,by decide,by decide,Or.inr ⟨1,by decide⟩⟩
  · exact ⟨2,5,7,7,by decide,by decide,Or.inr ⟨1,by decide⟩⟩
  · exact ⟨2,0,3,12,by decide,by decide,Or.inr ⟨0,by decide⟩⟩
  · exact ⟨2,4,4,11,by decide,by decide,Or.inr ⟨1,by decide⟩⟩
  · exact ⟨4,4,10,5,by decide,by decide,Or.inr ⟨1,by decide⟩⟩
  · exact ⟨1,10,11,10,by decide,by decide,Or.inr ⟨0,by decide⟩⟩
  · exact ⟨16,1,1,8,by decide,by decide,Or.inr ⟨2,by decide⟩⟩
  · exact ⟨1,4,4,17,by decide,by decide,Or.inr ⟨1,by decide⟩⟩
  · exact ⟨1,9,10,15,by decide,by decide,Or.inr ⟨0,by decide⟩⟩
  · exact ⟨3,5,7,18,by decide,by decide,Or.inr ⟨1,by decide⟩⟩
  · exact ⟨2,13,15,3,by decide,by decide,Or.inr ⟨1,by decide⟩⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a284343.R1.lean
/-- Doubling the witnesses multiplies their squared sum by four. The coefficient
cycles through 2, 4 and 1 when choosing the corresponding smaller case. -/
lemma scale_two (c c' : ℕ) (k : ℕ) (hcc : (2 : ℤ) * c = 8 ^ k * c')
    {n : ℕ}
    (h : ∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      ((c' : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, (c' : ℤ) * (2 * x + y - z) = 8 ^ j)) :
    ∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 4 * n ∧
      ((c : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, (c : ℤ) * (2 * x + y - z) = 8 ^ j) := by
  obtain ⟨x, y, z, w, hyz, hn, hlin⟩ := h
  refine ⟨2 * x, 2 * y, 2 * z, 2 * w, by omega, ?_, ?_⟩
  · rw [← hn]
    ring
  · have heq :
        (c : ℤ) * (2 * (↑(2 * x) : ℤ) + ↑(2 * y) - ↑(2 * z)) =
          8 ^ k * ((c' : ℤ) * (2 * x + y - z)) := by
      push_cast
      calc
        _ = ((2 : ℤ) * c) * (2 * x + y - z) := by ring
        _ = _ := by rw [hcc, mul_assoc]
    rw [heq]
    rcases hlin with hzero | ⟨j, hj⟩
    · exact Or.inl (by rw [hzero, mul_zero])
    · exact Or.inr ⟨k + j, by rw [hj, pow_add]⟩

def Base := ∀ n : ℕ, ¬4 ∣ n → ∀ c : ℕ, Coeff c → Good n c

theorem of_base (h : Base) : Target := by
  intro c hc n
  change Good n c
  induction n using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    by_cases h0 : n=0
    · exact good_of_rep (s:=0) ⟨0,0,0,0,by decide,by simp [h0],by decide⟩ (Or.inl (mul_zero _))
    by_cases hd : 4 ∣ n
    · obtain ⟨m,rfl⟩ := hd
      have hm : m < 4*m := by omega
      rcases hc with rfl|rfl|rfl
      · exact scale_two 1 2 0 (by decide) (ih m hm 2 (by decide))
      · exact scale_two 2 4 0 (by decide) (ih m hm 4 (by decide))
      · exact scale_two 4 1 1 (by decide) (ih m hm 1 (by decide))
    · exact h n hd c hc

theorem reduce
    (hz : ∀ n : ℕ, ¬4 ∣ n → n%16≠10 → ¬Special n → Ordered n)
    (hs : ∀ n : ℕ, n%16=10 → ∀ c : ℕ, Coeff c → Cone n (required c)) :
    Target := by
  apply of_base
  intro n hn c hc
  by_cases h : n%16=10
  · exact (shifted_iff h hc).mpr (hs n h c hc)
  by_cases h' : Special n
  · exact sporadic h' hc
  · exact good_of_rep (zero_iff.mpr (hz n hn h h')) (Or.inl (mul_zero _))

def Shift (t : ℤ) := t=1 ∨ t=2 ∨ t=4

def Pass (d s : ℤ) := 0 < d ∧ (d ≤ s ∨ d ≤ -s)

def Angle (a b e : ℤ) : Prop :=
  Pass (a+e) (a-b-e) ∨ Pass (a-e) (a-b+e) ∨
  Pass (b+e) (b-a-e) ∨ Pass (b-e) (b-a+e) ∨
  Pass (-a-b) (b-a+e) ∨ Pass (-a-b) (b-a-e)

lemma angle_of_cross {a b e : ℤ} (h : a<0 ∧ b>0 ∨ a>0 ∧ b<0)
    (ha : a%3≠0) (hb : b%3≠0) (he : e%3=0) : Angle a b e := by
  unfold Angle Pass
  omega

structure Frame (m t a b e : ℤ) : Prop where
  norm : a^2+b^2+e^2=m
  a3 : a%3=t%3
  b3 : b%3=t%3
  e3 : e%3=0

theorem cone_of_pass {n : ℕ} {t X Y Z : ℤ} (ht : Shift t)
    (hN : X^2+Y^2+Z^2=6*(n:ℤ)-t^2)
    (hyz : Y%2=Z%2) (hx : X%2=t%2)
    (hd : (Y-Z)%3=t%3) (hs : (X+Y+Z)%3=0)
    (hp : Pass (Y-Z) (X+Y+Z)) : Cone n t := by
  let A := (Y-Z)/2
  let B := (X+Y+Z)/3
  let W := (Y+Z-2*X)/6
  have ha : 2*A=Y-Z := by unfold A;omega
  have hb : 3*B=X+Y+Z := by unfold B;omega
  have hw : 6*W=Y+Z-2*X := by unfold W;omega
  have hl : t≤Y-Z := by
    unfold Pass at hp
    rcases ht with rfl|rfl|rfl <;> omega
  have hab : |B|=B ∨ |B|= -B := abs_choice B
  have hpos := abs_nonneg B
  refine ⟨A,|B|,W,?_,by omega,by omega,by omega,?_⟩
  · rw [sq_abs, ← hN]
    have hX : X=B-2*W := by omega
    have hY : Y=A+B+W := by omega
    have hZ : Z= -A+B+W := by omega
    rw [hX,hY,hZ]
    ring
  · unfold Pass at hp
    rcases ht with rfl|rfl|rfl <;> omega

lemma sq_four (a : ℤ) : a^2%4=a%2 := by
  have eq : a^2%4=(a%4)^2%4 := by rw [sq,sq,Int.mul_emod]
  rw [eq,show a%2=a%4%2 by omega]
  have m := Int.emod_nonneg a (show (4:ℤ)≠0 by decide)
  have k := Int.emod_lt_of_pos a (show (0:ℤ)<4 by decide)
  interval_cases a%4 <;> decide

lemma sq_three (a : ℤ) : a%3=0 ∧ a^2%3=0 ∨ a%3≠0 ∧ a^2%3=1 := by
  rw [sq,Int.mul_emod a a 3]
  have m := Int.emod_nonneg a (show (3:ℤ)≠0 by decide)
  have k := Int.emod_lt_of_pos a (show (0:ℤ)<3 by decide)
  interval_cases a%3 <;> decide

theorem cone_of_angle {n : ℕ} {t a b e : ℤ} (hn : n%2=0) (ht : Shift t)
    (h : Frame (6*(n:ℤ)-t^2) t a b e)
    (good : Angle a b e) : Cone n t := by
  obtain ⟨he,ha,hb,hc⟩ := h
  have par : a%2=t%2 ∧ b%2=t%2 ∧ e%2=t%2 := by
    clear ha hb hc ht good
    have p := sq_four a
    have q := sq_four b
    have r := sq_four e
    have s := sq_four t
    have res : a%2+b%2+e%2+t%2=0 ∨ a%2+b%2+e%2+t%2=4 := by omega
    omega
  rcases good with h|h|h|h|h|h
  · apply cone_of_pass (X:= -b) (Y:=a) (Z:= -e) ht (by linarith only [he])
      (by omega) (by omega) (by omega) (by omega)
    rwa [show a - -e=a+e by ring,show -b+a+ -e=a-b-e by ring]
  · apply cone_of_pass (X:= -b) (Y:=a) (Z:=e) ht (by linarith only [he])
      (by omega) (by omega) (by omega) (by omega)
    rwa [show -b+a+e=a-b+e by ring]
  · apply cone_of_pass (X:= -a) (Y:=b) (Z:= -e) ht (by linarith only [he])
      (by omega) (by omega) (by omega) (by omega)
    rwa [show b - -e=b+e by ring,show -a+b+ -e=b-a-e by ring]
  · apply cone_of_pass (X:= -a) (Y:=b) (Z:=e) ht (by linarith only [he])
      (by omega) (by omega) (by omega) (by omega)
    rwa [show -a+b+e=b-a+e by ring]
  · apply cone_of_pass (X:= e) (Y:= -a) (Z:=b) ht (by linarith only [he])
      (by omega) (by omega) (by omega) (by omega)
    rwa [show e+ -a+b=b-a+e by ring]
  · apply cone_of_pass (X:= -e) (Y:= -a) (Z:=b) ht (by linarith only [he])
      (by omega) (by omega) (by omega) (by omega)
    rwa [show -e+ -a+b=b-a-e by ring]

def Outside (a b e : ℤ) : Prop :=
  (0<a ∧ 0<b ∧
    ((a<e ∧ b<e) ∨ (a< -e ∧ b< -e) ∨
      (2*e<a ∧ 2*e<b ∧ -2*e<a ∧ -2*e<b ∧ a<2*b ∧ b<2*a))) ∨
  (a<0 ∧ b<0 ∧ e< -2*a ∧ e< -2*b ∧ 2*a<e ∧ 2*b<e ∧
    (e< -a ∨ e< -b) ∧ (a<e ∨ b<e))

lemma outside_of_fail {m t a b e : ℤ} (ht : t%3≠0)
    (f : Frame m t a b e) (h : ¬Angle a b e) : Outside a b e := by
  obtain ⟨_,ha,hb,he⟩ := f
  have hx : a>0 ∧ b>0 ∨ a<0 ∧ b<0 := by
    by_contra nh
    exact h (angle_of_cross (by omega) (by omega) (by omega) he)
  unfold Outside
  unfold Angle Pass at h
  rcases hx with h1|h1
  · left; omega
  · right; omega

lemma out_symm {a b e : ℤ} (h : Outside a b e) : Outside b a e := by
  unfold Outside at *
  omega

lemma out_neg {a b e : ℤ} (h : Outside a b e) : Outside a b (-e) := by
  unfold Outside at *
  omega

lemma out_scale {a b e : ℤ} (h : Outside a b e) : Outside (5*a) (5*b) (5*e) := by
  unfold Outside at *
  omega

lemma out_opp {a b e : ℤ} (h : Outside a b e)
    (h1 : Outside (5*a) (-4*b+3*e) (3*b+4*e)) :
    b > 0 ∧ a > 0 ∧ e>a ∧ 3*e>4*b := by
  unfold Outside at *
  omega

lemma out_excl {a b e : ℤ} (h : Outside a b e)
    (h1 : Outside (5*a) (-4*b+3*e) (3*b+4*e))
    (h3 : Outside (3*a-4*b) (-4*a-3*b) (5*e) ∨
          Outside (3*b-4*a) (-4*b-3*a) (5*e)) : False := by
  obtain ⟨u,v,w,x⟩ := out_opp h h1
  unfold Outside at h3
  omega

variable {m t a b e : ℤ}

lemma Frame.symm (h : Frame m t a b e) : Frame m t b a e :=
  ⟨by rw [add_comm (b^2)];exact h.norm,h.b3,h.a3,h.e3⟩

lemma Frame.neg (h : Frame m t a b e) : Frame m t a b (-e) :=
  ⟨by rw [neg_sq];exact h.norm,h.a3,h.b3,by have := h.e3;omega⟩

lemma Frame.flip (h : Frame m t a b e) (r : 5 ∣ e-3*b) :
    ∃ y z, Frame m t a y z ∧ 5*y= -4*b+3*e ∧ 5*z=3*b+4*e := by
  obtain ⟨u,hu⟩ := r
  obtain ⟨hn,ha,hb,he⟩ := h
  have hh : e=3*b+5*u := by omega
  refine ⟨b+3*u,e-u,⟨?_,ha,by omega,?_⟩,by omega,by omega⟩
  · rw [← hn,hh]
    ring
  · omega

lemma Frame.turn (h : Frame m t a b e) (r : 5 ∣ b-2*a) :
    ∃ x y, Frame m t x y e ∧ 5*x=3*a-4*b ∧ 5*y= -4*a-3*b := by
  obtain ⟨u,hu⟩ := r
  obtain ⟨hn,ha,hb,he⟩ := h
  have hh : b=2*a+5*u := by omega
  refine ⟨-a-4*u,-2*a-3*u,⟨?_,?_,?_,he⟩,by omega,by omega⟩
  · rw [← hn,hh]
    ring
  · omega
  · omega

def Blocked (m t : ℤ) := ∀ a b e, Frame m t a b e → Outside a b e

lemma Blocked.fl (no : Blocked m t) (f : Frame m t a b e) (r : 5 ∣ e-3*b) :
    Outside (5*a) (-4*b+3*e) (3*b+4*e) := by
  obtain ⟨y,z,g,h,k⟩ := f.flip r
  rw [← h,← k]
  exact out_scale (no _ _ _ g)

lemma Blocked.tr (no : Blocked m t) (f : Frame m t a b e) (r : 5 ∣ b-2*a) :
    Outside (3*a-4*b) (-4*a-3*b) (5*e) := by
  obtain ⟨x,y,g,h,k⟩ := f.turn r
  rw [← h,← k]
  exact out_scale (no _ _ _ g)

lemma adjust {x : ℤ} (ht : t%3 ≠ 0) (hx : x%3 ≠ 0) :
    ∃ u : ℤ, u%3=t%3 ∧ (u=x ∨ u= -x) := by
  by_cases h : x%3=t%3
  · exact ⟨x,h,Or.inl rfl⟩
  · exact ⟨-x,by omega,Or.inr rfl⟩

lemma orient {x y z : ℤ} (hm : m%3=2) (ht : t%3≠0)
    (hn : x^2+y^2+z^2=m) :
    ∃ u v w, Frame m t u v w ∧ ∀ d : ℤ, d ∣ u → d ∣ v → d ∣ w → d ∣ x := by
  have aux (i j k : ℤ) (hi : i%3≠0) (hj : j%3≠0) (hk : k%3=0)
      (he : i^2+j^2+k^2=m) (hx : x=i ∨ x=j ∨ x=k) :
      ∃ u v w, Frame m t u v w ∧ ∀ d : ℤ, d ∣ u → d ∣ v → d ∣ w → d ∣ x := by
    obtain ⟨u,p,h⟩ := adjust ht hi
    obtain ⟨v,q,g⟩ := adjust ht hj
    refine ⟨u,v,k,⟨?_,p,q,hk⟩,?_⟩
    · rcases h with rfl|rfl <;> rcases g with rfl|rfl <;> simpa only [neg_sq] using he
    · intro d hu hv hw
      have di : d ∣ i := by rcases h with rfl|rfl <;> simpa using hu
      have dj : d ∣ j := by rcases g with rfl|rfl <;> simpa using hv
      rcases hx with h|h|h <;> rw [h] <;> assumption
  have h : (x%3≠0 ∧ y%3≠0 ∧ z%3=0) ∨
      (y%3≠0 ∧ z%3≠0 ∧ x%3=0) ∨ (z%3≠0 ∧ x%3≠0 ∧ y%3=0) := by
    have := sq_three x
    have := sq_three y
    have := sq_three z
    omega
  rcases h with ⟨u,v,w⟩|⟨u,v,w⟩|⟨u,v,w⟩
  · exact aux x y z u v w hn (.inl rfl)
  · exact aux y z x u v w (by linarith only [hn]) (.inr (.inr rfl))
  · exact aux z x y u v w (by linarith only [hn]) (.inr (.inl rfl))

namespace Eleven

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/292104
-- Adapted the odd prime diagonal lemma from the proof of A282091.
theorem iPrime {p : ℕ} (hp : p.Prime) : Prime (p:ℤ) :=
  Int.prime_iff_natAbs_prime.mpr (by simpa using hp)

def diag (a b c d : ℤ) := a^2+b^2-c^2-d^2
theorem qpick {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) :
    ∃ a b c d : ℤ, a^2+b^2+c^2+d^2 = p ∧ ¬ (p:ℤ) ∣ diag a b c d := by
  obtain ⟨a,b,c,d,h1⟩ := Nat.sum_four_squares p
  have h0 : ∃ a b c d : ℤ, a^2+b^2+c^2+d^2 = p :=
    ⟨a,b,c,d,by exact_mod_cast h1⟩
  obtain ⟨w,x,y,z,h⟩ := h0
  by_contra! he
  have hi : (p:ℤ) ∣ w^2+x^2+y^2+z^2 := by rw [h]
  have e1 := he w x y z h
  have e2 := he w y x z (by linarith only [h])
  have e3 := he w z x y (by linarith only [h])
  unfold diag at e1 e2 e3
  have n2 : ¬ (p:ℤ) ∣ 2 := by
    intro e
    have ep : p ∣ 2 := by exact_mod_cast e
    have := Nat.le_of_dvd (by decide : 0 < 2) ep
    have := hp.two_le
    omega
  have div (r : ℤ) (hr : (p:ℤ) ∣ 2*(2*r^2)) : (p:ℤ)^2 ∣ r^2 := by
    have e := ((iPrime hp).dvd_or_dvd hr).resolve_left n2
    exact pow_dvd_pow_of_dvd ((iPrime hp).dvd_of_dvd_pow (((iPrime hp).dvd_or_dvd e).resolve_left n2)) 2
  have hw : (p:ℤ)^2 ∣ w^2 := by
    apply div
    rw [show 2*(2*w^2) = (w^2+x^2+y^2+z^2)+(w^2+x^2-y^2-z^2)+(w^2+y^2-x^2-z^2)+(w^2+z^2-x^2-y^2) by ring]
    exact dvd_add (dvd_add (dvd_add hi e1) e2) e3
  have hx : (p:ℤ)^2 ∣ x^2 := by
    apply div
    rw [show 2*(2*x^2) = (w^2+x^2+y^2+z^2)+(w^2+x^2-y^2-z^2)-(w^2+y^2-x^2-z^2)-(w^2+z^2-x^2-y^2) by ring]
    exact dvd_sub (dvd_sub (dvd_add hi e1) e2) e3
  have hy : (p:ℤ)^2 ∣ y^2 := by
    apply div
    rw [show 2*(2*y^2) = (w^2+x^2+y^2+z^2)-(w^2+x^2-y^2-z^2)+(w^2+y^2-x^2-z^2)-(w^2+z^2-x^2-y^2) by ring]
    exact dvd_sub (dvd_add (dvd_sub hi e1) e2) e3
  have hz : (p:ℤ)^2 ∣ z^2 := by
    apply div
    rw [show 2*(2*z^2) = (w^2+x^2+y^2+z^2)-(w^2+x^2-y^2-z^2)-(w^2+y^2-x^2-z^2)+(w^2+z^2-x^2-y^2) by ring]
    exact dvd_add (dvd_sub (dvd_sub hi e1) e2) e3
  have e := dvd_add (dvd_add (dvd_add hw hx) hy) hz
  rw [h] at e
  have ep : p^2 ∣ p := by exact_mod_cast e
  have := Nat.le_of_dvd hp.pos ep
  nlinarith [hp.two_le]


-- Apply the conjugation matrix to two sign choices of (1,1,3).
lemma alternate {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) :
    ∃ x y z : ℤ, x^2+y^2+z^2=11*(p:ℤ)^2 ∧ ¬ (p:ℤ) ∣ x := by
  obtain ⟨a,b,c,d,eq,nd⟩ := qpick hp ho
  let X (s : ℤ) := diag a b c d*s + 2*(b*c-a*d) + 6*(b*d+a*c)
  let Y (s : ℤ) := 2*(b*c+a*d)*s + diag a c b d + 6*(c*d-a*b)
  let Z (s : ℤ) := 2*(b*d-a*c)*s + 2*(c*d+a*b) + 3*diag a d b c
  have hh (s : ℤ) : X s ^ 2 + Y s ^ 2 + Z s ^ 2 = (s^2+10)*(p:ℤ)^2 := by
    rw [← eq]
    simp only [X,Y,Z,diag]; ring
  by_contra! no
  have h1 := no (X 1) (Y 1) (Z 1) (by rw [hh]; norm_num)
  have h2 := no (X (-1)) (Y (-1)) (Z (-1)) (by rw [hh]; norm_num)
  have hd : (p:ℤ) ∣ 2*diag a b c d := by
    rw [show 2*diag a b c d=X 1-X (-1) by unfold X; ring]
    exact dvd_sub h1 h2
  have e := ((iPrime hp).dvd_or_dvd hd).resolve_right nd
  have le := Nat.le_of_dvd (by decide : 0<2) (show p ∣ 2 by exact_mod_cast e)
  have := hp.two_le
  omega
end Eleven

def SplitFive (m : ℤ) := (m:ZMod 5)=1 ∨ (m:ZMod 5)= -1

def Side (a b e : ℤ) := 5 ∣ e-3*a ∨ 5 ∣ e-3*b
def PairTurn (a b : ℤ) := 5 ∣ b-2*a ∨ 5 ∣ a-2*b


lemma Frame.walk (ht : t%3≠0) (f : Frame m t a b e) :
    ∃ s : ℤ, 3*s=2*(a-b+e) ∧
      (Frame m t (a-s) (b+s) (s-e) ∨
       Frame m t (e-s) (s-a) (b+s) ∨
       Frame m t (-b-s) (s-e) (s-a)) := by
  obtain ⟨h,ha,hb,he⟩ := f
  let s := 2*((a-b+e)/3)
  have hs : 3*s=2*(a-b+e) := by unfold s;omega
  have n : (a-s)^2+(b+s)^2+(s-e)^2=m := by
    linear_combination h+s*hs
  have q : s%3=0 ∨ s%3=(-b)%3 ∨ s%3=a%3 := by
    have : t%3=1 ∨ t%3=2 := by omega
    omega
  refine ⟨s,hs,?_⟩
  rcases q with q|q|q
  · exact .inl ⟨n,by omega,by omega,by omega⟩
  · exact .inr (.inl ⟨by linarith only [n],by omega,by omega,by omega⟩)
  · exact .inr (.inr ⟨by linarith only [n],by omega,by omega,by omega⟩)

lemma Blocked.plus (no : Blocked m t) (f : Frame m t a b e) (r : 5 ∣ e-3*b) :
    b>0 ∧ a>0 ∧ e>a ∧ 3*e>4*b :=
  out_opp (no _ _ _ f) (no.fl f r)

set_option maxHeartbeats 1500000 in
lemma Blocked.notTurn (ht : t%3≠0) (no : Blocked m t) (f : Frame m t a b e)
    (h : 5 ∣ e) (r : 5 ∣ b-2*a) : False := by
  have p := no _ _ _ f
  have q := no.tr f r
  obtain ⟨s,hs,H|H|H⟩ := f.walk ht
  · have k := no.plus H.neg (by omega)
    unfold Outside at p q
    omega
  · have k := no.plus H.symm.neg (by omega)
    unfold Outside at p q
    omega
  · have u := no _ _ _ H
    have v := no.tr H.symm (by omega)
    unfold Outside at p q u v
    omega

structure Rigid (m t : ℤ) : Prop where
  nonzero : t%3≠0
  plus : ∀ {a b e}, Frame m t a b e → 5 ∣ e-3*b →
    0<a ∧ 0<b ∧ b<e ∧ ¬PairTurn a b
  notTurn : t%3≠0 → ∀ {a b e}, Frame m t a b e → 5 ∣ e → 5 ∣ b-2*a → False

lemma Rigid.side (no : Rigid m t) (f : Frame m t a b e) (hs : Side a b e) :
    0<e ∧ ¬PairTurn a b := by
  rcases hs with h|h
  · obtain ⟨_,u,v,w⟩ := no.plus f.symm h
    exact ⟨by omega,fun s => w (Or.symm s)⟩
  · obtain ⟨_,u,v,w⟩ := no.plus f h
    exact ⟨by omega,w⟩

lemma Blocked.side (no : Blocked m t) (f : Frame m t a b e) (hs : Side a b e) :
    0<e ∧ ¬PairTurn a b := by
  have aux {a b : ℤ} (h : Frame m t a b e) (r : 5 ∣ e-3*b) : 0<e ∧ ¬PairTurn a b := by
    have g := no.fl h r
    have o := no _ _ _ h
    refine ⟨by have := out_opp o g;omega,?_⟩
    rintro (u|u)
    · exact out_excl o g (.inl (no.tr h u))
    · exact out_excl o g (.inr (no.tr h.symm u))
  rcases hs with h|h
  · have H := aux f.symm h
    exact ⟨H.1,fun u => H.2 (Or.symm u)⟩
  · exact aux f h



lemma Blocked.rigid (no : Blocked m t) (ht : t%3≠0) : Rigid m t where
  nonzero := ht
  notTurn := fun h _ _ _ f => no.notTurn h f
  plus := by
    intro a b e f r
    obtain ⟨u,v,_,w⟩ := no.plus f r
    exact ⟨v,u,by omega,(no.side f (.inr r)).2⟩

lemma mod5_cases (sp : SplitFive m) (f : Frame m t a b e) :
    (5 ∣ a ∧ 5 ∣ b) ∨
    (5 ∣ a-b ∧ (5 ∣ e-3*a ∨ 5 ∣ -e-3*a)) ∨
    (Side a b e ∧ Side a b (-e)) ∨
    ((Side a b e ∨ Side a b (-e)) ∧ PairTurn a b) := by
  have table : ∀ x y z : ZMod 5,
      x^2+y^2+z^2=1 ∨ x^2+y^2+z^2= -1 →
      (x=0 ∧ y=0) ∨ (x=y ∧ (z=3*x ∨ -z=3*x)) ∨
      ((z=3*x ∨ z=3*y) ∧ (-z=3*x ∨ -z=3*y)) ∨
      (((z=3*x ∨ z=3*y) ∨ (-z=3*x ∨ -z=3*y)) ∧ (y=2*x ∨ x=2*y)) := by
    decide +kernel
  have h := table a b e (by unfold SplitFive at sp;rw [← f.norm] at sp;push_cast at sp;exact sp)
  have dvd5 (x : ℤ) : 5 ∣ x ↔ (x:ZMod 5)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd x 5).symm
  simp only [Side,PairTurn,dvd5,Int.cast_sub,
    Int.cast_neg,Int.cast_mul,Int.cast_ofNat,sub_eq_zero]
  exact h

lemma Rigid.both (no : Rigid m t) (sp : SplitFive m) (f : Frame m t a b e) :
    (5 ∣ a ∧ 5 ∣ b) ∨
    (5 ∣ a-b ∧ (5 ∣ e-3*a ∨ 5 ∣ -e-3*a)) := by
  rcases mod5_cases sp f with h|h|⟨p,q⟩|⟨p|p,q⟩
  · exact .inl h
  · exact .inr h
  · have := (no.side f p).1
    have := (no.side f.neg q).1
    omega
  · exact False.elim ((no.side f p).2 q)
  · exact False.elim ((no.side f.neg p).2 q)


theorem Rigid.deep (no : Rigid m t) (sp : SplitFive m) (k : ℕ) :
    ∀ {x y z}, Frame m t x y z → (5:ℤ)^k ∣ x-y := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro x y z f
    have lift {u v w} (g : Frame m t u v w) : (5:ℤ)^(k+1) ∣ 5*(u-v) := by
      rw [pow_succ']
      exact mul_dvd_mul_left _ (ih g)
    have turn {u v w} (g : Frame m t u v w) (p : 5 ∣ u) (q : 5 ∣ v) :
        (5:ℤ)^(k+1) ∣ 7*u-v := by
      obtain ⟨r,s,g',hr,hs⟩ := g.turn (by omega)
      rw [show 7*u-v=5*(r-s) by omega]
      exact lift g'
    have both {w : ℤ} (g : Frame m t x y w) (p : 5 ∣ x-y) (q : 5 ∣ w-3*x) :
        (5:ℤ)^(k+1) ∣ x-y := by
      obtain ⟨r,s,g',hr,_⟩ := g.flip (by omega)
      obtain ⟨u,v,g'',hu,_⟩ := g.symm.flip q
      have hd := dvd_sub (lift g') (lift g'')
      rwa [show 5*(x-r)-5*(y-u)=x-y by omega] at hd
    rcases no.both sp f with ⟨p,q⟩|⟨p,q|q⟩
    · have h := dvd_sub (turn f p q) (turn f.symm q p)
      have r := dvd_sub (dvd_mul_of_dvd_right h 2) (dvd_mul_of_dvd_right (lift f) 3)
      rwa [show 2*(7*x-y-(7*y-x))-3*(5*(x-y))=x-y by ring] at r
    · exact both f p q
    · exact both f.neg p q

lemma Rigid.eq (no : Rigid m t) (sp : SplitFive m) (f : Frame m t a b e) : a=b := by
  by_contra ne
  have hd := no.deep sp (a-b).natAbs f
  have he := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr ne)) (Int.natAbs_dvd_natAbs.mpr hd)
  rw [Int.natAbs_pow] at he
  exact (Nat.not_le_of_gt (lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_left (by decide : 2 ≤ (5:ℤ).natAbs) (a-b).natAbs))) he

lemma Rigid.axis (no : Rigid m t) (sp : SplitFive m) (f : Frame m t a b e) :
    a=b ∧ (e=3*a ∨ e= -3*a) ∧ 0<a ∧ m=11*a^2 := by
  have h := no.eq sp f
  subst b
  have diag {z} (g : Frame m t a a z) (p : 5 ∣ z-3*a) : z=3*a ∧ 0<a := by
    obtain ⟨x,y,hx,q,_⟩ := g.flip p
    have := no.eq sp hx
    have := (no.side g (Or.inl p)).1
    omega
  rcases no.both sp f with ⟨p,_⟩|⟨_,p|p⟩
  · obtain ⟨x,y,hx,q,r⟩ := f.turn (by omega)
    have := no.eq sp hx
    have h0 := no.nonzero
    have h1 := f.a3
    omega
  · obtain ⟨r,v⟩ := diag f p
    exact ⟨rfl,Or.inl r,v,by rw [← f.norm,r];ring⟩
  · obtain ⟨r,v⟩ := diag f.neg p
    have u : e= -3*a := by omega
    exact ⟨rfl,Or.inr u,v,by rw [← f.norm,u];ring⟩

lemma Rigid.noOdd (no : Rigid m t) (sp : SplitFive m) (hm : m%3=2)
    (ht : t%3≠0) (f : Frame m t a b e) {p : ℕ}
    (hp : p.Prime) (ho : p≠2) (hd : (p:ℤ) ∣ a) : False := by
  obtain ⟨_,_,ha,hma⟩ := no.axis sp f
  obtain ⟨r,hr⟩ := hd
  have h0 : r≠0 := by intro h; rw [h,mul_zero] at hr;omega
  obtain ⟨x,y,z,hn,hx⟩ := Eleven.alternate hp ho
  have hEq : (x*r)^2+(y*r)^2+(z*r)^2=m := by
    rw [hma,hr]
    linear_combination r^2*hn
  obtain ⟨u,v,w,g,hg⟩ := orient hm ht hEq
  obtain ⟨huv,hw,hu,hmu⟩ := no.axis sp g
  have h : a=u := by
    have eq : a^2=u^2 := by linarith only [hma,hmu]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e|e <;> omega
  have hu' : a ∣ u := h ▸ dvd_refl _
  have hv' : a ∣ v := huv ▸ hu'
  have hw' : a ∣ w := by
    rcases hw with h|h <;> rw [h] <;> exact dvd_mul_of_dvd_right hu' _
  obtain ⟨j,hj⟩ := hg a hu' hv' hw'
  apply hx
  refine ⟨j,mul_right_cancel₀ h0 ?_⟩
  rw [hj,hr]
  ring

lemma Rigid.small (no : Rigid m t) (sp : SplitFive m) (hm : m%3=2)
    (ht : t%3≠0) (f : Frame m t a b e) (hn : ¬16 ∣ m) : a=1 ∨ a=2 := by
  obtain ⟨_,_,ha,hma⟩ := no.axis sp f
  have not4 : ¬4 ∣ a := by
    rintro ⟨r,h⟩
    exact hn ⟨11*r^2,by rw [hma,h];ring⟩
  by_contra h
  have oddFactor (d : ℕ) (hd : (d:ℤ) ∣ a) (ho : ¬2 ∣ d) (h1 : d≠1) : False := by
    obtain ⟨p,hp,hdp⟩ := Nat.exists_prime_and_dvd h1
    exact no.noOdd sp hm ht f hp (by rintro rfl;exact ho hdp)
      (dvd_trans (by exact_mod_cast hdp) hd)
  by_cases even : 2 ∣ a
  · exact oddFactor (a.toNat/2) ⟨2,by omega⟩ (by omega) (by omega)
  · exact oddFactor a.toNat ⟨1,by omega⟩ (by omega) (by omega)

def Three := ∀ n : ℕ, (∀ i j : ℕ, n ≠ 4 ^ i * (8 * j + 7)) →
  (∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n)

lemma existence (three : Three) {n : ℕ} (hn : n%16=10) (ht : Shift t) :
    ∃ a b e, Frame (6*(n:ℤ)-t^2) t a b e := by
  let m := 6*(n:ℤ)-t^2
  have h0 : 0 ≤ m := by unfold m;rcases ht with rfl|rfl|rfl <;> norm_num <;> omega
  have hm : m%3=2 := by unfold m;rcases ht with rfl|rfl|rfl <;> norm_num <;> omega
  have h3 : t%3≠0 := by rcases ht with rfl|rfl|rfl <;> decide
  have ex : ∀ i j : ℕ, m.toNat ≠ 4^i*(8*j+7) := by
    rintro (_|_|i) j he
    · rw [pow_zero,one_mul] at he
      unfold m at he
      rcases ht with rfl|rfl|rfl <;> norm_num at he <;> omega
    · rw [pow_one] at he
      unfold m at he
      rcases ht with rfl|rfl|rfl <;> norm_num at he <;> omega
    · have h16 : 16 ∣ m.toNat := ⟨4^i*(8*j+7),by rw [he,pow_add];ring⟩
      unfold m at h16
      rcases ht with rfl|rfl|rfl <;> norm_num at h16 <;> omega
  obtain ⟨x,y,z,h⟩ := three _ ex
  have hz : (x:ℤ)^2+y^2+z^2=m := by
    conv_rhs => rw [← Int.toNat_of_nonneg h0]
    exact_mod_cast h
  obtain ⟨a,b,e,f,_⟩ := orient hm h3 hz
  exact ⟨a,b,e,f⟩

theorem shifted_five (three : Three) {n : ℕ} (hn : n%16=10) (ht : Shift t)
    (sp : SplitFive (6*(n:ℤ)-t^2)) : Cone n t := by
  have h3 : t%3≠0 := by rcases ht with rfl|rfl|rfl <;> decide
  obtain ⟨a,b,e,f⟩ := existence three hn ht
  by_contra h
  have no : Blocked (6*(n:ℤ)-t^2) t := fun _ _ _ g =>
    outside_of_fail h3 g (fun hx => h (cone_of_angle (by omega) ht g hx))
  have hm : (6*(n:ℤ)-t^2)%3=2 := by rcases ht with rfl|rfl|rfl <;> norm_num <;> omega
  have h16 : ¬16 ∣ 6*(n:ℤ)-t^2 := by rcases ht with rfl|rfl|rfl <;> norm_num <;> omega
  have sm := (no.rigid h3).small sp hm h3 f h16
  have he := ((no.rigid h3).axis sp f).2.2.2
  have ha := f.a3
  rcases ht with rfl|rfl|rfl <;> rcases sm with rfl|rfl <;> norm_num at he ha <;> omega

lemma Rigid.ramRec (no : Rigid m t) (ht : t%3≠0) (f : Frame m t a b e)
    (h : 5 ∣ a) (r : 5 ∣ e-3*b) :
    ∃ x y z u v w, Frame m t x y z ∧ 5 ∣ x ∧ 5 ∣ z-3*y ∧
      Frame m t u v w ∧ 5 ∣ u ∧ 5 ∣ w-3*v ∧
      3*((x-y)+(u-v)) = -5*(a-b) := by
  have hp := no.plus f r
  obtain ⟨s,hs,H|H|H⟩ := f.walk ht
  · exact (no.notTurn ht H (by omega) (by omega)).elim
  · obtain ⟨l,hl,G|G|G⟩ := f.neg.walk ht
    · have := no.plus G.symm.neg (by omega)
      omega
    · exact (no.notTurn ht G.symm (by omega) (by omega)).elim
    · exact ⟨_,_,_,_,_,_,H,by omega,by omega,G.neg,by omega,by omega,by omega⟩
  · have := no.plus H.symm (by omega)
    omega

theorem Rigid.ramDeep (no : Rigid m t) (ht : t%3≠0) (k : ℕ) :
    ∀ {a b e}, Frame m t a b e → 5 ∣ a → 5 ∣ e-3*b → (3:ℤ)^k ∣ a-b := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro a b e f h r
    obtain ⟨x,y,z,u,v,w,g,hx,hz,p,hu,hw,he⟩ := no.ramRec ht f h r
    have q := mul_dvd_mul_left (3:ℤ) (dvd_add (ih g hx hz) (ih p hu hw))
    have i := mul_dvd_mul_left (3:ℤ) (ih f h r)
    rw [he] at q
    rw [pow_succ']
    have j := dvd_add q (dvd_mul_of_dvd_right i 2)
    rwa [show -5*(a-b)+2*(3*(a-b))=a-b by ring] at j

lemma Rigid.noRam (no : Rigid m t) (ht : t%3≠0) (f : Frame m t a b e)
    (h : 5 ∣ a) (r : 5 ∣ e-3*b) : False := by
  have ne : a≠b := by
    rintro rfl
    exact no.notTurn ht f (by omega) (by omega)
  have hd := no.ramDeep ht (a-b).natAbs f h r
  have he := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr ne)) (Int.natAbs_dvd_natAbs.mpr hd)
  rw [Int.natAbs_pow] at he
  exact (Nat.not_le_of_gt (lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_left (by decide : 2 ≤ (3:ℤ).natAbs) (a-b).natAbs))) he

lemma Rigid.coprime (no : Rigid m t) (ht : t%3≠0) (f : Frame m t a b e) :
    (m:ZMod 5)≠0 := by
  intro hm
  have table : ∀ x y z : ZMod 5, x^2+y^2+z^2=0 →
      (x=0 ∧ (z=3*y ∨ -z=3*y)) ∨ (y=0 ∧ (z=3*x ∨ -z=3*x)) ∨
      (z=0 ∧ (y=2*x ∨ x=2*y)) := by decide +kernel
  have hm' : (5 ∣ a ∧ (5 ∣ e-3*b ∨ 5 ∣ -e-3*b)) ∨ (5 ∣ b ∧ (5 ∣ e-3*a ∨ 5 ∣ -e-3*a)) ∨
      (5 ∣ e ∧ (5 ∣ b-2*a ∨ 5 ∣ a-2*b)) := by
    have dvd5 (x : ℤ) : 5 ∣ x ↔ (x:ZMod 5)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd x 5).symm
    simp only [dvd5,Int.cast_sub,Int.cast_neg,Int.cast_mul,Int.cast_ofNat,sub_eq_zero]
    exact table a b e (by rw [← f.norm] at hm;push_cast at hm;exact hm)
  rcases hm' with ⟨p,q|q⟩|⟨p,q|q⟩|⟨p,q|q⟩
  · exact no.noRam ht f p q
  · exact no.noRam ht f.neg p q
  · exact no.noRam ht f.symm p q
  · exact no.noRam ht f.symm.neg p q
  · exact no.notTurn ht f p q
  · exact no.notTurn ht f.symm p q

theorem shifted_ram (three : Three) {n : ℕ} (hn : n%16=10) (ht : Shift t)
    (sp : ((6*(n:ℤ)-t^2:ℤ):ZMod 5)=0) : Cone n t := by
  have h3 : t%3≠0 := by rcases ht with rfl|rfl|rfl <;> decide
  obtain ⟨a,b,e,f⟩ := existence three hn ht
  by_contra h
  have no : Blocked (6*(n:ℤ)-t^2) t := fun _ _ _ g =>
    outside_of_fail h3 g (fun hx => h (cone_of_angle (by omega) ht g hx))
  exact (no.rigid h3).coprime h3 f sp

lemma evenPair {n x y z : ℕ} (h : x^2+y^2+z^2=2*n) :
    ∃ i j k : ℕ, i^2+j^2+k^2=2*n ∧ i%2=0 ∧ j%2=k%2 := by
  have sq2 (x : ℕ) : x^2%2=x%2 := by
    rw [Nat.pow_mod]
    rcases Nat.mod_two_eq_zero_or_one x with p|p <;> rw [p]
  have hx := sq2 x
  have hy := sq2 y
  have hz := sq2 z
  by_cases xx : x%2=0
  · exact ⟨x,y,z,h,xx,by omega⟩
  by_cases yy : y%2=0
  · exact ⟨y,x,z,by omega,yy,by omega⟩
  exact ⟨z,x,y,by omega,by omega,by omega⟩

theorem ordered_three (three : Three) {n : ℕ} (hn : ¬4 ∣ n) (h10 : n%16≠10)
    (h3 : 3 ∣ n) : Ordered n := by
  obtain ⟨m,rfl⟩ := h3
  have ex : ∀ i j : ℕ, 2*m ≠ 4^i*(8*j+7) := by
    rintro (_|_|i) j he
    · rw [pow_zero,one_mul] at he
      omega
    · rw [pow_one] at he
      omega
    · have : 16 ∣ 2*m := ⟨4^i*(8*j+7),by rw [he,pow_add];ring⟩
      omega
  obtain ⟨x,y,z,h⟩ := three _ ex
  obtain ⟨i,j,k,eq,hi,hjk⟩ := evenPair h
  have f (p q : ℕ) (hp : p≤q) (he : p%2=q%2) (h : i^2+p^2+q^2=2*m) : Ordered (3*m) := by
    apply zero_iff.mp
    apply rep_of_cone (by decide)
    let u := ((q:ℤ)-p)/2
    let w := ((p:ℤ)+q-2*i)/2
    have hu : 2*u=(q:ℤ)-p := by unfold u;omega
    have hw : 2*w=(p:ℤ)+q-2*i := by unfold w;omega
    refine ⟨3*u,(i:ℤ)+p+q,w,?_,by omega,by omega,by omega,by omega⟩
    have hh : (i:ℤ)^2+p^2+q^2=2*m := by exact_mod_cast h
    push_cast
    have sq1 := congrArg (fun a : ℤ => a^2) hu
    have sq2 := congrArg (fun a : ℤ => a^2) hw
    linarith only [hh,sq1,sq2]
  rcases le_total j k with hl|hl
  · exact f j k hl hjk eq
  · exact f k j hl hjk.symm (by omega)

namespace Wide

def Tall (t a b e : ℤ) :=
  5*t ≤ a ∨ 5*t ≤ -a ∨ 5*t ≤ b ∨ 5*t ≤ -b ∨ 5*t ≤ e ∨ 5*t ≤ -e

def Miss (t a b e : ℤ) :=
  (a+e<t ∨ (2*a-b>t ∧ b+2*e>t)) ∧
  (a-e<t ∨ (2*a-b>t ∧ b-2*e>t)) ∧
  (b+e<t ∨ (2*b-a>t ∧ a+2*e>t)) ∧
  (b-e<t ∨ (2*b-a>t ∧ a-2*e>t)) ∧
  (-a-b<t ∨ (-2*a-e>t ∧ -2*b-e>t ∧ -2*a+e>t ∧ -2*b+e>t))

def Pos (t a b e : ℤ) :=
  2*a-b>t ∧ 2*b-a>t ∧ a+2*e>t ∧ a-2*e>t ∧ b+2*e>t ∧ b-2*e>t

def Neg (t a b e : ℤ) :=
  a+e<t ∧ a-e<t ∧ b+e<t ∧ b-e<t ∧
  -2*a-e>t ∧ -2*b-e>t ∧ -2*a+e>t ∧ -2*b+e>t

def T5 (t a b e : ℤ) := Miss (5*t) (3*a-4*b) (-4*a-3*b) (5*e)
def F5 (t a b e : ℤ) := Miss (5*t) (5*a) (-4*b+3*e) (3*b+4*e)

set_option maxHeartbeats 1000000 in
lemma trClass (ht : 0<t) (H : Tall t a b e) (x : Miss t a b e) (y : T5 t a b e) :
    (Pos t a b e ∧ Neg (5*t) (3*a-4*b) (-4*a-3*b) (5*e)) ∨
    (Neg t a b e ∧ Pos (5*t) (3*a-4*b) (-4*a-3*b) (5*e)) := by
  unfold Miss at x
  unfold T5 Miss at y
  unfold Tall at H
  rcases x with ⟨p|p,q|q,r|r,s|s,u|u⟩
  · exfalso; clear y; omega
  · right; exact ⟨⟨p,q,r,s,u⟩,by unfold Pos;omega⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; clear y; omega
  · exfalso; clear y; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; clear y; omega
  · exfalso; clear y; omega
  · exfalso; clear y; omega
  · exfalso; clear y; omega
  · exfalso; clear y; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; clear y; omega
  · exfalso; clear y; omega
  · exfalso; omega
  · exfalso; clear y; omega
  · exfalso; clear y; omega
  · exfalso; clear y; omega
  · exfalso; clear y; omega
  · exfalso; clear y; omega
  · exfalso; clear y; omega
  · exfalso; clear y; omega
  · exfalso; clear y; omega
  · exfalso; clear y; omega
  · left; exact ⟨⟨p.1,r.1,r.2,s.2,p.2,q.2⟩,by unfold Neg;omega⟩
  · exfalso; clear y; omega

end Wide
namespace Wide

set_option maxHeartbeats 600000 in
lemma trP0 {s : ℤ} (ht : 0<t) (H : Tall t a b e) (h : e≤0)
    (u : Pos t a b e) (v : Neg (5*t) (3*a-4*b) (-4*a-3*b) (5*e))
    (hs : 3*s=2*(a-b+e)) (x : Miss t (a-s) (b+s) (s-e)) (y : F5 t (a-s) (b+s) (e-s)) :
    False := by
  unfold Pos at u
  unfold Neg at v
  unfold Tall at H
  unfold Miss at x
  unfold F5 Miss at y
  omega

set_option maxHeartbeats 600000 in
lemma trP1 {s : ℤ} (ht : 0<t) (H : Tall t a b e) (h : e≤0)
    (u : Pos t a b e) (v : Neg (5*t) (3*a-4*b) (-4*a-3*b) (5*e))
    (hs : 3*s=2*(a-b+e)) (x : Miss t (e-s) (s-a) (b+s)) :
    False := by
  unfold Pos at u
  unfold Neg at v
  unfold Tall at H
  unfold Miss at x
  omega

set_option maxHeartbeats 600000 in
lemma trP2 {s : ℤ} (ht : 0<t) (H : Tall t a b e) (h : e≤0)
    (u : Pos t a b e) (v : Neg (5*t) (3*a-4*b) (-4*a-3*b) (5*e))
    (hs : 3*s=2*(a-b+e)) (x : Miss t (-b-s) (s-e) (s-a)) :
    False := by
  unfold Pos at u
  unfold Neg at v
  unfold Tall at H
  unfold Miss at x
  omega

set_option maxHeartbeats 600000 in
lemma trN0 {s : ℤ} (ht : 0<t) (H : Tall t a b e) (h : 0≤e)
    (u : Neg t a b e) (v : Pos (5*t) (3*a-4*b) (-4*a-3*b) (5*e))
    (hs : 3*s=2*(a-b+e)) (x : Miss t (a-s) (b+s) (s-e)) (y : F5 t (a-s) (b+s) (e-s)) :
    False := by
  unfold Neg at u
  unfold Pos at v
  unfold Tall at H
  unfold Miss at x
  unfold F5 Miss at y
  omega

set_option maxHeartbeats 600000 in
lemma trN1 {s : ℤ} (ht : 0<t) (H : Tall t a b e) (h : 0≤e)
    (u : Neg t a b e) (v : Pos (5*t) (3*a-4*b) (-4*a-3*b) (5*e))
    (hs : 3*s=2*(a-b+e)) (x : Miss t (e-s) (s-a) (b+s)) :
    False := by
  unfold Neg at u
  unfold Pos at v
  unfold Tall at H
  unfold Miss at x
  omega

set_option maxHeartbeats 600000 in
lemma trN2 {s : ℤ} (ht : 0<t) (H : Tall t a b e) (h : 0≤e)
    (u : Neg t a b e) (v : Pos (5*t) (3*a-4*b) (-4*a-3*b) (5*e))
    (hs : 3*s=2*(a-b+e)) (x : Miss t (-b-s) (s-e) (s-a)) (y : T5 t (s-e) (-b-s) (s-a)) :
    False := by
  unfold Neg at u
  unfold Pos at v
  unfold Tall at H
  unfold Miss at x
  unfold T5 Miss at y
  omega
end Wide
namespace Wide

def Stuck (m t : ℤ) := ∀ a b e, Frame m t a b e → Miss t a b e

lemma Stuck.tr (no : Stuck m t) (f : Frame m t a b e) (r : 5 ∣ b-2*a) :
    T5 t a b e := by
  obtain ⟨x,y,g,h,k⟩ := f.turn r
  unfold T5
  rw [← h,← k]
  have := no _ _ _ g
  unfold Miss at *
  omega

lemma Stuck.fl (no : Stuck m t) (f : Frame m t a b e) (r : 5 ∣ e-3*b) :
    F5 t a b e := by
  obtain ⟨y,z,g,h,k⟩ := f.flip r
  unfold F5
  rw [← h,← k]
  have := no _ _ _ g
  unfold Miss at *
  omega

lemma tall (f : Frame m t a b e) (hm : 75*t^2≤ m) : Tall t a b e := by
  by_contra n
  unfold Tall at n
  have h1 : a^2 < 25*t^2 := by nlinarith only [mul_pos (show 0<5*t+a by omega) (show 0<5*t-a by omega)]
  have h2 : b^2 < 25*t^2 := by nlinarith only [mul_pos (show 0<5*t+b by omega) (show 0<5*t-b by omega)]
  have h3 : e^2 < 25*t^2 := by nlinarith only [mul_pos (show 0<5*t+e by omega) (show 0<5*t-e by omega)]
  linarith only [h1,h2,h3,hm,f.norm]

lemma Stuck.notTurn (no : Stuck m t) (ht : 0<t) (ht3 : t%3≠0) (hm : 75*t^2≤ m)
    (f : Frame m t a b e) (h : 5 ∣ e) (r : 5 ∣ b-2*a) : False := by
  have aux {z : ℤ} (g : Frame m t a b z) (hz : 5 ∣ z)
      (p : 0<a → z≤0) (q : a≤0 → 0≤z) : False := by
    have H := tall g hm
    rcases trClass ht H (no _ _ _ g) (no.tr g r) with ⟨u,v⟩|⟨u,v⟩
    · have h0 := p (by unfold Pos at u;omega)
      obtain ⟨s,hs,K|K|K⟩ := g.walk ht3
      · exact trP0 ht H h0 u v hs (no _ _ _ K) (no.fl (by simpa only [neg_sub] using K.neg) (by omega))
      · exact trP1 ht H h0 u v hs (no _ _ _ K)
      · exact trP2 ht H h0 u v hs (no _ _ _ K)
    · have h0 := q (by unfold Neg at u;omega)
      obtain ⟨s,hs,K|K|K⟩ := g.walk ht3
      · exact trN0 ht H h0 u v hs (no _ _ _ K) (no.fl (by simpa only [neg_sub] using K.neg) (by omega))
      · exact trN1 ht H h0 u v hs (no _ _ _ K)
      · exact trN2 ht H h0 u v hs (no _ _ _ K) (no.tr K.symm (by omega))
  by_cases hx : 0<a
  · rcases le_total e 0 with i|i
    · exact aux f h (by omega) (by omega)
    · exact aux f.neg (by omega) (by omega) (by omega)
  · rcases le_total e 0 with i|i
    · exact aux f.neg (by omega) (by omega) (by omega)
    · exact aux f h (by omega) (by omega)
end Wide
namespace Wide
def Mixed (t a b e : ℤ) := a-e<t ∧ b+e<t ∧ -a-b<t

lemma mixF (ht : 0<t) (H : Tall t a b e) (h : Mixed t a b e)
    (p : F5 t a b (-e) ∨ F5 t b a e ∨ T5 t a b e ∨ T5 t b a e) : False := by
  unfold Tall at H
  unfold Mixed at h
  unfold F5 T5 Miss at p
  omega

lemma mix3 {s : ℤ} (ht : 0<t) (H : Tall t a b e) (h : Mixed t a b e) (hy : b≤a)
    (hs : 3*s=2*(a-b+ -e))
    (p : Miss t (a-s) (b+s) (s- -e) ∨ Miss t (-b-s) (s- -e) (s-a) ∨
      (Miss t (-e-s) (s-a) (b+s) ∧ F5 t (s-a) (-e-s) (b+s))) : False := by
  unfold Tall at H
  unfold Mixed at h
  unfold F5 Miss at p
  omega

def Five (m : ℤ) := (m:ZMod 5)=0 ∨ SplitFive m

lemma residues (hm : Five m) (f : Frame m t a b e) :
    5 ∣ -e-3*b ∨ 5 ∣ e-3*a ∨ 5 ∣ b-2*a ∨ 5 ∣ a-2*b ∨
    5 ∣ -e-3*a ∨ (5 ∣ a ∧ 5 ∣ e-3*b) := by
  have table : ∀ x y z : ZMod 5,
      (x^2+y^2+z^2=0 ∨ x^2+y^2+z^2=1 ∨ x^2+y^2+z^2= -1) →
      -z=3*y ∨ z=3*x ∨ y=2*x ∨ x=2*y ∨ -z=3*x ∨ (x=0 ∧ z=3*y) := by decide +kernel
  have dvd5 (x : ℤ) : 5 ∣ x ↔ (x:ZMod 5)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd x 5).symm
  simp only [dvd5,Int.cast_sub,Int.cast_neg,Int.cast_mul,Int.cast_ofNat,sub_eq_zero]
  exact table a b e (by unfold Five SplitFive at hm;rw [← f.norm] at hm;push_cast at hm;exact hm)

lemma Stuck.excl (no : Stuck m t) (ht : 0<t) (ht3 : t%3≠0) (hm : 75*t^2≤ m)
    (p : Five m) (f : Frame m t a b e) : ¬Mixed t a b e := by
  have main {a b e : ℤ} (g : Frame m t a b e) (hy : b≤a) (h : Mixed t a b e) : False := by
    have H := tall g hm
    have l := mixF ht H h
    have r : 5 ∣ -e-3*a ∨ (5 ∣ a ∧ 5 ∣ e-3*b) := by
      rcases residues p g with u|u|u|u|u
      · exact (l (.inl (no.fl g.neg u))).elim
      · exact (l (.inr (.inl (no.fl g.symm u)))).elim
      · exact (l (.inr (.inr (.inl (no.tr g u))))).elim
      · exact (l (.inr (.inr (.inr (no.tr g.symm u))))).elim
      · exact u
    obtain ⟨s,hs,G|G|G⟩ := g.neg.walk ht3
    · exact mix3 ht H h hy hs (.inl (no _ _ _ G))
    · rcases r with u|⟨u,v⟩
      · exact mix3 ht H h hy hs (.inr (.inr ⟨no _ _ _ G,no.fl G.symm (by omega)⟩))
      · exact no.notTurn ht ht3 hm G.symm (by omega) (by omega)
    · exact mix3 ht H h hy hs (.inr (.inl (no _ _ _ G)))
  intro h
  rcases le_total b a with hl|hl
  · exact main f hl h
  · exact main f.symm.neg hl (by unfold Mixed at *;omega)
end Wide
namespace Wide

def Clean (t a b e : ℤ) := Miss t a b e ∧ ¬Mixed t a b e ∧ ¬Mixed t a b (-e)

lemma Stuck.clean (no : Stuck m t) (ht : 0<t) (ht3 : t%3≠0) (hm : 75*t^2≤ m)
    (p : Five m) (f : Frame m t a b e) : Clean t a b e :=
  ⟨no _ _ _ f,no.excl ht ht3 hm p f,no.excl ht ht3 hm p f.neg⟩

lemma clean_scale (h : Clean t a b e) : Clean (5*t) (5*a) (5*b) (5*e) := by
  unfold Clean Miss Mixed at *
  omega

set_option maxHeartbeats 600000 in
lemma cleanFlip (ht : 0<t) (H : Tall t a b e) (p : Clean t a b e)
    (q : Clean (5*t) (5*a) (-4*b+3*e) (3*b+4*e)) :
    0<a ∧ 0<b ∧ b<e := by
  unfold Tall at H
  unfold Clean Miss Mixed at p q
  omega

lemma Stuck.plus (no : Stuck m t) (ht : 0<t) (ht3 : t%3≠0) (hm : 75*t^2≤ m)
    (p : Five m) (f : Frame m t a b e) (r : 5 ∣ e-3*b) :
    0<a ∧ 0<b ∧ b<e ∧ ¬PairTurn a b := by
  obtain ⟨x,y,g,h,k⟩ := f.flip r
  have H := tall f hm
  have l := clean_scale (no.clean ht ht3 hm p g)
  rw [h,k] at l
  obtain ⟨ha,hb,he⟩ := cleanFlip ht H (no.clean ht ht3 hm p f) l
  refine ⟨ha,hb,he,?_⟩
  rintro (u|u)
  · have w := trClass ht H (no _ _ _ f) (no.tr f u)
    unfold Pos Neg at w
    omega
  · have w := trClass ht (tall f.symm hm) (no _ _ _ f.symm) (no.tr f.symm u)
    unfold Pos Neg at w
    omega
end Wide

namespace Wide

def Fit (t d s : ℤ) := t ≤ d ∧ (d ≤ t+s ∨ d ≤ t-s)

def Hit (t a b e : ℤ) : Prop :=
  Fit t (a+e) (a-b-e) ∨ Fit t (a-e) (a-b+e) ∨
  Fit t (b+e) (b-a-e) ∨ Fit t (b-e) (b-a+e) ∨
  Fit t (-a-b) (b-a+e) ∨ Fit t (-a-b) (b-a-e)


lemma miss_of_no_hit (h : ¬Hit t a b e) : Miss t a b e := by
  unfold Hit Fit at h
  unfold Miss
  omega

theorem cone_of_fit {n : ℕ} {t X Y Z : ℤ} 
    (hN : X^2+Y^2+Z^2=6*(n:ℤ)-t^2)
    (hyz : Y%2=Z%2) (hx : X%2=t%2)
    (hd : (Y-Z)%3=t%3) (hs : (X+Y+Z)%3=0)
    (hp : Fit t (Y-Z) (X+Y+Z)) : Cone n t := by
  let A := (Y-Z)/2
  let B := (X+Y+Z)/3
  let W := (Y+Z-2*X)/6
  have ha : 2*A=Y-Z := by unfold A;omega
  have hb : 3*B=X+Y+Z := by unfold B;omega
  have hw : 6*W=Y+Z-2*X := by unfold W;omega
  unfold Fit at hp
  have hab : |B|=B ∨ |B|= -B := abs_choice B
  have hpos := abs_nonneg B
  refine ⟨A,|B|,W,?_,by omega,by omega,by omega,?_⟩
  · rw [sq_abs, ← hN]
    have hX : X=B-2*W := by omega
    have hY : Y=A+B+W := by omega
    have hZ : Z= -A+B+W := by omega
    rw [hX,hY,hZ]
    ring
  · omega
theorem cone_of_hit {n : ℕ} {t a b e : ℤ} (hn : n%2=0) 
    (h : Frame (6*(n:ℤ)-t^2) t a b e)
    (good : Hit t a b e) : Cone n t := by
  obtain ⟨he,ha,hb,hc⟩ := h
  have par : a%2=t%2 ∧ b%2=t%2 ∧ e%2=t%2 := by
    clear ha hb hc good
    have p := sq_four a
    have q := sq_four b
    have r := sq_four e
    have s := sq_four t
    have res : a%2+b%2+e%2+t%2=0 ∨ a%2+b%2+e%2+t%2=4 := by omega
    omega
  rcases good with h|h|h|h|h|h
  · apply cone_of_fit (X:= -b) (Y:=a) (Z:= -e) (by linarith only [he])
      (by omega) (by omega) (by omega) (by omega)
    rwa [show a - -e=a+e by ring,show -b+a+ -e=a-b-e by ring]
  · apply cone_of_fit (X:= -b) (Y:=a) (Z:=e) (by linarith only [he])
      (by omega) (by omega) (by omega) (by omega)
    rwa [show -b+a+e=a-b+e by ring]
  · apply cone_of_fit (X:= -a) (Y:=b) (Z:= -e) (by linarith only [he])
      (by omega) (by omega) (by omega) (by omega)
    rwa [show b - -e=b+e by ring,show -a+b+ -e=b-a-e by ring]
  · apply cone_of_fit (X:= -a) (Y:=b) (Z:=e) (by linarith only [he])
      (by omega) (by omega) (by omega) (by omega)
    rwa [show -a+b+e=b-a+e by ring]
  · apply cone_of_fit (X:= e) (Y:= -a) (Z:=b) (by linarith only [he])
      (by omega) (by omega) (by omega) (by omega)
    rwa [show e+ -a+b=b-a+e by ring]
  · apply cone_of_fit (X:= -e) (Y:= -a) (Z:=b) (by linarith only [he])
      (by omega) (by omega) (by omega) (by omega)
    rwa [show -e+ -a+b=b-a-e by ring]

lemma Stuck.rigid (no : Stuck m t) (ht : 0<t) (ht3 : t%3≠0) (hm : 75*t^2≤ m)
    (p : Five m) : Rigid m t where
  nonzero := ht3
  plus := fun {_ _ _} f => no.plus ht ht3 hm p f
  notTurn := fun _ {_ _ _} f => no.notTurn ht ht3 hm f

theorem shifted (three : Three) {n : ℕ} (hn : n%4=2) (hx : n%16≠10)
    (ht : 8 ∣ t) (hpos : 0<t) (ht3 : t%3≠0)
    (p : Five (6*(n:ℤ)-t^2)) (size : 76*t^2≤6*(n:ℤ)) : Cone n t := by
  let m := 6*(n:ℤ)-t^2
  have hm : 75*t^2≤ m := by unfold m; omega
  have ht2 : 64 ∣ t^2 := by obtain ⟨u,rfl⟩ := ht;exact ⟨u^2,by ring⟩
  have h0 : 0 ≤ m := by linarith only [hm,sq_nonneg t]
  have h16 : ¬16 ∣ m := by unfold m;omega
  have h3 : m%3=2 := by have := sq_three t;unfold m;omega
  have ex : ∀ i j : ℕ, m.toNat ≠ 4^i*(8*j+7) := by
    rintro (_|_|i) j he
    · rw [pow_zero,one_mul] at he
      unfold m at *
      omega
    · rw [pow_one] at he
      unfold m at *
      omega
    · have : 16 ∣ m.toNat := ⟨4^i*(8*j+7),by rw [he,pow_add];ring⟩
      omega
  obtain ⟨x,y,z,h⟩ := three _ ex
  have hz : (x:ℤ)^2+y^2+z^2=m := by
    conv_rhs => rw [← Int.toNat_of_nonneg h0]
    exact_mod_cast h
  obtain ⟨a,b,e,f,_⟩ := orient h3 ht3 hz
  by_contra hc
  have no : Stuck m t := fun _ _ _ g =>
    miss_of_no_hit (fun u => hc (cone_of_hit (by omega) g u))
  have rig := no.rigid hpos ht3 hm p
  rcases p with p|p
  · exact rig.coprime ht3 f p
  · have sm := rig.small p h3 ht3 f h16
    have he := (rig.axis p f).2.2.2
    have h1 : 1≤t^2 := by nlinarith
    rcases sm with rfl|rfl <;> norm_num at he <;> omega

end Wide

namespace Wide

theorem twoChoices (n : ℕ) (t : ℤ) (ht : (t:ZMod 5)≠0) :
    Five (6*(n:ℤ)-t^2) ∨ Five (6*(n:ℤ)-(8*t)^2) := by
  have table : ∀ x y : ZMod 5, y≠0 →
      (x-y^2=0 ∨ x-y^2=1 ∨ x-y^2= -1) ∨
      (x-(8*y)^2=0 ∨ x-(8*y)^2=1 ∨ x-(8*y)^2= -1) := by decide +kernel
  unfold Five SplitFive
  push_cast
  exact table (6*n) t ht

def Large (n : ℕ) := 830123 ≤ n

lemma largeEven (three : Three) {n c : ℕ} (hn : n%4=2) (hx : n%16≠10)
    (hc : Coeff c) (hs : Large n) : Good n c := by
  let t : ℤ := if c=1 then 8 else if c=2 then 32 else 16
  have ht : (c:ℤ)*t=8 ∨ (c:ℤ)*t=8^2 := by
    unfold t
    rcases hc with rfl|rfl|rfl <;> decide
  have val : t=8 ∨ t=16 ∨ t=32 := by unfold t;split_ifs <;> simp
  have h5 : (t:ZMod 5)≠0 := by rcases val with h|h|h <;> rw [h] <;> decide
  unfold Large at hs
  rcases twoChoices n t h5 with l|l
  · apply good_of_rep (s:=t) (rep_of_cone (by omega) (shifted three hn hx (by omega)
        (by omega) (by omega) l ?_))
    · rcases ht with h|h
      · exact Or.inr ⟨1,by rw [h,pow_one]⟩
      · exact Or.inr ⟨2,h⟩
    · rcases val with h|h|h <;> rw [h] <;> norm_num <;> omega
  · apply good_of_rep (s:=8*t) (rep_of_cone (by omega) (shifted three hn hx (by omega)
        (by omega) (by omega) l ?_))
    · rcases ht with h|h
      · exact Or.inr ⟨2,by rw [show (c:ℤ)*(8*t)=8*(c*t) by ring,h];norm_num⟩
      · exact Or.inr ⟨3,by rw [show (c:ℤ)*(8*t)=8*(c*t) by ring,h];norm_num⟩
    · rcases val with h|h|h <;> rw [h] <;> norm_num <;> omega

end Wide

namespace Bits

def band (f : Nat → Nat) (n : Nat) : Nat := Nat.rec 0 (fun i b => b ||| f i) n

def block (n : Nat) := (1 <<< n) - (1:Nat)

def spread (x : Nat) (i : Nat) : Nat :=
  Nat.rec x (fun j q => q ||| (q <<< (16 <<< j))) i

theorem hit {f : ℕ → ℕ} {n j : ℕ} (h : (band f n).testBit j = true) :
    ∃ i < n, (f i).testBit j = true := by
  induction n with
  | zero => simp [band] at h
  | succ n ih =>
    change (band f n ||| f n).testBit j = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨i,hi,e⟩ := ih h
      exact ⟨i,by omega,e⟩
    · exact ⟨n,by omega,h⟩

theorem moved {s d i : ℕ} (h : (s <<< d).testBit i = true) :
    d ≤ i ∧ s.testBit (i-d) = true := by
  simpa only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] using h

theorem singleton_hit {i j : ℕ} (h : ((1:ℕ) <<< i).testBit j = true) : i = j := by
  obtain ⟨h1,h2⟩ := moved h
  rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h2
  omega

lemma spread_hit {word j i : ℕ} (hw : word < 2^16) (H : (spread word i).testBit j = true) :
    word.testBit (j%16) = true := by
  induction i generalizing j with
  | zero =>
    change word.testBit j = true at H
    by_cases h : j < 16
    · rwa [Nat.mod_eq_of_lt h]
    · have ht := Nat.testBit_lt_two_pow (hw.trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt h)))
      simp [ht] at H
  | succ i ih =>
    change (spread word i ||| (spread word i <<< (16 <<< i))).testBit j = true at H
    rw [Nat.testBit_or,Bool.or_eq_true] at H
    rcases H with H|H
    · exact ih H
    · obtain ⟨hle,he⟩ := moved H
      have e : (j-(16 <<< i))%16=j%16 := by
        rw [Nat.shiftLeft_eq] at hle ⊢
        exact (Nat.add_mul_mod_self_left (j-16*2^i) 16 (2^i)).symm.trans
          (congrArg (·%16) (Nat.sub_add_cancel hle))
      rw [← e]
      exact ih he


lemma block_hit {mask width i : ℕ} (h : mask &&& block width = block width) (hi : i < width) :
    mask.testBit i = true := by
  have h1 := congrArg (fun x : ℕ => x.testBit i) h
  have hb : (block width).testBit i = true := by
    rw [block,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact hi
  rwa [Nat.testBit_and,hb,Bool.and_true] at h1


def squares (w : ℕ) : ℕ := band (fun i => 1 <<< (i^2)) w
def lower (w u : ℕ) : ℕ := band (fun j => squares w <<< (3*j^2)) u
def full (w v : ℕ) : ℕ := band (fun j => lower w (j+1) <<< (2*j^2)) v

lemma ordered {w v n : ℕ} (h : (full w v).testBit n=true) : Ordered n := by
  obtain ⟨b,_,hb⟩ := hit h
  obtain ⟨h1,h2⟩ := moved hb
  obtain ⟨a,ha,h3⟩ := hit h2
  obtain ⟨h4,h5⟩ := moved h3
  obtain ⟨c,_,h6⟩ := hit h5
  have he := singleton_hit h6
  exact ⟨a,b,c,by omega,by omega⟩

def spor : ℕ :=
  (1 <<< 7) ||| (1 <<< 13) ||| (1 <<< 23) ||| (1 <<< 65) ||| (1 <<< 127) ||| (1 <<< 157) ||| (1 <<< 322) ||| (1 <<< 407)

lemma spor_hit {n : ℕ} (h : spor.testBit n = true) : Special n := by
  simp only [spor,Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with ((((((h|h)|h)|h)|h)|h)|h)|h <;>
    rw [← singleton_hit h] <;> unfold Special <;> decide

def mask (w v : ℕ) := full w v ||| spread 5393 16 ||| spor

lemma covered {w v N : ℕ} (h : mask w v &&& block N=block N) (n : ℕ)
    (hn : n<N) (h4 : ¬4 ∣ n) (h10 : n%16≠10) (he : ¬Special n) :
    Ordered n := by
  have H := block_hit h hn
  rw [mask,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_or,Bool.or_eq_true] at H
  rcases H with (H|H)|H
  · exact ordered H
  · have e := spread_hit (by decide) H
    have aux : ∀ r : Fin 16, (5393:ℕ).testBit r.val = true → r.val%4=0 ∨ r.val=10 := by decide +kernel
    have k := aux ⟨n%16,by omega⟩ e
    dsimp only at k
    omega
  · exact (he (spor_hit H)).elim

end Bits

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem bitsCheck :
    Bits.mask 900 256 &&& Bits.block 830123 = Bits.block 830123 := by
  decide +kernel

theorem smallOrdered (n : ℕ) (hn : n<830123) (h4 : ¬4 ∣ n) (h10 : n%16≠10)
    (he : ¬Special n) : Ordered n :=
  Bits.covered bitsCheck n hn h4 h10 he


/-- Only two families remain. -/
def OddCase := ∀ n : ℕ, n%2=1 → ¬3 ∣ n → 830123≤n → ∀ c : ℕ, Coeff c → Good n c

def HardCase := ∀ n : ℕ, n%16=10 → ∀ c : ℕ, Coeff c →
  ¬Wide.Five (6*(n:ℤ)-(required c)^2) → Cone n (required c)

theorem remaining (three : Three) (ho : OddCase) (hh : HardCase) : Target := by
  apply of_base
  intro n hn c hc
  by_cases h : n%16=10
  · apply (shifted_iff h hc).mpr
    have ht : Shift (required c) := by unfold required Shift;split_ifs <;> simp
    by_cases p : Wide.Five (6*(n:ℤ)-(required c)^2)
    · rcases p with p|p
      · exact shifted_ram three h ht p
      · exact shifted_five three h ht p
    · exact hh n h c hc p
  by_cases s : Special n
  · exact sporadic s hc
  have go (h : Ordered n) : Good n c := good_of_rep (zero_iff.mpr h) (Or.inl (mul_zero _))
  by_cases sm : n<830123
  · exact go (smallOrdered n sm hn h s)
  by_cases d : 3 ∣ n
  · exact go (ordered_three three hn h d)
  by_cases he : n%4=2
  · exact Wide.largeEven three he h hc (by unfold Wide.Large;omega)
  · exact ho n (by omega) d (by omega) c hc

theorem remainingBoth (three : Three) (ho : OddCase) (hh : HardCase) : Target ∧ CubeTarget := by
  exact ⟨remaining three ho hh,cubes_of_powers (remaining three ho hh)⟩

theorem closedReduction (ho : OddCase) (hh : HardCase) : Target ∧ CubeTarget :=
  remainingBoth OMAmo302465R1H1Legendre.legendre_three_squares ho hh

end PowerEight
end

section

namespace PowerEight

namespace Fan

structure Vec where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq

def dot (r v : Vec) := r.x*v.x+r.y*v.y+r.z*v.z
def sm (s : ℤ) (v : Vec) : Vec := ⟨s*v.x,s*v.y,s*v.z⟩
def add (v w : Vec) : Vec := ⟨v.x+w.x,v.y+w.y,v.z+w.z⟩
def sub (v w : Vec) : Vec := ⟨v.x-w.x,v.y-w.y,v.z-w.z⟩
def neg (v : Vec) := sm (-1) v

structure Mat where
  a : Vec
  b : Vec
  c : Vec
  deriving DecidableEq

def act (R : Mat) (v : Vec) : Vec := ⟨dot R.a v,dot R.b v,dot R.c v⟩
def lin (r : Vec) (R : Mat) := add (add (sm r.x R.a) (sm r.y R.b)) (sm r.z R.c)
def comp (R S : Mat) : Mat := ⟨lin R.a S, lin R.b S, lin R.c S⟩

@[simp] lemma dot_sm (s : ℤ) (u v : Vec) : dot (sm s u) v=s*dot u v := by
  simp only [dot,sm];ring
@[simp] lemma dot_add (a b v : Vec) : dot (add a b) v=dot a v+dot b v := by
  simp only [dot,add];ring
@[simp] lemma dot_sub (a b v : Vec) : dot (sub a b) v=dot a v-dot b v := by
  simp only [dot,sub];ring
@[simp] lemma dot_neg (u v : Vec) : dot (neg u) v= -dot u v := by
  simp [neg]
@[simp] lemma dot_lin (r : Vec) (R : Mat) (v : Vec) : dot (lin r R) v=dot r (act R v) := by
  rw [lin,dot_add,dot_add,dot_sm,dot_sm,dot_sm]
  rfl

lemma act_comp (R S : Mat) (v : Vec) : act (comp R S) v=act R (act S v) := by
  simp only [act,comp,dot_lin]

def InCone (v : Vec) (A : List Vec) : Prop := ∀ r ∈ A, 0 < dot r v

lemma cons_iff {v a : Vec} {A : List Vec} :
    InCone v (a::A) ↔ 0<dot a v ∧ InCone v A := by
  simp [InCone]

lemma append_iff {v : Vec} {A B : List Vec} :
    InCone v (A++B) ↔ InCone v A ∧ InCone v B := by
  simp [InCone,or_imp,forall_and]

lemma in_nil (v : Vec) : InCone v [] := by simp [InCone]

def col (x y e : Vec) : List Vec × List Vec :=
  ([neg (add x e)],[add y (sm 2 e),sub (sm 2 x) y])

def clauses (R : Mat) (k : ℕ) : List Vec × List Vec :=
  let a := R.a
  let b := R.b
  let e := R.c
  match k with
  | 0 => col a b e
  | 1 => col a b (neg e)
  | 2 => col b a e
  | 3 => col b a (neg e)
  | _ => ([add a b],[sub (sm (-2) a) e,add (sm (-2) a) e,sub (sm (-2) b) e,add (sm (-2) b) e])

def Bad (w : Vec) := ¬ Angle w.x w.y w.z ∧
    w.x+w.z≠0 ∧ w.x-w.z≠0 ∧ w.y+w.z≠0 ∧ w.y-w.z≠0 ∧ w.x+w.y≠0

lemma disj {v : Vec} {R : Mat} (h : Bad (act R v)) (k : ℕ) :
    InCone v (clauses R k).1 ∨ InCone v (clauses R k).2 := by
  simp only [Bad,act,Angle,Pass] at h
  rcases k with _|_|_|_|k <;>
    simp only [clauses,col,cons_iff,in_nil,dot_neg,dot_add,dot_sm,dot_sub,and_true] <;> omega
end Fan

namespace Fan

def id3 : Mat := ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩

@[simp] lemma id_act (v) : act id3 v = v := by
  cases v
  simp [act,id3,dot]

def weight (A : List Vec) (u : Vec) (i : ℕ) :=
  sm ((i/64:ℕ)+1 : ℤ) (A.getD (i%64) u)

theorem weight_pos {v u : Vec} {A : List Vec} (ha : InCone v A) (hu : 0<dot u v) (i : ℕ) :
    0 < dot (weight A u i) v := by
  unfold weight
  rw [dot_sm]
  apply mul_pos (by omega)
  by_cases h : i%64 < A.length
  · simp only [List.getD,List.getElem?_eq_getElem h,Option.getD_some]
    exact ha _ (List.getElem_mem _)
  · simpa only [List.getD,List.getElem?_eq_none (not_lt.mp h),Option.getD_none] using hu

inductive Cert where
  | stop (i j k l : ℕ)
  | split (idx : ℕ) (yes no : Cert)

def check (L : List Mat) (u : Vec) (A : List Vec) : Cert → Bool
  | .stop i j k l =>
    let w := weight A u
    decide (add (add (w i) (w j)) (add (w k) (w l)) = ⟨0,0,0⟩)
  | .split idx yes no =>
    let f := clauses (L.getD (idx/5) id3) (idx%5)
    check L u (f.1++A) yes && check L u (f.2++A) no

def Fails (L : List Mat) (v : Vec) := ∀ R ∈ L, Bad (act R v)

theorem refute {L : List Mat} {u v : Vec} (hv : Bad v) (h : Fails L v)
    (hu : 0<dot u v) (A : List Vec) (c : Cert)
    (ha : InCone v A) (ok : check L u A c = true) : False := by
  induction c generalizing A with
  | stop i j k l =>
    rw [check,decide_eq_true_iff] at ok
    have g := congrArg (fun w => dot w v) ok
    simp only [dot_add] at g
    have z : dot ⟨0,0,0⟩ v=0 := by simp [dot]
    linarith only [z,g,weight_pos ha hu i,weight_pos ha hu j,weight_pos ha hu k,weight_pos ha hu l]
  | split idx yes no ih jh =>
    rw [check,Bool.and_eq_true] at ok
    have hb : Bad (act (L.getD (idx/5) id3) v) := by
      by_cases p : idx/5 < L.length
      · simp only [List.getD,List.getElem?_eq_getElem p,Option.getD_some]
        exact h _ (List.getElem_mem _)
      · simpa only [List.getD,List.getElem?_eq_none (not_lt.mp p),Option.getD_none,id_act] using hv
    rcases disj hb (idx%5) with r|r
    · exact ih _ (append_iff.mpr ⟨r,ha⟩) ok.1
    · exact jh _ (append_iff.mpr ⟨r,ha⟩) ok.2
end Fan

namespace Fan

def regions : ℕ → List Vec
  | 0 => [⟨-1,0,1⟩,⟨-1,0,-1⟩,⟨0,-1,1⟩,⟨0,-1,-1⟩]
  | 1 => [⟨1,0,2⟩,⟨1,0,-2⟩,⟨0,1,2⟩,⟨0,1,-2⟩,⟨2,-1,0⟩,⟨-1,2,0⟩]
  | 2 => [⟨2,-1,0⟩,⟨-1,2,0⟩,⟨-1,0,1⟩,⟨0,-1,1⟩]
  | 3 => [⟨2,-1,0⟩,⟨-1,2,0⟩,⟨-1,0,-1⟩,⟨0,-1,-1⟩]
  | 4 => [⟨1,0,1⟩,⟨-2,0,-1⟩,⟨2,-1,0⟩,⟨0,1,2⟩]
  | 5 => [⟨0,1,1⟩,⟨0,-2,-1⟩,⟨-1,2,0⟩,⟨1,0,2⟩]
  | 6 => [⟨1,0,-1⟩,⟨-2,0,1⟩,⟨2,-1,0⟩,⟨0,1,-2⟩]
  | _ => [⟨0,1,-1⟩,⟨0,-2,1⟩,⟨-1,2,0⟩,⟨1,0,-2⟩]

lemma region_bad {v : Vec} (h : Bad v) :
    ∃ i : Fin 8, InCone v (regions i.val) := by
  have hb : Bad (act id3 v) := by rwa [id_act]
  have H := And.intro (disj hb 0) (And.intro (disj hb 1) (And.intro (disj hb 2) (And.intro (disj hb 3) (disj hb 4))))
  simp only [clauses,col,cons_iff,in_nil,and_true,dot_neg,dot_sm,dot_add,dot_sub] at H
  simp only [id3,dot] at H
  rcases H with ⟨p|p,q|q,r|r,s|s,u|u⟩
  · omega
  · refine ⟨⟨0,by decide⟩,?_⟩; simp only [regions,cons_iff,in_nil,and_true,dot];omega
  · omega
  · refine ⟨⟨7,by decide⟩,?_⟩; simp only [regions,cons_iff,in_nil,and_true,dot];omega
  · omega
  · refine ⟨⟨5,by decide⟩,?_⟩; simp only [regions,cons_iff,in_nil,and_true,dot];omega
  · omega
  · omega
  · omega
  · refine ⟨⟨6,by decide⟩,?_⟩; simp only [regions,cons_iff,in_nil,and_true,dot];omega
  · refine ⟨⟨3,by decide⟩,?_⟩; simp only [regions,cons_iff,in_nil,and_true,dot];omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨4,by decide⟩,?_⟩; simp only [regions,cons_iff,in_nil,and_true,dot];omega
  · omega
  · omega
  · refine ⟨⟨2,by decide⟩,?_⟩; simp only [regions,cons_iff,in_nil,and_true,dot];omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨1,by decide⟩,?_⟩; simp only [regions,cons_iff,in_nil,and_true,dot];omega
  · omega

def root (i : ℕ) := (regions i).getD 0 ⟨0,0,0⟩

lemma root_pos {i : Fin 8} {v : Vec} (h : InCone v (regions i.val)) :
    0 < dot (root i.val) v := by
  have aux : ∀ j : Fin 8, root j.val ∈ regions j.val := by decide +kernel
  exact h _ (aux i)

structure Cover where
  a : Cert
  b : Cert
  c : Cert
  d : Cert
  e : Cert
  f : Cert
  g : Cert
  h : Cert

def Cover.get (P : Cover) : ℕ → Cert
  | 0 => P.a
  | 1 => P.b
  | 2 => P.c
  | 3 => P.d
  | 4 => P.e
  | 5 => P.f
  | 6 => P.g
  | _ => P.h

def Covers (L : List Mat) (P : Cover) :=
  ∀ i : Fin 8, check L (root i.val) (regions i.val) (P.get i.val)=true

instance (L : List Mat) (P : Cover) : Decidable (Covers L P) := by
  unfold Covers
  infer_instance

theorem eliminates {L : List Mat} {P : Cover} {v : Vec} (H : Covers L P)
    (b : Bad v) (h : Fails L v) : False := by
  obtain ⟨i,hi⟩ := region_bad b
  exact refute b h (root_pos hi) _ _ hi (H i)
end Fan

namespace Fan

def N (v : Vec) := dot v v
def Fr (m t : ℤ) (v : Vec) := Frame m t v.x v.y v.z

def Dvd (p : ℤ) (v : Vec) := p ∣ v.x ∧ p ∣ v.y ∧ p ∣ v.z

instance (p : ℤ) (v : Vec) : Decidable (Dvd p v) := by unfold Dvd; infer_instance

def Along (p : ℤ) (v z : Vec) := ∃ k : ℤ, Dvd p (sub v (sm k z))

lemma dot_right (r v : Vec) (k : ℤ) : dot r (sm k v)=k*dot r v := by
  unfold dot sm;dsimp;ring

lemma act_sm (R : Mat) (v : Vec) (k : ℤ) : act R (sm k v)=sm k (act R v) := by
  simp only [act,dot_right]
  rfl

lemma dvd_act {p : ℤ} {v : Vec} (R : Mat) (h : Dvd p v) : Dvd p (act R v) := by
  have aux (r : Vec) : p ∣ dot r v :=
    dvd_add (dvd_add (dvd_mul_of_dvd_right h.1 _) (dvd_mul_of_dvd_right h.2.1 _))
      (dvd_mul_of_dvd_right h.2.2 _)
  exact ⟨aux _,aux _,aux _⟩

lemma act_sub (R : Mat) (v w : Vec) : act R (sub v w)=sub (act R v) (act R w) := by
  simp only [act,sub,dot]
  congr 1 <;> ring

lemma Along.act {p : ℤ} {v z : Vec} (h : Along p v z) (R : Mat) :
    Along p (Fan.act R v) (Fan.act R z) := by
  obtain ⟨k,hk⟩ := h
  have h1 := dvd_act R hk
  rw [act_sub,act_sm] at h1
  exact ⟨k,h1⟩

lemma Along.dvd {p : ℤ} {v z : Vec} (h : Along p v z) (hz : Dvd p z) : Dvd p v := by
  obtain ⟨k,hk⟩ := h
  have a {x y : ℤ} (Hx : p ∣ x-k*y) (Hy : p ∣ y) : p ∣ x := by
    simpa using dvd_add Hx (dvd_mul_of_dvd_right Hy k)
  exact ⟨a hk.1 hz.1,a hk.2.1 hz.2.1,a hk.2.2 hz.2.2⟩

lemma Along.trans {p : ℤ} {u v w : Vec} (h : Along p u v) (g : Along p v w) :
    Along p u w := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨j,hj⟩ := g
  have a {x y z : ℤ} (Hx : p ∣ x-k*y) (Hy : p ∣ y-j*z) : p ∣ x-k*j*z := by
    rw [show x-k*j*z=x-k*y+k*(y-j*z) by ring]
    exact dvd_add Hx (dvd_mul_of_dvd_right Hy k)
  exact ⟨k*j,a hk.1 hj.1,a hk.2.1 hj.2.1,a hk.2.2 hj.2.2⟩

lemma Bad.scale {v : Vec} (h : Bad v) {k : ℤ} (hk : 0<k) : Bad (sm k v) := by
  have u (x y : ℤ) : Pass (k*x) (k*y) → Pass x y := by
    rintro ⟨p,q⟩
    refine ⟨pos_of_mul_pos_right p hk.le,?_⟩
    rcases q with q|q
    · exact .inl (le_of_mul_le_mul_left q hk)
    · rw [← mul_neg] at q
      exact .inr (le_of_mul_le_mul_left q hk)
  simp only [Bad,Angle] at h
  simp only [Bad,Angle,sm,← mul_neg,← mul_sub,← mul_add]
  have h0 := ne_of_gt hk
  refine ⟨?_,mul_ne_zero h0 h.2.1,mul_ne_zero h0 h.2.2.1,mul_ne_zero h0 h.2.2.2.1,
    mul_ne_zero h0 h.2.2.2.2.1,mul_ne_zero h0 h.2.2.2.2.2⟩
  intro p
  exact h.1 (Or.imp (u _ _) (Or.imp (u _ _) (Or.imp (u _ _)
    (Or.imp (u _ _) (Or.imp (u _ _) (u _ _))))) p)

def AllBad (m t : ℤ) := ∀ v, Fr m t v → Bad v

def transpose (R : Mat) : Mat :=
  ⟨⟨R.a.x,R.b.x,R.c.x⟩,⟨R.a.y,R.b.y,R.c.y⟩,⟨R.a.z,R.b.z,R.c.z⟩⟩
def diag (p : ℤ) : Mat := ⟨⟨p,0,0⟩,⟨0,p,0⟩,⟨0,0,p⟩⟩
def rootLine : Vec := ⟨1,1,0⟩

def Rotation (p : ℤ) (R : Mat) :=
  comp (transpose R) R=diag (p^2) ∧ Dvd 3 (sub (act R rootLine) (sm p rootLine))

instance (p : ℤ) (R : Mat) : Decidable (Rotation p R) := by unfold Rotation;infer_instance

lemma rotation_N {p : ℤ} {R : Mat} (h : Rotation p R) (v : Vec) :
    N (act R v)=p^2*N v := by
  have H : N (act R v)=dot v (act (comp (transpose R) R) v) := by
    rw [act_comp]
    simp only [N,act,transpose,dot]
    ring
  rw [H,h.1]
  simp only [diag,act,dot,N];ring

end Fan

namespace Fan

lemma dvd3_rotate {p : ℤ} {R : Mat} {m t : ℤ} {v : Vec} (hr : Rotation p R)
    (f : Fr m t v) : Dvd 3 (sub (act R v) (sm p (sm t rootLine))) := by
  have d : Dvd 3 (sub v (sm t rootLine)) := by
    obtain ⟨_,a,b,e⟩ := f
    simp only [Dvd,sub,sm,rootLine,mul_one,mul_zero]
    omega
  have h := dvd_act R d
  rw [act_sub,act_sm] at h
  have lin {x y z : ℤ} (h1 : 3 ∣ x-t*y) (h2 : 3 ∣ y-p*z) : 3 ∣ x-p*(t*z) := by
    rw [show x-p*(t*z)=x-t*y+t*(y-p*z) by ring]
    exact dvd_add h1 (dvd_mul_of_dvd_right h2 t)
  exact ⟨lin h.1 hr.2.1,lin h.2.1 hr.2.2.1,lin h.2.2 hr.2.2.2⟩

lemma Fr.rotate {p : ℤ} {R : Mat} {m t : ℤ} {v : Vec} (f : Fr m t v)
    (h : Rotation p R) (hp : p%3≠0) (d : Dvd p (act R v)) :
    ∃ w, Fr m t w ∧ act R v=sm p w := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩ := d
  let w : Vec := ⟨x,y,z⟩
  have he : act R v=sm p w := by
    change Vec.mk (act R v).x (act R v).y (act R v).z = _
    rw [hx,hy,hz]
    rfl
  have u := dvd3_rotate h f
  rw [he] at u
  have g : Prime (3:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have n3 : ¬ (3:ℤ) ∣ p := by omega
  have div {a b : ℤ} (d : 3 ∣ p*a-p*b) : a%3=b%3 := by
    rw [← mul_sub] at d
    have := (g.dvd_or_dvd d).resolve_left n3
    omega
  have r : N v=m := by simp only [N,dot];rw [← f.norm];ring
  refine ⟨w,⟨?_,?_,?_,?_⟩,he⟩
  · have g := rotation_N h v
    rw [he,r] at g
    have d : N (sm p w)=p^2*(w.x^2+w.y^2+w.z^2) := by simp only [N,dot,sm];ring
    rw [d] at g
    exact mul_left_cancel₀ (pow_ne_zero 2 (show p≠0 by omega)) g
  · simpa [sm,rootLine] using div u.1
  · simpa [sm,rootLine] using div u.2.1
  · simpa [sm,rootLine] using div u.2.2
end Fan

namespace Fan

def tr3 : ℕ → Mat
| 0 => ⟨⟨1,2,-2⟩,⟨2,1,2⟩,⟨2,-2,-1⟩⟩
| 1 => ⟨⟨-2,2,1⟩,⟨-1,-2,2⟩,⟨2,1,2⟩⟩
| _ => ⟨⟨-2,-1,-2⟩,⟨2,-2,-1⟩,⟨-1,-2,2⟩⟩

theorem step {m t : ℤ} (ht : t%3≠0) {v : Vec} (f : Fr m t v) :
    ∃ i : Fin 3, ∃ w : Vec, Fr m t w ∧ act (tr3 i.val) v = sm 3 w := by
  rcases v with ⟨a,b,e⟩
  change Frame m t a b e at f
  obtain ⟨s,hs,h|h|h⟩ := f.walk ht
  · refine ⟨0,⟨a-s,b+s,s-e⟩,h,?_⟩
    change act (tr3 0) _ = _
    simp only [act,tr3,sm,dot]
    congr 1 <;> omega
  · refine ⟨1,⟨e-s,s-a,b+s⟩,h,?_⟩
    change act (tr3 1) _ = _
    simp only [act,tr3,sm,dot]
    congr 1 <;> omega
  · refine ⟨2,⟨-b-s,s-e,s-a⟩,h,?_⟩
    change act (tr3 2) _ = _
    simp only [act,tr3,sm,dot]
    congr 1 <;> omega

structure Entry where
  dir : Vec
  left : Mat
  right : Mat
  go : Fin 3 → ℕ
  k : Fin 3 → ℤ

structure Atlas where
  p : ℤ
  size : ℕ
  key : ℕ → Entry

def Atlas.next (A : Atlas) (q : ℕ) (d : Fin 3) := (A.key q).go d

def Atlas.OK (A : Atlas) (q : ℕ) :=
  let u := A.key q
  Rotation A.p u.left ∧ Rotation A.p u.right ∧
  Dvd A.p (act u.left u.dir) ∧ Dvd A.p (act u.right u.dir) ∧
  ∀ d : Fin 3, A.next q d < A.size ∧
    Dvd A.p (sub (act (tr3 d.val) u.dir) (sm (u.k d) (A.key (A.next q d)).dir))

instance (A : Atlas) (q : ℕ) : Decidable (A.OK q) := by
  unfold Atlas.OK
  dsimp only
  infer_instance

structure Sound (A : Atlas) : Prop where
  pos : 0<A.p
  cop : A.p%3≠0
  ok : ∀ q : Fin A.size, A.OK q.val

def At (A : Atlas) (q : ℕ) (v : Vec) := q<A.size ∧ Along A.p v (A.key q).dir

lemma Along.of_three {v z : Vec} {p : ℤ} (hp : p%3≠0) (h : Along p (sm 3 v) z) :
    Along p v z := by
  have ex : ∃ b c : ℤ, 3*b=1+p*c := by
    by_cases e : p%3=1
    · exact ⟨(1-p)/3,-1,by omega⟩
    · exact ⟨(1+p)/3,1,by omega⟩
  obtain ⟨b,c,hc⟩ := ex
  obtain ⟨k,hk⟩ := h
  have aux {x y : ℤ} (h1 : p ∣ 3*x-k*y) : p ∣ x-b*k*y := by
    rw [show x-b*k*y=b*(3*x-k*y)-p*(c*x) by linear_combination -x*hc]
    exact dvd_sub (dvd_mul_of_dvd_right h1 b) (dvd_mul_right _ _)
  exact ⟨b*k,aux hk.1,aux hk.2.1,aux hk.2.2⟩

lemma At.go {A : Atlas} (ha : Sound A) {q : ℕ} {v w : Vec} (h : At A q v)
    (d : Fin 3) (he : act (tr3 d.val) v=sm 3 w) : At A (A.next q d) w := by
  have H := (ha.ok ⟨q,h.1⟩).2.2.2.2 d
  refine ⟨H.1,Along.of_three ha.cop ?_⟩
  rw [← he]
  exact Along.trans (h.2.act _) ⟨(A.key q).k d,H.2⟩

def pair (A : Atlas) (q : ℕ) := [(A.key q).left,(A.key q).right]

lemma At.block {m t : ℤ} {A : Atlas} (ha : Sound A) (no : AllBad m t) {q : ℕ} {v : Vec}
    (f : Fr m t v) (h : At A q v) : Fails (pair A q) v := by
  have H := ha.ok ⟨q,h.1⟩
  have g (R : Mat) (r : Rotation A.p R) (u : Dvd A.p (act R (A.key q).dir)) :
      Bad (act R v) := by
    obtain ⟨w,g,e⟩ := f.rotate r ha.cop ((h.2.act R).dvd u)
    rw [e]
    exact (no w g).scale ha.pos
  intro R hr
  simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl
  · exact g _ H.1 H.2.2.1
  · exact g _ H.2.1 H.2.2.2.1

end Fan

namespace Fan

def cross (v u : Vec) : Vec :=
  ⟨v.y*u.z-v.z*u.y,v.z*u.x-v.x*u.z,v.x*u.y-v.y*u.x⟩

lemma cancel3 {u v : Vec} (h : sm 3 u=sm 3 v) : u=v := by
  simp only [sm,Vec.mk.injEq] at h
  have hx : u.x=v.x := by omega
  have hy : u.y=v.y := by omega
  have hz : u.z=v.z := by omega
  rw [← show Vec.mk u.x u.y u.z = u from rfl,hx,hy,hz]

lemma forward_cross {v u w z : Vec} (d : Fin 3) (h : act (tr3 d.val) v=sm 3 w)
    (g : act (tr3 d.val) u=sm 3 z) :
    act (tr3 d.val) (cross v u)=sm 3 (cross w z) := by
  have k : sm 3 (act (tr3 d.val) (cross v u)) =
      cross (act (tr3 d.val) v) (act (tr3 d.val) u) := by
    fin_cases d <;> norm_num [sm,act,dot,cross,tr3] <;> constructor <;> try constructor
    all_goals ring
  apply cancel3
  rw [k,h,g]
  simp only [cross,sm];congr 1 <;> ring

def gen (v u b : Vec) := lin b ⟨v,u,cross v u⟩

lemma forward_gen {v u w z : Vec} (d : Fin 3) (b : Vec)
    (h : act (tr3 d.val) v=sm 3 w) (g : act (tr3 d.val) u=sm 3 z) :
    act (tr3 d.val) (gen v u b)=sm 3 (gen w z b) := by
  have eq (R : Mat) (x y s : Vec) : act R (lin b ⟨x,y,s⟩) =
      lin b ⟨act R x,act R y,act R s⟩ := by
    simp only [act,lin,add,sm,dot]; congr 1 <;> ring
  unfold gen
  rw [eq,forward_cross d h g,h,g]
  simp only [lin,sm,add];congr 1 <;> ring

def unit3 (v : Vec) := (v.x-v.y+v.z)%3≠0

lemma unit3.forward {v : Vec} (h : unit3 v) (d : Fin 3) :
    unit3 (act (tr3 d.val) v) := by
  unfold unit3 at *
  fin_cases d <;> norm_num [act,dot,tr3] <;> omega

lemma unit3.div {v w : Vec} {a : ℤ} (h : unit3 v) (e : sm a v=sm 3 w) : 3 ∣ a := by
  have p : Prime (3:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hv : ¬ 3 ∣ v.x-v.y+v.z := by unfold unit3 at h;omega
  apply (p.dvd_or_dvd (b:=v.x-v.y+v.z) _).resolve_right hv
  simp only [sm,Vec.mk.injEq] at e
  rw [mul_add,mul_sub,e.1,e.2.1,e.2.2]
  exact dvd_add (dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)) (dvd_mul_right _ _)

def Carries (P : Vec → Vec → Prop) := ∀ v u, P v u →
  ∃ (d : Fin 3) (w z : Vec), P w z ∧ act (tr3 d.val) v=sm 3 w ∧ act (tr3 d.val) u=sm 3 z

theorem divPower {P : Vec → Vec → Prop} (Hp : Carries P) (b : Vec)
    (k : ℕ) {v u : Vec} (H : P v u) {s : Vec} (hs : unit3 s)
    {a : ℤ} (e : sm a s=gen v u b) : (3:ℤ)^k ∣ a := by
  induction k generalizing v u s a with
  | zero => simp
  | succ k ih =>
    obtain ⟨d,w,z,K,r,h⟩ := Hp v u H
    have eq := forward_gen d b r h
    rw [← e,act_sm] at eq
    have ht := hs.forward d
    obtain ⟨c,rfl⟩ := ht.div eq
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih K ht (cancel3 (by
      rwa [show sm 3 (sm c (act (tr3 d.val) s))=sm (3*c) (act (tr3 d.val) s) by
        simp only [sm,mul_assoc]])))
end Fan

namespace Fan

theorem parallel {P : Vec → Vec → Prop} (Hp : Carries P)
    {v u : Vec} (H : P v u) {r : Vec} (hr : dot u r=1) :
    v=sm (dot v r) u := by
  let w := cross v u
  let b := Vec.mk (cross u w).x (cross w v).x w.x
  have e : sm (N w) ⟨1,0,0⟩=gen v u b := by
    simp only [w,b,N,gen,cross,dot,sm,lin,add]
    congr 1 <;> ring
  have hd := divPower Hp b (N w).natAbs H (show unit3 ⟨1,0,0⟩ by unfold unit3;decide) e
  have h : N w=0 := by
    by_contra ne
    have he := Nat.le_of_dvd (Int.natAbs_pos.mpr ne) (Int.natAbs_dvd_natAbs.mpr hd)
    rw [Int.natAbs_pow] at he
    exact (Nat.not_le_of_gt (lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_left (by decide : 2 ≤ (3:ℤ).natAbs) (N w).natAbs))) he
  simp only [N,dot] at h
  have hx : w.x=0 := by nlinarith [sq_nonneg w.y,sq_nonneg w.z]
  have hy : w.y=0 := by nlinarith [sq_nonneg w.x,sq_nonneg w.z]
  have hz : w.z=0 := by nlinarith [sq_nonneg w.x,sq_nonneg w.y]
  simp only [w,cross] at hx hy hz
  have eq : sm (dot u r) v=sm (dot v r) u := by
    simp only [dot,sm]
    congr 1
    · linear_combination r.y*hz-r.z*hy
    · linear_combination r.z*hx-r.x*hz
    · linear_combination r.x*hy-r.y*hx
  rw [hr,show sm 1 v=v by simp [sm]] at eq
  exact eq

end Fan

namespace Fan

def liftRows (R : Mat) (K : List Mat) := R :: K.map (fun S => comp S R)

lemma Fails.lift {L : List Mat} {v w : Vec} {R : Mat} (h : Fails L w)
    (hw : Bad w) (he : act R v=sm 3 w) : Fails (liftRows R L) v := by
  intro S hs
  rw [liftRows,List.mem_cons,List.mem_map] at hs
  rcases hs with rfl|⟨B,hb,rfl⟩
  · rw [he]
    exact hw.scale (by decide)
  · rw [act_comp,he,act_sm]
    exact (h B hb).scale (by decide)

lemma Fails.join {L K : List Mat} {v : Vec} (a : Fails L v) (b : Fails K v) :
    Fails (L++K) v := by
  intro T h
  exact (List.mem_append.mp h).elim (a T) (b T)

def paths (A : Atlas) (q : ℕ) (d e : ℕ) : List Mat :=
  if h : d<3 then
    let i := A.next q ⟨d,h⟩
    pair A q ++ liftRows (tr3 d)
      (if g : e<3 then
        pair A i ++ liftRows (tr3 e) (pair A (A.next i ⟨e,g⟩))
      else pair A i)
  else pair A q

structure Joint (A : Atlas) (m t : ℤ) (v : Vec) (q : ℕ) (d e : Fin 3) : Prop where
  fr : Fr m t v
  tag : At A q v
  valid : ∃ w z, Fr m t w ∧ Fr m t z ∧
    act (tr3 d.val) v=sm 3 w ∧ act (tr3 e.val) w=sm 3 z

def Accept (A : Atlas) (q d e : ℕ) := ∃ v, Bad v ∧ Fails (paths A q d e) v

lemma Joint.accept {A : Atlas} {m t : ℤ} {v : Vec} {q : ℕ} {d e : Fin 3}
    (J : Joint A m t v q d e) (H : Sound A) (no : AllBad m t) :
    Accept A q 3 3 ∧ Accept A q d.val 3 ∧ Accept A q d.val e.val := by
  rcases J with ⟨fv,a,w,z,fw,fz,h,g⟩
  have b := a.go H d h
  have c := b.go H e g
  have x := a.block H no fv
  have y := b.block H no fw
  have r := c.block H no fz
  refine ⟨⟨v,no v fv,x⟩,⟨v,no v fv,?_⟩,⟨v,no v fv,?_⟩⟩
  · rw [paths,dif_pos d.isLt]
    exact x.join (y.lift (no w fw) h)
  · simp only [paths,dif_pos d.isLt,dif_pos e.isLt]
    exact x.join ((y.join (r.lift (no z fz) g)).lift (no w fw) h)

def Removed (A : Atlas) (q d e : ℕ) := ¬Accept A q d e
theorem removed {A : Atlas} {q d e : ℕ} {C : Cover}
    (h : Covers (paths A q d e) C) : Removed A q d e := by
  rintro ⟨v,b,f⟩
  exact eliminates h b f

end Fan
namespace Fan

def Banned (A : Atlas) (rs : List (ℕ × ℕ × ℕ)) :=
  ∀ r ∈ rs, Removed A r.1 r.2.1 r.2.2

lemma Banned.extend {A : Atlas} {rs : List (ℕ × ℕ × ℕ)} {q d e : ℕ}
    (h : Removed A q d e) (g : Banned A rs) : Banned A ((q,d,e)::rs) := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl|hr
  · exact h
  · exact g _ hr

end Fan

namespace Fan

structure Mark where
  r : ℕ
  axis : Vec
  coeff : Vec

def Mark.OK (M : Mark) :=
  dot M.axis M.coeff=1 ∧ (N M.axis=2 ∨ N M.axis=17 ∨ N M.axis=227)

instance (M : Mark) : Decidable M.OK := by unfold Mark.OK;infer_instance

def Test (A : Atlas) (rs : List (ℕ × ℕ × ℕ)) (lab : ℕ → Fin 3 → Mark)
    (q : ℕ) (d e : Fin 3) :=
  let q' := A.next q d
  let q'' := A.next q' e
  let B := lab q d
  let C := lab q' e
  B.r ≤ C.r →
  (q,3,3) ∉ rs → (q',3,3) ∉ rs → (q'',3,3) ∉ rs →
  (q,d.val,3) ∉ rs → (q',e.val,3) ∉ rs → (q,d.val,e.val) ∉ rs →
  B.r=C.r ∧ B.OK ∧ act (tr3 d.val) B.axis=sm 3 C.axis

set_option synthInstance.maxSize 2048 in
instance (A : Atlas) (rs : List (ℕ × ℕ × ℕ)) (lab : ℕ → Fin 3 → Mark)
    (q : ℕ) (d e : Fin 3) : Decidable (Test A rs lab q d e) := by
  unfold Test
  dsimp only
  infer_instance

end Fan

namespace Fan

structure Move (A : Atlas) (m t : ℤ) (K : Vec → Prop) (q : ℕ) (d : Fin 3) (v : Vec) : Prop where
  f : Fr m t v
  keep : K v
  tag : At A q v
  first : ∃ w, Fr m t w ∧ act (tr3 d.val) v=sm 3 w

def Stable (K : Vec → Prop) :=
  ∀ (v w : Vec) (d : Fin 3), K v → act (tr3 d.val) v=sm 3 w → K w

structure Checked (A : Atlas) (rs : List (ℕ × ℕ × ℕ)) (lab : ℕ → Fin 3 → Mark) : Prop where
  sound : Sound A
  banned : Banned A rs
  check : ∀ q : Fin A.size, ∀ d e : Fin 3, Test A rs lab q.val d e

variable {A : Atlas} {rs : List (ℕ × ℕ × ℕ)} {lab : ℕ → Fin 3 → Mark}
         {m t : ℤ} {K : Vec → Prop}

lemma Checked.traverse (V : Checked A rs lab) (ht : t%3≠0) (no : AllBad m t)
    (st : Stable K) {q : ℕ} {d : Fin 3} {v : Vec} (g : Move A m t K q d v)
    (least : ∀ {i j s}, Move A m t K i j s → (lab q d).r ≤ (lab i j).r) :
    (lab q d).OK ∧ ∃ (w : Vec) (e : Fin 3),
      Move A m t K (A.next q d) e w ∧ (lab q d).r=(lab (A.next q d) e).r ∧
      act (tr3 d.val) v=sm 3 w ∧ act (tr3 d.val) (lab q d).axis=sm 3 (lab (A.next q d) e).axis := by
  obtain ⟨w,fw,hw⟩ := g.first
  obtain ⟨e,z,fz,hz⟩ := step ht fw
  have tw := g.tag.go V.sound d hw
  have tz := tw.go V.sound e hz
  have h : Move A m t K (A.next q d) e w := ⟨fw,st v w d g.keep hw,tw,z,fz,hz⟩
  have j : Joint A m t v q d e := ⟨g.f,g.tag,w,z,fw,fz,hw,hz⟩
  obtain ⟨a,b,c⟩ := j.accept V.sound no
  have ok {x y z : ℕ} (ha : Accept A x y z) : (x,y,z) ∉ rs :=
    fun hh => V.banned (x,y,z) hh ha
  have u : Accept A (A.next q d) 3 3 := ⟨w,no w fw,tw.block V.sound no fw⟩
  have l : Accept A (A.next (A.next q d) e) 3 3 := ⟨z,no z fz,tz.block V.sound no fz⟩
  have r : Accept A (A.next q d) e.val 3 := by
    refine ⟨w,no w fw,?_⟩
    rw [paths,dif_pos e.isLt]
    exact (tw.block V.sound no fw).join ((tz.block V.sound no fz).lift (no z fz) hz)
  have H := V.check ⟨q,g.tag.1⟩ d e (least h) (ok a) (ok u) (ok l) (ok b) (ok r) (ok c)
  exact ⟨H.2.1,w,e,h,H.1,hw,H.2.2⟩

theorem Checked.trapped (V : Checked A rs lab) (ht : t%3≠0) (no : AllBad m t)
    (st : Stable K) {q : ℕ} {v : Vec} (s : At A q v) (f : Fr m t v) (i : K v) :
    ∃ (x : ℤ) (u : Vec), (N u=2 ∨ N u=17 ∨ N u=227) ∧ Fr m t (sm x u) ∧ K (sm x u) := by
  classical
  obtain ⟨d,w,fw,h⟩ := step ht f
  let possible (r : ℕ) := ∃ q d v, Move A m t K q d v ∧ (lab q d).r=r
  have ex : ∃ r, possible r := ⟨_,q,d,v,⟨f,i,s,w,fw,h⟩,rfl⟩
  let n := Nat.find ex
  have walk {p j y} (g : Move A m t K p j y) (hn : (lab p j).r=n) :=
    V.traverse ht no st g (by
      intro a b c H
      rw [hn]
      exact Nat.find_min' ex (show possible (lab a b).r from ⟨a,b,c,H,rfl⟩))
  let P (y u : Vec) := ∃ p j, Move A m t K p j y ∧ (lab p j).r=n ∧ (lab p j).axis=u
  have go : Carries P := by
    rintro y _ ⟨p,j,g,hn,rfl⟩
    obtain ⟨_,z,e,k,he,hy,hz⟩ := walk g hn
    exact ⟨j,z,_,⟨_,_,k,he.symm.trans hn,rfl⟩,hy,hz⟩
  obtain ⟨p,j,y,g,hn⟩ := Nat.find_spec ex
  have ok := (walk g hn).1
  have eq := parallel go (show P y (lab p j).axis from ⟨_,_,g,hn,rfl⟩) ok.1
  refine ⟨dot y (lab p j).coeff,_,ok.2,?_⟩
  rw [← eq]
  exact ⟨g.f,g.keep⟩

end Fan

namespace Fan

theorem skip {a : ℤ} (ha : a%3≠0) : Stable (fun v => ¬Dvd a v) := by
  intro v w d h g i
  have e : act (transpose (tr3 d.val)) w=sm 3 v := by
    apply cancel3
    rw [← act_sm,← g,← act_comp]
    have q : comp (transpose (tr3 d.val)) (tr3 d.val)=diag 9 := by fin_cases d <;> decide
    rw [q]
    simp only [act,diag,dot,sm];congr 1 <;> ring
  have l := dvd_act (transpose (tr3 d.val)) i
  rw [e] at l
  have r : Along a (sm 3 v) ⟨0,0,0⟩ := ⟨0,by simpa [sub,sm] using l⟩
  exact h ((r.of_three ha).dvd ⟨dvd_zero _,dvd_zero _,dvd_zero _⟩)

theorem all_bad {n : ℕ} {t : ℤ} (hn : n%16=10) (ht : Shift t) (fail : ¬Cone n t) :
    AllBad (6*(n:ℤ)-t^2) t := by
  intro v f
  have h := f.a3
  have j := f.b3
  have k := f.e3
  have g : t%3≠0 := by rcases ht with rfl|rfl|rfl <;> decide
  exact ⟨fun s => fail (cone_of_angle (by omega) ht f s),by omega,by omega,by omega,by omega,by omega⟩

lemma norm227 {n : ℕ} {t x : ℤ} {u : Vec} (hn : n%16=10) (ht : Shift t)
    (f : Fr (6*(n:ℤ)-t^2) t (sm x u)) (ok : N u=2 ∨ N u=17 ∨ N u=227) :
    6*(n:ℤ)-t^2=227*x^2 := by
  have eq : 6*(n:ℤ)-t^2=N u*x^2 := by
    rw [← f.norm]
    simp only [sm,N,dot];ring
  have a : N u=227 := by
    have r : (6*(n:ℤ)-t^2)%32=27 ∨ (6*(n:ℤ)-t^2)%32=24 ∨
        (6*(n:ℤ)-t^2)%32=12 := by rcases ht with rfl|rfl|rfl <;> norm_num <;> omega
    have forbid : ∀ a b : Fin 32, (a.val=2 ∨ a.val=17) →
        let m := ((a.val:ℤ)*b.val^2)%32
        m≠27 ∧ m≠24 ∧ m≠12 := by decide +kernel
    by_contra h
    have i : N u=2 ∨ N u=17 := by omega
    let A : Fin 32 := ⟨(N u).toNat,by omega⟩
    let B : Fin 32 := ⟨(x%32).toNat,by omega⟩
    have p := forbid A B (by unfold A;dsimp;omega)
    have e : (A.val:ℤ)=N u := by unfold A;dsimp;omega
    have s : (B.val:ℤ)=x%32 := by unfold B;dsimp;omega
    dsimp only at p
    rw [e,s] at p
    have b : (N u*(x%32)^2)%32=(6*(n:ℤ)-t^2)%32 := by
      rw [eq];simp only [sq,Int.mul_emod,Int.emod_emod]
    rw [b] at p;omega
  rwa [a] at eq

end Fan

namespace Eleven
lemma alternate227 {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) :
    ∃ x y z : ℤ, x^2+y^2+z^2=227*(p:ℤ)^2 ∧ ¬ (p:ℤ) ∣ x := by
  obtain ⟨a,b,c,d,eq,nd⟩ := qpick hp ho
  let X (s : ℤ) := diag a b c d*s + 2*(b*c-a*d) + 30*(b*d+a*c)
  let Y (s : ℤ) := 2*(b*c+a*d)*s + diag a c b d + 30*(c*d-a*b)
  let Z (s : ℤ) := 2*(b*d-a*c)*s + 2*(c*d+a*b) + 15*diag a d b c
  have hh (s : ℤ) : X s ^ 2 + Y s ^ 2 + Z s ^ 2 = (s^2+226)*(p:ℤ)^2 := by
    rw [← eq]
    simp only [X,Y,Z,diag]; ring
  by_contra! no
  have h1 := no (X 1) (Y 1) (Z 1) (by rw [hh]; norm_num)
  have h2 := no (X (-1)) (Y (-1)) (Z (-1)) (by rw [hh]; norm_num)
  have hd : (p:ℤ) ∣ 2*diag a b c d := by
    rw [show 2*diag a b c d=X 1-X (-1) by unfold X; ring]
    exact dvd_sub h1 h2
  have e := ((iPrime hp).dvd_or_dvd hd).resolve_right nd
  have le := Nat.le_of_dvd (by decide : 0<2) (show p ∣ 2 by exact_mod_cast e)
  have := hp.two_le
  omega
end Eleven

namespace Fan

lemma other227 {m t a : ℤ} (hm : m%3=2) (ht : t%3≠0) (h : m=227*a^2)
    (ha : 0<a) (h4 : ¬4 ∣ a) (big : 2<a) :
    ∃ v, Fr m t v ∧ ¬Dvd a v := by
  have ex : ∃ d : ℕ, (d:ℤ) ∣ a ∧ ¬2 ∣ d ∧ d≠1 := by
    by_cases even : 2 ∣ a
    · exact ⟨a.toNat/2,⟨2,by omega⟩,by omega,by omega⟩
    · exact ⟨a.toNat,⟨1,by omega⟩,by omega,by omega⟩
  obtain ⟨d,hd,ho,h1⟩ := ex
  obtain ⟨p,hp,hdp⟩ := Nat.exists_prime_and_dvd h1
  have div : (p:ℤ) ∣ a := dvd_trans (by exact_mod_cast hdp) hd
  obtain ⟨r,hr⟩ := div
  have h0 : r≠0 := by rintro rfl;rw [mul_zero] at hr;omega
  obtain ⟨x,y,z,hn,hx⟩ := Eleven.alternate227 hp (by rintro rfl;exact ho hdp)
  have he : (x*r)^2+(y*r)^2+(z*r)^2=m := by
    rw [h,hr];linear_combination r^2*hn
  obtain ⟨u,v,w,g,hg⟩ := orient hm ht he
  refine ⟨⟨u,v,w⟩,g,?_⟩
  rintro ⟨q,b,c⟩
  obtain ⟨j,hj⟩ := hg a q b c
  apply hx
  refine ⟨j,mul_right_cancel₀ h0 ?_⟩
  rw [hj,hr];ring

theorem Checked.cone {A : Atlas} {rs : List (ℕ × ℕ × ℕ)} {lab : ℕ → Fin 3 → Mark}
    (V : Checked A rs lab) {n : ℕ} {t : ℤ} (three : Three)
    (hn : n%16=10) (ht : Shift t)
    (start : ∀ v, Fr (6*(n:ℤ)-t^2) t v → ∃ q, At A q v) : Cone n t := by
  by_contra fail
  let m := 6*(n:ℤ)-t^2
  have hm : m%3=2 := by unfold m;rcases ht with rfl|rfl|rfl <;> norm_num <;> omega
  have ht3 : t%3≠0 := by rcases ht with rfl|rfl|rfl <;> decide
  have no := all_bad hn ht fail
  obtain ⟨i,j,k,f⟩ := existence three hn ht
  obtain ⟨q,hq⟩ := start ⟨i,j,k⟩ f
  obtain ⟨x,u,ok,g,_⟩ := V.trapped (K:=fun _ => True) ht3 no
    (fun _ _ _ _ _ => trivial) hq f trivial
  let a := |x|
  have e : m=227*a^2 := by unfold a;rw [sq_abs];exact norm227 hn ht g ok
  have na : 0≤a := abs_nonneg _
  have ha : a%3≠0 := by have := sq_three a;omega
  have h4 : ¬4 ∣ a := by
    rintro ⟨r,hr⟩
    have h16 : 16 ∣ m := ⟨227*r^2,by rw [e,hr];ring⟩
    unfold m at h16
    rcases ht with rfl|rfl|rfl <;> norm_num at h16 <;> omega
  have big : 2<a := by
    by_contra small
    have h : a=1 ∨ a=2 := by omega
    have hnt : n=154 ∧ t=4 := by
      unfold m at e
      rcases ht with rfl|rfl|rfl <;> rcases h with h|h <;> rw [h] at e <;> norm_num at e <;> omega
    apply fail
    rw [hnt.1,hnt.2]
    exact cone_of_rep ⟨2,5,5,10,by decide,by decide,by decide⟩
  obtain ⟨v,fv,nv⟩ := other227 hm ht3 e (by omega) h4 big
  obtain ⟨p,hp⟩ := start v fv
  obtain ⟨y,w,ow,fw,nw⟩ := V.trapped ht3 no (skip ha) hp fv nv
  have ey : m=227*y^2 := norm227 hn ht fw ow
  have eq : a^2=y^2 := by omega
  apply nw
  have d : a ∣ y := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with l|l <;> rw [l] <;> simp
  exact ⟨dvd_mul_of_dvd_left d _,dvd_mul_of_dvd_left d _,dvd_mul_of_dvd_left d _⟩

end Fan

namespace Fan.P11
def R1 : Mat := ⟨⟨9,2,6⟩,⟨2,9,-6⟩,⟨6,-6,-7⟩⟩
def R2 : Mat := ⟨⟨9,2,-6⟩,⟨2,9,6⟩,⟨-6,6,-7⟩⟩
def R3 : Mat := ⟨⟨6,2,9⟩,⟨-7,-6,6⟩,⟨-6,9,2⟩⟩
def R4 : Mat := ⟨⟨6,2,-9⟩,⟨-7,-6,-6⟩,⟨6,-9,2⟩⟩
def R5 : Mat := ⟨⟨6,-7,6⟩,⟨2,-6,-9⟩,⟨-9,-6,2⟩⟩
def R6 : Mat := ⟨⟨6,-7,-6⟩,⟨2,-6,9⟩,⟨9,6,2⟩⟩
def R7 : Mat := ⟨⟨2,6,9⟩,⟨-6,-7,6⟩,⟨-9,6,-2⟩⟩
def R8 : Mat := ⟨⟨2,6,-9⟩,⟨-6,-7,-6⟩,⟨9,-6,-2⟩⟩
def R9 : Mat := ⟨⟨2,-9,6⟩,⟨-9,2,6⟩,⟨6,6,7⟩⟩
def R10 : Mat := ⟨⟨2,-9,-6⟩,⟨-9,2,-6⟩,⟨-6,-6,7⟩⟩
def R11 : Mat := ⟨⟨-6,2,9⟩,⟨-7,6,-6⟩,⟨6,9,2⟩⟩
def R12 : Mat := ⟨⟨-6,2,-9⟩,⟨-7,6,6⟩,⟨-6,-9,2⟩⟩
def keys : List Entry := [
⟨⟨-2,9,0⟩,R1,R2,(fun i => if i.val=0 then 0 else if i.val=1 then 37 else 45),(fun i => if i.val=0 then 3 else if i.val=1 then 8 else 1)⟩,
⟨⟨2,-15,2⟩,R1,R3,(fun i => if i.val=0 then 10 else if i.val=1 then 50 else 4),(fun i => if i.val=0 then 5 else if i.val=1 then 9 else 9)⟩,
⟨⟨-10,39,2⟩,R1,R4,(fun i => if i.val=0 then 6 else if i.val=1 then 64 else 49),(fun i => if i.val=0 then 9 else if i.val=1 then 9 else 2)⟩,
⟨⟨18,-6,-25⟩,R1,R5,(fun i => if i.val=0 then 5 else if i.val=1 then 20 else 31),(fun i => if i.val=0 then 3 else if i.val=1 then 9 else 8)⟩,
⟨⟨2,6,-5⟩,R1,R6,(fun i => if i.val=0 then 8 else if i.val=1 then 65 else 46),(fun i => if i.val=0 then 10 else if i.val=1 then 8 else 7)⟩,
⟨⟨-18,-69,50⟩,R1,R7,(fun i => if i.val=0 then 1 else if i.val=1 then 44 else 47),(fun i => if i.val=0 then 4 else if i.val=1 then 6 else 6)⟩,
⟨⟨-54,93,50⟩,R1,R8,(fun i => if i.val=0 then 4 else if i.val=1 then 10 else 50),(fun i => if i.val=0 then 5 else if i.val=1 then 4 else 5)⟩,
⟨⟨66,-42,-85⟩,R1,R9,(fun i => if i.val=0 then 3 else if i.val=1 then 62 else 23),(fun i => if i.val=0 then 6 else if i.val=1 then 6 else 6)⟩,
⟨⟨42,66,-85⟩,R1,R10,(fun i => if i.val=0 then 9 else if i.val=1 then 59 else 48),(fun i => if i.val=0 then 7 else if i.val=1 then 9 else 8)⟩,
⟨⟨2,-39,10⟩,R1,R11,(fun i => if i.val=0 then 2 else if i.val=1 then 55 else 14),(fun i => if i.val=0 then 3 else if i.val=1 then 4 else 1)⟩,
⟨⟨-2,3,2⟩,R1,R12,(fun i => if i.val=0 then 7 else if i.val=1 then 29 else 38),(fun i => if i.val=0 then 7 else if i.val=1 then 7 else 9)⟩,
⟨⟨10,-39,2⟩,R2,R3,(fun i => if i.val=0 then 20 else if i.val=1 then 31 else 5),(fun i => if i.val=0 then 3 else if i.val=1 then 10 else 1)⟩,
⟨⟨-2,15,2⟩,R2,R4,(fun i => if i.val=0 then 16 else if i.val=1 then 35 else 54),(fun i => if i.val=0 then 5 else if i.val=1 then 6 else 2)⟩,
⟨⟨-2,-6,-5⟩,R2,R5,(fun i => if i.val=0 then 15 else if i.val=1 then 12 else 32),(fun i => if i.val=0 then 4 else if i.val=1 then 1 else 1)⟩,
⟨⟨-18,6,-25⟩,R2,R6,(fun i => if i.val=0 then 18 else if i.val=1 then 36 else 51),(fun i => if i.val=0 then 7 else if i.val=1 then 4 else 10)⟩,
⟨⟨54,-93,50⟩,R2,R7,(fun i => if i.val=0 then 11 else if i.val=1 then 30 else 52),(fun i => if i.val=0 then 1 else if i.val=1 then 4 else 1)⟩,
⟨⟨18,69,50⟩,R2,R8,(fun i => if i.val=0 then 14 else if i.val=1 then 2 else 55),(fun i => if i.val=0 then 3 else if i.val=1 then 9 else 1)⟩,
⟨⟨-42,-66,-85⟩,R2,R9,(fun i => if i.val=0 then 13 else if i.val=1 then 34 else 24),(fun i => if i.val=0 then 2 else if i.val=1 then 4 else 6)⟩,
⟨⟨-66,42,-85⟩,R2,R10,(fun i => if i.val=0 then 19 else if i.val=1 then 33 else 53),(fun i => if i.val=0 then 6 else if i.val=1 then 6 else 6)⟩,
⟨⟨2,-3,2⟩,R2,R11,(fun i => if i.val=0 then 12 else if i.val=1 then 32 else 15),(fun i => if i.val=0 then 4 else if i.val=1 then 4 else 5)⟩,
⟨⟨-2,39,10⟩,R2,R12,(fun i => if i.val=0 then 17 else if i.val=1 then 21 else 39),(fun i => if i.val=0 then 6 else if i.val=1 then 7 else 9)⟩,
⟨⟨-1,3,0⟩,R3,R4,(fun i => if i.val=0 then 59 else if i.val=1 then 48 else 9),(fun i => if i.val=0 then 8 else if i.val=1 then 1 else 5)⟩,
⟨⟨25,6,-18⟩,R3,R5,(fun i => if i.val=0 then 55 else if i.val=1 then 14 else 2),(fun i => if i.val=0 then 10 else if i.val=1 then 8 else 2)⟩,
⟨⟨17,30,-18⟩,R3,R6,(fun i => if i.val=0 then 64 else if i.val=1 then 49 else 6),(fun i => if i.val=0 then 5 else if i.val=1 then 6 else 5)⟩,
⟨⟨-9,-9,8⟩,R3,R7,(fun i => if i.val=0 then 29 else if i.val=1 then 38 else 7),(fun i => if i.val=0 then 7 else if i.val=1 then 9 else 7)⟩,
⟨⟨-9,9,4⟩,R3,R8,(fun i => if i.val=0 then 50 else if i.val=1 then 4 else 10),(fun i => if i.val=0 then 9 else if i.val=1 then 9 else 5)⟩,
⟨⟨93,-18,-58⟩,R3,R9,(fun i => if i.val=0 then 44 else if i.val=1 then 47 else 1),(fun i => if i.val=0 then 5 else if i.val=1 then 5 else 7)⟩,
⟨⟨69,54,-58⟩,R3,R10,(fun i => if i.val=0 then 65 else if i.val=1 then 46 else 8),(fun i => if i.val=0 then 4 else if i.val=1 then 9 else 5)⟩,
⟨⟨0,-9,2⟩,R3,R11,(fun i => if i.val=0 then 37 else if i.val=1 then 45 else 0),(fun i => if i.val=0 then 8 else if i.val=1 then 1 else 3)⟩,
⟨⟨-3,0,2⟩,R3,R12,(fun i => if i.val=0 then 62 else if i.val=1 then 23 else 3),(fun i => if i.val=0 then 5 else if i.val=1 then 5 else 5)⟩,
⟨⟨-17,-30,-18⟩,R4,R5,(fun i => if i.val=0 then 51 else if i.val=1 then 18 else 36),(fun i => if i.val=0 then 10 else if i.val=1 then 7 else 4)⟩,
⟨⟨-25,-6,-18⟩,R4,R6,(fun i => if i.val=0 then 57 else if i.val=1 then 63 else 58),(fun i => if i.val=0 then 2 else if i.val=1 then 8 else 10)⟩,
⟨⟨9,-9,4⟩,R4,R7,(fun i => if i.val=0 then 25 else if i.val=1 then 42 else 61),(fun i => if i.val=0 then 8 else if i.val=1 then 1 else 10)⟩,
⟨⟨9,9,8⟩,R4,R8,(fun i => if i.val=0 then 46 else if i.val=1 then 8 else 65),(fun i => if i.val=0 then 6 else if i.val=1 then 7 else 10)⟩,
⟨⟨-69,-54,-58⟩,R4,R9,(fun i => if i.val=0 then 40 else if i.val=1 then 60 else 28),(fun i => if i.val=0 then 1 else if i.val=1 then 3 else 3)⟩,
⟨⟨-93,18,-58⟩,R4,R10,(fun i => if i.val=0 then 58 else if i.val=1 then 57 else 63),(fun i => if i.val=0 then 10 else if i.val=1 then 2 else 8)⟩,
⟨⟨3,0,2⟩,R4,R11,(fun i => if i.val=0 then 33 else if i.val=1 then 53 else 19),(fun i => if i.val=0 then 6 else if i.val=1 then 6 else 6)⟩,
⟨⟨0,9,2⟩,R4,R12,(fun i => if i.val=0 then 56 else if i.val=1 then 27 else 43),(fun i => if i.val=0 then 10 else if i.val=1 then 3 else 7)⟩,
⟨⟨7,6,0⟩,R5,R6,(fun i => if i.val=0 then 53 else if i.val=1 then 19 else 33),(fun i => if i.val=0 then 10 else if i.val=1 then 10 else 10)⟩,
⟨⟨-99,-42,50⟩,R5,R7,(fun i => if i.val=0 then 24 else if i.val=1 then 13 else 34),(fun i => if i.val=0 then 7 else if i.val=1 then 6 else 1)⟩,
⟨⟨27,66,50⟩,R5,R8,(fun i => if i.val=0 then 45 else if i.val=1 then 0 else 37),(fun i => if i.val=0 then 8 else if i.val=1 then 2 else 9)⟩,
⟨⟨3,-6,-10⟩,R5,R9,(fun i => if i.val=0 then 39 else if i.val=1 then 17 else 21),(fun i => if i.val=0 then 1 else if i.val=1 then 8 else 2)⟩,
⟨⟨12,6,-5⟩,R5,R10,(fun i => if i.val=0 then 54 else if i.val=1 then 16 else 35),(fun i => if i.val=0 then 5 else if i.val=1 then 7 else 4)⟩,
⟨⟨-5,-6,-2⟩,R5,R11,(fun i => if i.val=0 then 32 else if i.val=1 then 15 else 12),(fun i => if i.val=0 then 1 else if i.val=1 then 4 else 1)⟩,
⟨⟨17,6,-10⟩,R5,R12,(fun i => if i.val=0 then 52 else if i.val=1 then 11 else 30),(fun i => if i.val=0 then 10 else if i.val=1 then 10 else 7)⟩,
⟨⟨-27,-66,50⟩,R6,R7,(fun i => if i.val=0 then 27 else if i.val=1 then 43 else 56),(fun i => if i.val=0 then 9 else if i.val=1 then 10 else 8)⟩,
⟨⟨99,42,50⟩,R6,R8,(fun i => if i.val=0 then 48 else if i.val=1 then 9 else 59),(fun i => if i.val=0 then 9 else if i.val=1 then 1 else 6)⟩,
⟨⟨-12,-6,-5⟩,R6,R9,(fun i => if i.val=0 then 42 else if i.val=1 then 61 else 25),(fun i => if i.val=0 then 8 else if i.val=1 then 3 else 9)⟩,
⟨⟨-3,6,-10⟩,R6,R10,(fun i => if i.val=0 then 63 else if i.val=1 then 58 else 57),(fun i => if i.val=0 then 5 else if i.val=1 then 9 else 4)⟩,
⟨⟨-17,-6,-10⟩,R6,R11,(fun i => if i.val=0 then 35 else if i.val=1 then 54 else 16),(fun i => if i.val=0 then 4 else if i.val=1 then 5 else 7)⟩,
⟨⟨5,6,-2⟩,R6,R12,(fun i => if i.val=0 then 60 else if i.val=1 then 28 else 40),(fun i => if i.val=0 then 6 else if i.val=1 then 6 else 2)⟩,
⟨⟨-3,1,0⟩,R7,R8,(fun i => if i.val=0 then 23 else if i.val=1 then 3 else 62),(fun i => if i.val=0 then 9 else if i.val=1 then 9 else 9)⟩,
⟨⟨39,2,-10⟩,R7,R9,(fun i => if i.val=0 then 22 else if i.val=1 then 41 else 26),(fun i => if i.val=0 then 10 else if i.val=1 then 5 else 10)⟩,
⟨⟨3,2,-2⟩,R7,R10,(fun i => if i.val=0 then 28 else if i.val=1 then 40 else 60),(fun i => if i.val=0 then 2 else if i.val=1 then 8 else 2)⟩,
⟨⟨9,-18,10⟩,R7,R11,(fun i => if i.val=0 then 21 else if i.val=1 then 39 else 17),(fun i => if i.val=0 then 3 else if i.val=1 then 7 else 1)⟩,
⟨⟨-18,-9,10⟩,R7,R12,(fun i => if i.val=0 then 26 else if i.val=1 then 22 else 41),(fun i => if i.val=0 then 2 else if i.val=1 then 2 else 1)⟩,
⟨⟨-3,-2,-2⟩,R8,R9,(fun i => if i.val=0 then 38 else if i.val=1 then 7 else 29),(fun i => if i.val=0 then 9 else if i.val=1 then 7 else 7)⟩,
⟨⟨-39,-2,-10⟩,R8,R10,(fun i => if i.val=0 then 49 else if i.val=1 then 6 else 64),(fun i => if i.val=0 then 2 else if i.val=1 then 9 else 9)⟩,
⟨⟨18,9,10⟩,R8,R11,(fun i => if i.val=0 then 31 else if i.val=1 then 5 else 20),(fun i => if i.val=0 then 2 else if i.val=1 then 9 else 5)⟩,
⟨⟨-9,18,10⟩,R8,R12,(fun i => if i.val=0 then 47 else if i.val=1 then 1 else 44),(fun i => if i.val=0 then 4 else if i.val=1 then 10 else 4)⟩,
⟨⟨9,2,0⟩,R9,R10,(fun i => if i.val=0 then 43 else if i.val=1 then 56 else 27),(fun i => if i.val=0 then 4 else if i.val=1 then 1 else 8)⟩,
⟨⟨-93,-54,-50⟩,R9,R11,(fun i => if i.val=0 then 30 else if i.val=1 then 52 else 11),(fun i => if i.val=0 then 4 else if i.val=1 then 1 else 1)⟩,
⟨⟨69,-18,-50⟩,R9,R12,(fun i => if i.val=0 then 41 else if i.val=1 then 26 else 22),(fun i => if i.val=0 then 4 else if i.val=1 then 8 else 8)⟩,
⟨⟨-69,18,-50⟩,R10,R11,(fun i => if i.val=0 then 36 else if i.val=1 then 51 else 18),(fun i => if i.val=0 then 4 else if i.val=1 then 10 else 7)⟩,
⟨⟨93,54,-50⟩,R10,R12,(fun i => if i.val=0 then 61 else if i.val=1 then 25 else 42),(fun i => if i.val=0 then 8 else if i.val=1 then 2 else 3)⟩,
⟨⟨-1,-3,0⟩,R11,R12,(fun i => if i.val=0 then 34 else if i.val=1 then 24 else 13),(fun i => if i.val=0 then 6 else if i.val=1 then 9 else 3)⟩]
def atlas : Atlas := ⟨11,66,fun q => keys.getD q ⟨⟨-2,9,0⟩,R1,R2,(fun i => if i.val=0 then 0 else if i.val=1 then 37 else 45),(fun i => if i.val=0 then 3 else if i.val=1 then 8 else 1)⟩⟩


set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
theorem verified : Sound atlas := by
  refine ⟨by decide,by decide,?_⟩
  decide +kernel
def word : ℕ := 0x589000003050000000004260000062200000006080200000000020302c703e400a80000000007a90000000000000085000004690342000001a6000000000821026506890000000000000000000000000722014604c3000007e403c2000001e100ca000002e907c7000000000000004a0743000005e1054a000006e8016100000000044401c80000000000000000000000000063036706640000000006a7000001250286000007040000000002a10025000000000527076506c6060400000000018600000000032500000642000000000569000004060000078605a9000003a401060000000002250487000005020000054900000000004906e5074601620000000005e200000000000004210587000000000624030a00000000000100000448000001c5000000000066000003630000066803e8080400a50000000000000000020607a702c300000281000000000000070806a3000000000000012a02a2034400000000000001a1008a0000000000000467082206c1002a0608000000000000000005230181076a00000000026a0000068700000000072400000141000004c6000000000567032a000000000401064400000000078100c90000000007e802e703c407c30000000001e20000000005a7022a0000048303a800000101050400000000000000000264000007260685000001470000000004c90000070100000124000000000287000006aa000002a303040000000000000626058500000000000004270007000002e5000001e307ca07e100c8000003c600000000052a0000002407640000000006c7018700000601000002090000080602ca0000000003e107a5000000a20000000006e2000005e3016300480548000007490000000006460000000000000407032400000000000005650787000001a70000046500000000034600000084000008230000000004410000006901c20000036a0000000006610107048a05a50000000000000000050603a10224000000890348000000000000000000000000046301a208240741054701640000000000000000004705e406ea0000000006c200000029052606050182000007690000000000000000062800000309042200000583000000000002000000000728026900000000014206830000000004c1000000000061044500000000036601ca00000000066500000000040200000648056300000329000000000782000003e500000808020100aa07a3000002c60000000003c800c707c6000000000000000007e501e402e3000006a602820000000000000000000000000129070502a403a50000000005a30102022905080000000004860000000006090763000000230188000006c805220000000000640000000000000449036200000000000001c7066907c2000001e503ca0000000002e100c6000007e9000000000000046100830000000001a8034a000000000825062a042800000000000000000000000003030581000804080561000000000000000000000000064a0323078800000000012306a200000000070902880000000002a50165000005e507440000000006e70546000000460000072a00000000000002630148000000000000068104c4000000a702c20000080a07a1000003e902040000000000000223000003a905a1050a048200000108000000000000020703e2000007aa0801000002c900a400000000068a00000000000001430268000000000000072104c700450000054506e400000000074705e600000166000000000000028307020000000006a901280000000002a603280641000000000000000000000000056a04030783058a030800000000000000000000000004230621000300000000034101a3000000000088046a00000000082607e2000000c502ea0000000003c101e6000007c9000001c400000000000003690442000000000000006706620000052906c3000001830028000007680602000000000000010300000489050105aa03a2000002280000000007060122000000000000000000000000028906a502a702e801e707e6000000000000000007c500c403c30000000002c5000007a800a1020a0803000003e600000000000000000322000005680643000004090000000007890000000001c10365000000000446006a000000000666000000000688014900000000026207230000000004ca000000000588000004290302000006230000000000090000076200000189060605250022000006c90000000006e105e70044000000000000000001670544074a000001a9046800000000000000000000000003430082082704850000000005030222010905a80000000003a60000000000000361000001c900620000044a00000000066a0000008700000345000000000466000001a4000008280566000000000000032704040000000000000645078400000742000005430043016805e8000006e90000000000a9000007a603ea0000000002c10805000002020000060a0000018406c40000000007670027000005210000000003c5000000c307ea07c101e8000002e60000000004240000000000000586062500000000000003070004000006a1000002840000000001270000070a000002a8000000000144000006860725000002670000000004c2022703aa0505000000000000000005a604810104000001e90000000007c803c702e407e30000000000c20000000000000647040a000000000321056400000000078a0000014a0000072700000000068400000261000004c50761018a052800000000000000000603002106ca00000464000000000000008101aa00000000000003470829012100000000000006a80703000000000000028a02a902c807a40205000000000000000000a6080703e3000000000368000000650000000001c600000443000006630000000003010627000000000584042a00000000000a05e9000000000169074506e60042000000000542000000000507010a000003a304880000022105a40000000000000405000005620000000006490000032600000785018500000000060706c5076605240000000000260000000000000707000002850126000006a40000000002aa0364006800000000000000000000000001c3044706670000016a06e30000054105ea00000748004100000000000007c402e2000000c101ea000003c907e700000000014507290000000000000000000000000682026604c80000000001a50000034904620000008600000000082a07a20000000000a303e702c40208000000000809000000000629000004250000000003060000058200000005050900000484022600000000010503a7000005a200000385000004e502460000000000e505c6000004a600000000038a00ea000005c104ea0000024104a100000000024705c70384000000000000000004a704e400e4000004e9000000000389024200e904a20000000005c20000000000e3000004e3038304a805c8000002480000000000000243000005c304a3038804e8000000e80000000005c90000000004a900e2024903820000000004e2000000e704e704a40000000000000000038705c402440000000004aa024a000004e105ca000000e103810000000004a5000005c500e600000000024504e600000386000000000000000000000000000000000000000000000000
end Fan.P11

namespace Fan.P11

def Split (m : ℤ) := m%11=2 ∨ m%11=6 ∨ m%11=7 ∨ m%11=8 ∨ m%11=10

instance (m : ℤ) : Decidable (Split m) := by unfold Split;infer_instance

def code (x y z : ℕ) := (word >>> (16*((x*11+y)*11+z))) % 65536

def tagged (x y z : ℕ) :=
  let i := code x y z
  let w : Vec := ⟨x,y,z⟩
  Split (N w) →
    i/32 < atlas.size ∧ Dvd 11 (sub w (sm (i%32:ℕ) (atlas.key (i/32)).dir))

instance (x y z : ℕ) : Decidable (tagged x y z) := by
  unfold tagged
  dsimp only
  infer_instance

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem tags : ∀ x y z : Fin 11, tagged x.val y.val z.val := by decide +kernel

theorem initial {v : Vec} {m t : ℤ} (sp : Split m) (f : Fr m t v) :
    ∃ q : ℕ, At atlas q v := by
  let r (a : ℤ) : Fin 11 := ⟨(a%11).toNat,by omega⟩
  let w : Vec := ⟨(r v.x).val,(r v.y).val,(r v.z).val⟩
  have modr (a : ℤ) : ((r a).val:ℤ)=a%11 := by unfold r;dsimp;omega
  have hr : N w%11=m%11 := by
    have h : N v=m := by rw [← f.norm];simp only [N,dot];ring
    rw [← h]
    simp only [w,N,dot,modr]
    simp only [Int.add_emod,Int.mul_emod,Int.emod_emod]
  have hs : Split (N w) := by unfold Split;rw [hr];exact sp
  have H := tags (r v.x) (r v.y) (r v.z) hs
  refine ⟨_,H.1,?_⟩
  have g : Along 11 v w := by
    refine ⟨1,?_⟩
    simp only [Dvd,sub,sm,one_mul,w,modr]
    omega
  exact g.trans ⟨_,H.2⟩
end Fan.P11
namespace Fan
namespace P11

def cv0 : Cover := ⟨(.split 6 (.split 8 (.stop 704 1 7684 4165) (.split 9 (.split 7 (.stop 0 65 68 0) (.stop 0 323 453 0)) (.stop 128 1602 30919 128))) (.stop 576 1473 6274 25987)),
(.split 5 (.stop 64 1345 1350 64) (.split 6 (.split 9 (.stop 960 193 130 7685) (.stop 576 322 15433 576)) (.stop 576 321 898 7685))),
(.split 3 (.stop 0 129 514 3) (.stop 512 4097 11202 63301)),
(.split 0 (.stop 128 1729 450 131) (.stop 512 4097 11203 63300)),
(.split 6 (.stop 0 961 514 387) (.stop 896 2945 37955 6980)),
(.split 5 (.stop 0 641 0 641) (.stop 704 1409 25283 13316)),
(.split 9 (.stop 0 769 322 196) (.stop 256 707 14021 11910)),
(.split 7 (.stop 0 385 898 771) (.stop 192 1 2051 2757))⟩
theorem ban0 : Removed atlas 1 3 3 := removed (C:=cv0) (by decide +kernel)
def cv1 : Cover := ⟨(.split 5 (.split 7 (.stop 704 1 4164 7685) (.split 9 (.split 8 (.stop 0 65 68 0) (.stop 0 323 453 0)) (.stop 129 1603 30920 129))) (.stop 576 1473 25986 6275)),
(.split 5 (.split 9 (.stop 1728 961 11906 2051) (.stop 0 966 585 0)) (.stop 256 1 642 3463)),
(.split 3 (.stop 0 129 514 3) (.stop 512 4097 11202 63301)),
(.split 0 (.stop 128 1729 450 131) (.stop 512 4097 11203 63300)),
(.split 9 (.stop 0 769 322 196) (.stop 128 194 5573 6278)),
(.split 7 (.stop 0 513 770 3) (.stop 3200 1537 21058 26692)),
(.split 5 (.stop 0 961 514 387) (.stop 896 2945 37955 6980)),
(.split 6 (.stop 0 641 0 641) (.stop 704 1409 25283 13316))⟩
theorem ban1 : Removed atlas 2 3 3 := removed (C:=cv1) (by decide +kernel)
def cv2 : Cover := ⟨(.split 5 (.stop 0 129 515 196) (.split 12 (.split 11 (.stop 0 65 324 0) (.stop 128 257 1858 324)) (.stop 512 1 1093 1863))),
(.split 14 (.stop 192 321 1090 192) (.split 20 (.stop 192 1153 258 835) (.stop 2304 4737 3458 171016))),
(.split 3 (.stop 0 129 514 3) (.stop 512 4097 11202 63301)),
(.split 0 (.stop 128 1729 450 131) (.stop 512 4097 11203 63300)),
(.split 7 (.stop 0 1025 1474 707) (.stop 0 257 1346 2757)),
(.split 7 (.stop 0 705 1154 387) (.stop 896 3329 35138 18245)),
(.split 5 (.stop 0 769 1282 771) (.stop 576 3073 10499 36549)),
(.split 5 (.stop 0 129 642 131) (.stop 128 257 5698 68))⟩
theorem ban2 : Removed atlas 3 1 3 := removed (C:=cv2) (by decide +kernel)
def cv3 : Cover := ⟨(.split 6 (.stop 0 129 3 708) (.split 18 (.stop 3392 1409 6786 15429) (.stop 3584 1 185796 37957))),
(.split 14 (.stop 192 321 1090 192) (.split 7 (.stop 320 1346 4167 320) (.stop 129 322 1220 129))),
(.split 3 (.stop 0 129 514 3) (.stop 512 4097 11202 63301)),
(.split 0 (.stop 128 1729 450 131) (.stop 512 4097 11203 63300)),
(.split 6 (.stop 0 769 1282 771) (.stop 576 3073 10499 36549)),
(.split 6 (.stop 0 129 642 131) (.stop 128 257 5698 68)),
(.split 8 (.stop 0 1025 1474 707) (.stop 0 257 1346 2757)),
(.split 8 (.stop 0 705 1154 387) (.stop 896 3329 35138 18245))⟩
theorem ban3 : Removed atlas 4 1 3 := removed (C:=cv3) (by decide +kernel)
def cv4 : Cover := ⟨(.split 5 (.split 7 (.stop 704 1 7682 4163) (.split 9 (.split 8 (.stop 0 65 68 0) (.stop 0 323 453 0)) (.stop 129 1603 30921 129))) (.stop 0 513 4162 11205)),
(.split 5 (.split 9 (.stop 896 385 642 6277) (.stop 0 967 586 0)) (.stop 3392 769 8387 33030)),
(.split 3 (.stop 0 129 514 3) (.stop 512 4097 11202 63301)),
(.split 0 (.stop 128 1729 450 131) (.stop 512 4097 11203 63300)),
(.split 6 (.stop 0 641 0 641) (.stop 704 1409 25283 13316)),
(.split 5 (.stop 0 961 514 387) (.stop 896 2945 37955 6980)),
(.split 7 (.stop 0 513 770 3) (.stop 3200 1537 21058 26692)),
(.split 9 (.stop 0 769 322 196) (.stop 128 194 5573 6278))⟩
theorem ban4 : Removed atlas 5 3 3 := removed (C:=cv4) (by decide +kernel)
def cv5 : Cover := ⟨(.split 6 (.split 8 (.stop 704 1 4162 7683) (.split 9 (.split 7 (.stop 0 65 68 0) (.stop 0 323 453 0)) (.stop 128 1602 30922 128))) (.stop 0 513 4163 11204)),
(.split 5 (.stop 192 1345 4162 192) (.split 6 (.split 9 (.stop 960 193 130 7686) (.stop 576 322 15432 576)) (.stop 3584 1985 2946 30916))),
(.split 3 (.stop 0 129 514 3) (.stop 512 4097 11202 63301)),
(.split 0 (.stop 128 1729 450 131) (.stop 512 4097 11203 63300)),
(.split 7 (.stop 0 385 898 771) (.stop 192 1 2051 2757)),
(.split 9 (.stop 0 769 322 196) (.stop 256 707 14021 11910)),
(.split 5 (.stop 0 641 0 641) (.stop 704 1409 25283 13316)),
(.split 6 (.stop 0 961 514 387) (.stop 896 2945 37955 6980))⟩
theorem ban5 : Removed atlas 6 3 3 := removed (C:=cv5) (by decide +kernel)
def cv6 : Cover := ⟨(.split 8 (.stop 0 1 706 131) (.split 11 (.split 12 (.stop 0 65 327 0) (.stop 128 257 1858 324)) (.stop 512 1 1860 1094))),
(.split 14 (.stop 64 321 326 64) (.split 23 (.stop 192 257 514 1476) (.stop 2432 5377 3460 183687))),
(.split 3 (.stop 0 129 514 3) (.stop 512 4097 11202 63301)),
(.split 0 (.stop 128 1729 450 131) (.stop 512 4097 11203 63300)),
(.split 8 (.stop 0 129 642 131) (.stop 128 257 5698 68)),
(.split 5 (.stop 0 641 0 641) (.stop 1856 1153 25283 3460)),
(.split 6 (.stop 0 705 1154 387) (.stop 896 3329 35138 18245)),
(.split 6 (.stop 0 1025 1474 707) (.stop 0 257 1346 2757))⟩
theorem ban6 : Removed atlas 9 2 3 := removed (C:=cv6) (by decide +kernel)
def cv7 : Cover := ⟨(.split 7 (.stop 0 513 194 131) (.split 15 (.stop 3392 1409 6786 15428) (.stop 3584 1 37958 185799))),
(.split 14 (.stop 64 321 326 64) (.split 6 (.stop 320 1347 4166 320) (.stop 129 1219 325 129))),
(.split 3 (.stop 0 129 514 3) (.stop 512 4097 11202 63301)),
(.split 0 (.stop 128 1729 450 131) (.stop 512 4097 11203 63300)),
(.split 5 (.stop 0 705 1154 387) (.stop 896 3329 35138 18245)),
(.split 5 (.stop 0 1025 1474 707) (.stop 0 257 1346 2757)),
(.split 7 (.stop 0 129 642 131) (.stop 128 257 5698 68)),
(.split 6 (.stop 0 641 0 641) (.stop 1856 1153 25283 3460))⟩
theorem ban7 : Removed atlas 10 2 3 := removed (C:=cv7) (by decide +kernel)
def cv8 : Cover := ⟨(.split 6 (.split 8 (.stop 704 1 7684 4165) (.split 9 (.split 7 (.stop 0 65 68 0) (.stop 0 323 453 0)) (.stop 128 1602 30919 128))) (.stop 576 1473 6274 25987)),
(.split 5 (.stop 64 1345 1350 64) (.split 6 (.split 9 (.stop 960 193 130 7685) (.stop 576 322 15433 576)) (.stop 576 321 898 7685))),
(.split 1 (.stop 128 1729 450 131) (.stop 512 4097 11203 63300)),
(.split 2 (.stop 0 129 514 3) (.stop 512 4097 11202 63301)),
(.split 6 (.stop 0 961 514 387) (.stop 896 2945 37955 6980)),
(.split 5 (.stop 0 641 0 641) (.stop 704 1409 25283 13316)),
(.split 9 (.stop 0 769 322 196) (.stop 256 707 14021 11910)),
(.split 7 (.stop 0 385 898 771) (.stop 192 1 2051 2757))⟩
theorem ban8 : Removed atlas 11 3 3 := removed (C:=cv8) (by decide +kernel)
def cv9 : Cover := ⟨(.split 5 (.split 7 (.stop 704 1 4164 7685) (.split 9 (.split 8 (.stop 0 65 68 0) (.stop 0 323 453 0)) (.stop 129 1603 30920 129))) (.stop 576 1473 25986 6275)),
(.split 5 (.split 9 (.stop 1728 961 11906 2051) (.stop 0 966 585 0)) (.stop 256 1 642 3463)),
(.split 1 (.stop 128 1729 450 131) (.stop 512 4097 11203 63300)),
(.split 2 (.stop 0 129 514 3) (.stop 512 4097 11202 63301)),
(.split 9 (.stop 0 769 322 196) (.stop 128 194 5573 6278)),
(.split 7 (.stop 0 513 770 3) (.stop 3200 1537 21058 26692)),
(.split 5 (.stop 0 961 514 387) (.stop 896 2945 37955 6980)),
(.split 6 (.stop 0 641 0 641) (.stop 704 1409 25283 13316))⟩
theorem ban9 : Removed atlas 12 3 3 := removed (C:=cv9) (by decide +kernel)
def cv10 : Cover := ⟨(.split 5 (.stop 0 129 515 196) (.split 20 (.split 12 (.stop 9088 385 2243 32007) (.stop 11776 33153 5954 3396)) (.stop 30656 1153 27395 2002117))),
(.split 14 (.stop 64 321 326 64) (.split 8 (.stop 704 1346 12614 704) (.stop 896 5121 13315 10501))),
(.split 1 (.stop 128 1729 450 131) (.stop 512 4097 11203 63300)),
(.split 2 (.stop 0 129 514 3) (.stop 512 4097 11202 63301)),
(.split 7 (.stop 0 1025 1474 707) (.stop 0 257 1346 2757)),
(.split 7 (.stop 0 705 1154 387) (.stop 896 3329 35138 18245)),
(.split 5 (.stop 0 769 1282 771) (.stop 576 3073 10499 36549)),
(.split 5 (.stop 0 129 642 131) (.stop 128 257 5698 68))⟩
theorem ban10 : Removed atlas 13 2 3 := removed (C:=cv10) (by decide +kernel)
def cv11 : Cover := ⟨(.split 6 (.stop 0 129 3 708) (.split 18 (.split 15 (.stop 24448 75905 12610 2076036) (.stop 20096 449 9091 985542)) (.stop 7424 29441 92867 418118))),
(.split 14 (.stop 64 321 326 64) (.split 5 (.stop 832 641 2438 3657) (.stop 896 4353 3459 14725))),
(.split 1 (.stop 128 1729 450 131) (.stop 512 4097 11203 63300)),
(.split 2 (.stop 0 129 514 3) (.stop 512 4097 11202 63301)),
(.split 6 (.stop 0 769 1282 771) (.stop 576 3073 10499 36549)),
(.split 6 (.stop 0 129 642 131) (.stop 128 257 5698 68)),
(.split 8 (.stop 0 1025 1474 707) (.stop 0 257 1346 2757)),
(.split 8 (.stop 0 705 1154 387) (.stop 896 3329 35138 18245))⟩
theorem ban11 : Removed atlas 14 2 3 := removed (C:=cv11) (by decide +kernel)
def cv12 : Cover := ⟨(.split 5 (.split 7 (.stop 704 1 7682 4163) (.split 9 (.split 8 (.stop 0 65 68 0) (.stop 0 323 453 0)) (.stop 129 1603 30921 129))) (.stop 0 513 4162 11205)),
(.split 5 (.split 9 (.stop 896 385 642 6277) (.stop 0 967 586 0)) (.stop 3392 769 8387 33030)),
(.split 1 (.stop 128 1729 450 131) (.stop 512 4097 11203 63300)),
(.split 2 (.stop 0 129 514 3) (.stop 512 4097 11202 63301)),
(.split 6 (.stop 0 641 0 641) (.stop 704 1409 25283 13316)),
(.split 5 (.stop 0 961 514 387) (.stop 896 2945 37955 6980)),
(.split 7 (.stop 0 513 770 3) (.stop 3200 1537 21058 26692)),
(.split 9 (.stop 0 769 322 196) (.stop 128 194 5573 6278))⟩
theorem ban12 : Removed atlas 15 3 3 := removed (C:=cv12) (by decide +kernel)
def cv13 : Cover := ⟨(.split 6 (.split 8 (.stop 704 1 4162 7683) (.split 9 (.split 7 (.stop 0 65 68 0) (.stop 0 323 453 0)) (.stop 128 1602 30922 128))) (.stop 0 513 4163 11204)),
(.split 5 (.stop 192 1345 4162 192) (.split 6 (.split 9 (.stop 960 193 130 7686) (.stop 576 322 15432 576)) (.stop 3584 1985 2946 30916))),
(.split 1 (.stop 128 1729 450 131) (.stop 512 4097 11203 63300)),
(.split 2 (.stop 0 129 514 3) (.stop 512 4097 11202 63301)),
(.split 7 (.stop 0 385 898 771) (.stop 192 1 2051 2757)),
(.split 9 (.stop 0 769 322 196) (.stop 256 707 14021 11910)),
(.split 5 (.stop 0 641 0 641) (.stop 704 1409 25283 13316)),
(.split 6 (.stop 0 961 514 387) (.stop 896 2945 37955 6980))⟩
theorem ban13 : Removed atlas 16 3 3 := removed (C:=cv13) (by decide +kernel)
def cv14 : Cover := ⟨(.split 12 (.split 15 (.split 11 (.stop 0 66 323 0) (.stop 64 321 2 131)) (.stop 4992 385 18242 304069)) (.stop 512 1 1091 1861)),
(.split 14 (.stop 192 321 1090 192) (.split 19 (.stop 192 3009 1027 14343) (.stop 0 258 644 3462))),
(.split 1 (.stop 128 1729 450 131) (.stop 512 4097 11203 63300)),
(.split 2 (.stop 0 129 514 3) (.stop 512 4097 11202 63301)),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 6 (.stop 0 1281 1346 195) (.split 19 (.split 7 (.stop 14912 9089 13379 470916) (.stop 13760 321 7682 23173)) (.stop 448 23297 5058 69636))),
(.split 8 (.stop 0 1537 1474 195) (.stop 0 257 1346 2756)),
(.split 6 (.stop 0 1537 1474 195) (.stop 0 257 1346 2756))⟩
theorem ban14 : Removed atlas 17 1 3 := removed (C:=cv14) (by decide +kernel)
def cv15 : Cover := ⟨(.split 11 (.split 15 (.split 12 (.stop 0 66 326 0) (.stop 64 321 2 131)) (.stop 4992 385 18242 304068)) (.stop 512 1 1858 1092)),
(.split 14 (.stop 64 321 326 64) (.split 19 (.stop 960 129 3907 20102) (.stop 0 258 3461 647))),
(.split 1 (.stop 128 1729 450 131) (.stop 512 4097 11203 63300)),
(.split 2 (.stop 0 129 514 3) (.stop 512 4097 11202 63301)),
(.split 7 (.stop 0 1537 1474 195) (.stop 0 257 1346 2756)),
(.split 5 (.stop 0 1537 1474 195) (.stop 0 257 1346 2756)),
(.split 6 (.stop 0 1473 642 131) (.split 0 (.stop 7680 4545 66 7683) (.stop 896 449 16837 17542))),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
theorem ban15 : Removed atlas 18 2 3 := removed (C:=cv15) (by decide +kernel)
def cv16 : Cover := ⟨(.split 8 (.stop 0 1 706 131) (.split 15 (.split 11 (.stop 9088 385 2243 32004) (.stop 11776 33153 5954 3396)) (.stop 30656 1153 27395 2002118))),
(.split 14 (.stop 192 321 1090 192) (.split 5 (.stop 704 1347 12615 704) (.stop 896 5121 10498 13316))),
(.split 1 (.stop 128 1729 450 131) (.stop 512 4097 11203 63300)),
(.split 2 (.stop 0 129 514 3) (.stop 512 4097 11202 63301)),
(.split 8 (.stop 0 129 642 131) (.stop 128 257 5698 68)),
(.split 5 (.stop 0 641 0 641) (.stop 1856 1153 25283 3460)),
(.split 6 (.stop 0 705 1154 387) (.stop 896 3329 35138 18245)),
(.split 6 (.stop 0 1025 1474 707) (.stop 0 257 1346 2757))⟩
theorem ban16 : Removed atlas 19 1 3 := removed (C:=cv16) (by decide +kernel)
def cv17 : Cover := ⟨(.split 7 (.stop 0 513 194 131) (.split 23 (.split 20 (.stop 24448 75905 12610 2076039) (.stop 20096 449 9091 985543)) (.stop 7424 29441 92867 418117))),
(.split 14 (.stop 192 321 1090 192) (.split 8 (.stop 0 129 453 906) (.stop 896 4353 14722 3460))),
(.split 1 (.stop 128 1729 450 131) (.stop 512 4097 11203 63300)),
(.split 2 (.stop 0 129 514 3) (.stop 512 4097 11202 63301)),
(.split 5 (.stop 0 705 1154 387) (.stop 896 3329 35138 18245)),
(.split 5 (.stop 0 1025 1474 707) (.stop 0 257 1346 2757)),
(.split 7 (.stop 0 129 642 131) (.stop 128 257 5698 68)),
(.split 6 (.stop 0 641 0 641) (.stop 1856 1153 25283 3460))⟩
theorem ban17 : Removed atlas 20 1 3 := removed (C:=cv17) (by decide +kernel)
def cv18 : Cover := ⟨(.split 1 (.split 3 (.stop 704 1 7684 4165) (.split 8 (.stop 15424 5377 1538 22211) (.stop 7296 1601 7682 61893))) (.stop 576 1473 6274 25987)),
(.split 0 (.stop 64 1345 1350 64) (.split 9 (.stop 2752 769 66 16131) (.stop 0 967 586 0))),
(.split 1 (.stop 128 1921 258 1283) (.split 19 (.stop 192 1089 2 7684) (.stop 2048 257 1218 92871))),
(.split 5 (.stop 128 1921 258 1283) (.split 18 (.stop 64 1025 9155 18692) (.stop 0 257 3458 37253))),
(.split 1 (.stop 0 961 514 387) (.stop 896 2945 37955 6980)),
(.split 0 (.stop 0 641 0 641) (.stop 704 1409 25283 13316)),
(.split 4 (.stop 0 769 322 196) (.stop 256 707 14021 11910)),
(.split 2 (.stop 0 385 898 771) (.stop 192 1 2051 2757))⟩
theorem ban18 : Removed atlas 21 1 3 := removed (C:=cv18) (by decide +kernel)
def cv19 : Cover := ⟨(.split 1 (.split 3 (.stop 704 1 7684 4165) (.split 8 (.stop 15424 5377 1538 22211) (.stop 7296 1601 7682 61893))) (.stop 576 1473 6274 25987)),
(.split 0 (.stop 64 1345 1350 64) (.split 9 (.stop 2752 769 66 16131) (.stop 0 967 586 0))),
(.split 1 (.stop 128 1921 258 1283) (.split 20 (.stop 704 2241 258 9092) (.stop 13376 7745 3459 463877))),
(.split 5 (.stop 128 1921 258 1283) (.split 15 (.stop 2752 24385 2434 273796) (.stop 512 4097 223812 190021))),
(.split 1 (.stop 0 961 514 387) (.stop 896 2945 37955 6980)),
(.split 0 (.stop 0 641 0 641) (.stop 704 1409 25283 13316)),
(.split 4 (.stop 0 769 322 196) (.stop 256 707 14021 11910)),
(.split 2 (.stop 0 385 898 771) (.stop 192 1 2051 2757))⟩
theorem ban19 : Removed atlas 21 2 3 := removed (C:=cv19) (by decide +kernel)
def cv20 : Cover := ⟨(.split 1 (.split 3 (.stop 704 1 7684 4165) (.split 4 (.split 2 (.stop 0 65 68 0) (.stop 0 323 453 0)) (.stop 128 1602 30919 128))) (.stop 576 1473 6274 25987)),
(.split 0 (.stop 64 1345 1350 64) (.split 8 (.stop 192 1347 4164 192) (.stop 705 578 15172 705))),
(.split 9 (.stop 0 962 324 0) (.stop 256 2049 1219 30916)),
(.split 6 (.split 7 (.split 9 (.stop 0 65 66 0) (.stop 256 2049 1219 30918)) (.stop 704 257 11907 14020)) (.stop 256 705 2051 11908)),
(.split 1 (.stop 0 961 514 387) (.stop 896 2945 37955 6980)),
(.split 0 (.stop 0 641 0 641) (.stop 704 1409 25283 13316)),
(.split 4 (.stop 0 769 322 196) (.stop 256 707 14021 11910)),
(.split 2 (.stop 0 385 898 771) (.stop 192 1 2051 2757))⟩
theorem ban20 : Removed atlas 22 3 3 := removed (C:=cv20) (by decide +kernel)
def cv21 : Cover := ⟨(.split 1 (.split 3 (.stop 704 1 7684 4165) (.split 4 (.split 2 (.stop 0 65 68 0) (.stop 0 323 453 0)) (.stop 128 1602 30919 128))) (.stop 576 1473 6274 25987)),
(.split 0 (.stop 64 1345 1350 64) (.split 9 (.stop 6976 6657 1026 50628) (.stop 0 583 970 0))),
(.split 1 (.stop 128 1921 258 1283) (.split 8 (.stop 8384 20673 1410 190724) (.stop 704 257 11908 14021))),
(.split 9 (.stop 0 962 324 0) (.stop 2048 257 1218 30916)),
(.split 1 (.stop 0 961 514 387) (.stop 896 2945 37955 6980)),
(.split 0 (.stop 0 641 0 641) (.stop 704 1409 25283 13316)),
(.split 4 (.stop 0 769 322 196) (.stop 256 707 14021 11910)),
(.split 2 (.stop 0 385 898 771) (.stop 192 1 2051 2757))⟩
theorem ban21 : Removed atlas 23 3 3 := removed (C:=cv21) (by decide +kernel)
def cv22 : Cover := ⟨(.split 1 (.split 3 (.stop 704 1 7684 4165) (.split 8 (.stop 15424 1409 5506 12227) (.stop 1024 1 1026 3))) (.stop 576 1473 6274 25987)),
(.split 0 (.stop 64 1345 1350 64) (.split 5 (.stop 192 1347 4164 192) (.stop 1792 385 1794 387))),
(.split 1 (.stop 128 1921 258 1283) (.split 15 (.stop 4160 7425 450 165380) (.stop 65984 46337 82306 1731780))),
(.split 6 (.stop 0 193 450 387) (.split 23 (.stop 320 3201 59139 24644) (.stop 8576 33281 297730 2523780))),
(.split 1 (.stop 0 961 514 387) (.stop 896 2945 37955 6980)),
(.split 0 (.stop 0 641 0 641) (.stop 704 1409 25283 13316)),
(.split 4 (.stop 0 769 322 196) (.stop 256 707 14021 11910)),
(.split 2 (.stop 0 385 898 771) (.stop 192 1 2051 2757))⟩
theorem ban22 : Removed atlas 25 1 3 := removed (C:=cv22) (by decide +kernel)
def cv23 : Cover := ⟨(.split 1 (.split 3 (.stop 704 1 7684 4165) (.split 8 (.stop 15424 1409 5506 12227) (.stop 1024 1 1026 3))) (.stop 576 1473 6274 25987)),
(.split 0 (.stop 64 1345 1350 64) (.split 5 (.stop 192 1347 4164 192) (.stop 1792 385 1794 387))),
(.split 1 (.stop 128 1921 258 1283) (.split 20 (.stop 320 3201 24643 59140) (.stop 8576 33281 297730 2523781))),
(.split 6 (.stop 0 193 450 387) (.split 15 (.stop 8384 60993 9474 528643) (.stop 512 4097 223812 190021))),
(.split 1 (.stop 0 961 514 387) (.stop 896 2945 37955 6980)),
(.split 0 (.stop 0 641 0 641) (.stop 704 1409 25283 13316)),
(.split 4 (.stop 0 769 322 196) (.stop 256 707 14021 11910)),
(.split 2 (.stop 0 385 898 771) (.stop 192 1 2051 2757))⟩
theorem ban23 : Removed atlas 25 2 3 := removed (C:=cv23) (by decide +kernel)
def cv24 : Cover := ⟨(.split 1 (.split 3 (.stop 704 1 7684 4165) (.split 4 (.split 2 (.stop 0 65 68 0) (.stop 0 323 453 0)) (.stop 128 1602 30919 128))) (.stop 576 1473 6274 25987)),
(.split 0 (.stop 64 1345 1350 64) (.split 19 (.split 4 (.stop 4544 193 1282 36229) (.stop 576 322 15433 576)) (.stop 256 2049 1219 92873))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 1 (.stop 0 961 514 387) (.stop 896 2945 37955 6980)),
(.split 0 (.stop 0 641 0 641) (.stop 704 1409 25283 13316)),
(.split 4 (.stop 0 769 322 196) (.stop 256 707 14021 11910)),
(.split 2 (.stop 0 385 898 771) (.stop 192 1 2051 2757))⟩
theorem ban24 : Removed atlas 26 0 3 := removed (C:=cv24) (by decide +kernel)
def cv25 : Cover := ⟨(.split 1 (.split 3 (.stop 704 1 7684 4165) (.split 11 (.stop 128 67 454 128) (.stop 10496 33025 12226 5700))) (.stop 576 1473 6274 25987)),
(.split 0 (.stop 64 1345 1350 64) (.split 14 (.stop 192 323 1092 192) (.stop 896 2049 578 708))),
(.split 1 (.stop 128 1921 258 1283) (.split 19 (.stop 192 1089 2 7684) (.stop 2048 257 1218 92871))),
(.split 23 (.stop 128 5761 642 4739) (.stop 1 4931 2245 1)),
(.split 1 (.stop 0 961 514 387) (.stop 896 2945 37955 6980)),
(.split 0 (.stop 0 641 0 641) (.stop 704 1409 25283 13316)),
(.split 4 (.stop 0 769 322 196) (.stop 256 707 14021 11910)),
(.split 2 (.stop 0 385 898 771) (.stop 192 1 2051 2757))⟩
theorem ban25 : Removed atlas 26 1 3 := removed (C:=cv25) (by decide +kernel)
def cv26 : Cover := ⟨(.split 1 (.split 3 (.stop 704 1 7684 4165) (.split 4 (.split 2 (.stop 0 65 68 0) (.stop 0 323 453 0)) (.stop 128 1602 30919 128))) (.stop 576 1473 6274 25987)),
(.split 0 (.stop 64 1345 1350 64) (.split 15 (.stop 64 1 2 2759) (.stop 320 1025 4162 18949))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 1 (.stop 0 961 514 387) (.stop 896 2945 37955 6980)),
(.split 0 (.stop 0 641 0 641) (.stop 704 1409 25283 13316)),
(.split 4 (.stop 0 769 322 196) (.stop 256 707 14021 11910)),
(.split 2 (.stop 0 385 898 771) (.stop 192 1 2051 2757))⟩
theorem ban26 : Removed atlas 27 0 3 := removed (C:=cv26) (by decide +kernel)
def cv27 : Cover := ⟨(.split 1 (.split 3 (.stop 704 1 7684 4165) (.split 4 (.split 2 (.stop 0 65 68 0) (.stop 0 323 453 0)) (.stop 128 1602 30919 128))) (.stop 576 1473 6274 25987)),
(.split 0 (.stop 64 1345 1350 64) (.split 1 (.split 4 (.stop 960 193 130 7685) (.stop 576 322 15433 576)) (.stop 576 321 898 7685))),
(.split 20 (.stop 0 705 1346 1539) (.stop 1 4930 2244 1)),
(.split 11 (.stop 128 385 258 707) (.split 15 (.stop 64 1 1026 707) (.stop 512 4097 223812 190021))),
(.split 1 (.stop 0 961 514 387) (.stop 896 2945 37955 6980)),
(.split 0 (.stop 0 641 0 641) (.stop 704 1409 25283 13316)),
(.split 4 (.stop 0 769 322 196) (.stop 256 707 14021 11910)),
(.split 2 (.stop 0 385 898 771) (.stop 192 1 2051 2757))⟩
theorem ban27 : Removed atlas 27 2 3 := removed (C:=cv27) (by decide +kernel)
def cv28 : Cover := ⟨(.split 1 (.split 3 (.stop 704 1 7684 4165) (.split 4 (.split 2 (.stop 0 65 68 0) (.stop 0 323 453 0)) (.stop 128 1602 30919 128))) (.stop 576 1473 6274 25987)),
(.split 0 (.stop 64 1345 1350 64) (.split 1 (.split 4 (.stop 960 193 130 7685) (.stop 576 322 15433 576)) (.stop 576 321 898 7685))),
(.split 1 (.stop 128 1921 258 1283) (.split 6 (.stop 1344 3713 130 39364) (.stop 704 257 14020 11909))),
(.split 9 (.stop 0 961 323 0) (.stop 896 257 2370 30917)),
(.split 1 (.stop 0 961 514 387) (.stop 896 2945 37955 6980)),
(.split 0 (.stop 0 641 0 641) (.stop 704 1409 25283 13316)),
(.split 4 (.stop 0 769 322 196) (.stop 256 707 14021 11910)),
(.split 2 (.stop 0 385 898 771) (.stop 192 1 2051 2757))⟩
theorem ban28 : Removed atlas 28 3 3 := removed (C:=cv28) (by decide +kernel)
def cv29 : Cover := ⟨(.split 1 (.split 3 (.stop 704 1 7684 4165) (.split 4 (.split 2 (.stop 0 65 68 0) (.stop 0 323 453 0)) (.stop 128 1602 30919 128))) (.stop 576 1473 6274 25987)),
(.split 0 (.stop 64 1345 1350 64) (.split 1 (.split 4 (.stop 960 193 130 7685) (.stop 576 322 15433 576)) (.stop 576 321 898 7685))),
(.split 9 (.stop 0 961 323 0) (.stop 256 897 2371 30917)),
(.split 8 (.split 5 (.split 9 (.stop 0 65 66 0) (.stop 640 193 2 15432)) (.stop 704 257 14019 11908)) (.stop 512 3713 49218 71748)),
(.split 1 (.stop 0 961 514 387) (.stop 896 2945 37955 6980)),
(.split 0 (.stop 0 641 0 641) (.stop 704 1409 25283 13316)),
(.split 4 (.stop 0 769 322 196) (.stop 256 707 14021 11910)),
(.split 2 (.stop 0 385 898 771) (.stop 192 1 2051 2757))⟩
theorem ban29 : Removed atlas 29 3 3 := removed (C:=cv29) (by decide +kernel)
def cv30 : Cover := ⟨(.split 0 (.split 2 (.stop 704 1 4164 7685) (.split 4 (.split 3 (.stop 0 65 68 0) (.stop 0 323 453 0)) (.stop 129 1603 30920 129))) (.stop 576 1473 25986 6275)),
(.split 0 (.split 4 (.stop 1728 961 11906 2051) (.stop 0 966 585 0)) (.stop 256 1 642 3463)),
(.split 9 (.stop 0 962 324 0) (.stop 256 2049 1219 30916)),
(.split 0 (.stop 128 1921 258 1283) (.split 7 (.stop 8384 20673 1410 190724) (.stop 704 257 11908 14021))),
(.split 4 (.stop 0 769 322 196) (.stop 128 194 5573 6278)),
(.split 2 (.stop 0 513 770 3) (.stop 3200 1537 21058 26692)),
(.split 0 (.stop 0 961 514 387) (.stop 896 2945 37955 6980)),
(.split 1 (.stop 0 641 0 641) (.stop 704 1409 25283 13316))⟩
theorem ban30 : Removed atlas 30 3 3 := removed (C:=cv30) (by decide +kernel)
def cv31 : Cover := ⟨(.split 0 (.split 2 (.stop 704 1 4164 7685) (.split 4 (.split 3 (.stop 0 65 68 0) (.stop 0 323 453 0)) (.stop 129 1603 30920 129))) (.stop 576 1473 25986 6275)),
(.split 0 (.split 4 (.stop 1728 961 11906 2051) (.stop 0 966 585 0)) (.stop 256 1 642 3463)),
(.split 5 (.split 8 (.split 9 (.stop 0 65 66 0) (.stop 2048 257 1218 30918)) (.stop 704 257 11907 14020)) (.stop 256 705 2051 11908)),
(.split 9 (.stop 0 962 324 0) (.stop 2048 257 1218 30916)),
(.split 4 (.stop 0 769 322 196) (.stop 128 194 5573 6278)),
(.split 2 (.stop 0 513 770 3) (.stop 3200 1537 21058 26692)),
(.split 0 (.stop 0 961 514 387) (.stop 896 2945 37955 6980)),
(.split 1 (.stop 0 641 0 641) (.stop 704 1409 25283 13316))⟩
theorem ban31 : Removed atlas 31 3 3 := removed (C:=cv31) (by decide +kernel)
def cv32 : Cover := ⟨(.split 0 (.split 2 (.stop 704 1 4164 7685) (.split 7 (.stop 15424 1409 5506 12227) (.stop 1024 1 1026 3))) (.stop 576 1473 25986 6275)),
(.split 19 (.split 0 (.stop 9152 1729 29698 43139) (.stop 256 1 643 3464)) (.stop 576 322 46408 576)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 4 (.stop 0 769 322 196) (.stop 128 194 5573 6278)),
(.split 2 (.stop 0 513 770 3) (.stop 3200 1537 21058 26692)),
(.split 0 (.stop 0 961 514 387) (.stop 896 2945 37955 6980)),
(.split 1 (.stop 0 641 0 641) (.stop 704 1409 25283 13316))⟩
theorem ban32 : Removed atlas 32 0 3 := removed (C:=cv32) (by decide +kernel)
def cv33 : Cover := ⟨(.split 0 (.split 2 (.stop 704 1 4164 7685) (.split 7 (.stop 15424 1409 5506 12227) (.stop 1024 1 1026 3))) (.stop 576 1473 25986 6275)),
(.split 0 (.split 4 (.stop 1728 961 11906 2051) (.stop 0 966 585 0)) (.stop 256 1 642 3463)),
(.split 5 (.stop 0 193 450 387) (.split 19 (.stop 192 1857 130 23171) (.stop 256 2049 1219 92871))),
(.split 0 (.stop 128 1921 258 1283) (.split 15 (.stop 64 769 8003 15748) (.stop 256 1153 11906 109061))),
(.split 4 (.stop 0 769 322 196) (.stop 128 194 5573 6278)),
(.split 2 (.stop 0 513 770 3) (.stop 3200 1537 21058 26692)),
(.split 0 (.stop 0 961 514 387) (.stop 896 2945 37955 6980)),
(.split 1 (.stop 0 641 0 641) (.stop 704 1409 25283 13316))⟩
theorem ban33 : Removed atlas 32 1 3 := removed (C:=cv33) (by decide +kernel)
def cv34 : Cover := ⟨(.split 0 (.split 2 (.stop 704 1 4164 7685) (.split 7 (.stop 15424 1409 5506 12227) (.stop 1024 1 1026 3))) (.stop 576 1473 25986 6275)),
(.split 0 (.split 4 (.stop 1728 961 11906 2051) (.stop 0 966 585 0)) (.stop 256 1 642 3463)),
(.split 5 (.stop 0 193 450 387) (.split 20 (.stop 64 1345 18243 64) (.stop 10304 1153 25666 22403))),
(.split 0 (.stop 128 1921 258 1283) (.split 24 (.stop 192 1857 130 23172) (.stop 896 257 2370 92870))),
(.split 4 (.stop 0 769 322 196) (.stop 128 194 5573 6278)),
(.split 2 (.stop 0 513 770 3) (.stop 3200 1537 21058 26692)),
(.split 0 (.stop 0 961 514 387) (.stop 896 2945 37955 6980)),
(.split 1 (.stop 0 641 0 641) (.stop 704 1409 25283 13316))⟩
theorem ban34 : Removed atlas 32 2 3 := removed (C:=cv34) (by decide +kernel)
def cv35 : Cover := ⟨(.split 0 (.split 2 (.stop 704 1 4164 7685) (.split 4 (.split 3 (.stop 0 65 68 0) (.stop 0 323 453 0)) (.stop 129 1603 30920 129))) (.stop 576 1473 25986 6275)),
(.split 0 (.split 4 (.stop 1728 961 11906 2051) (.stop 0 966 585 0)) (.stop 256 1 642 3463)),
(.split 15 (.stop 0 705 1346 1539) (.stop 1 4930 2244 1)),
(.split 0 (.stop 128 1921 258 1283) (.split 24 (.stop 192 1857 130 23172) (.stop 896 257 2370 92870))),
(.split 4 (.stop 0 769 322 196) (.stop 128 194 5573 6278)),
(.split 2 (.stop 0 513 770 3) (.stop 3200 1537 21058 26692)),
(.split 0 (.stop 0 961 514 387) (.stop 896 2945 37955 6980)),
(.split 1 (.stop 0 641 0 641) (.stop 704 1409 25283 13316))⟩
theorem ban35 : Removed atlas 35 2 3 := removed (C:=cv35) (by decide +kernel)
def cv36 : Cover := ⟨(.split 0 (.split 2 (.stop 704 1 4164 7685) (.split 4 (.split 3 (.stop 0 65 68 0) (.stop 0 323 453 0)) (.stop 129 1603 30920 129))) (.stop 576 1473 25986 6275)),
(.split 0 (.split 4 (.stop 1728 961 11906 2051) (.stop 0 966 585 0)) (.stop 256 1 642 3463)),
(.split 7 (.split 6 (.split 9 (.stop 0 65 66 0) (.stop 896 257 2370 30919)) (.stop 704 257 14019 11908)) (.stop 512 3713 49218 71748)),
(.split 9 (.stop 0 961 323 0) (.stop 896 257 2370 30917)),
(.split 4 (.stop 0 769 322 196) (.stop 128 194 5573 6278)),
(.split 2 (.stop 0 513 770 3) (.stop 3200 1537 21058 26692)),
(.split 0 (.stop 0 961 514 387) (.stop 896 2945 37955 6980)),
(.split 1 (.stop 0 641 0 641) (.stop 704 1409 25283 13316))⟩
theorem ban36 : Removed atlas 36 3 3 := removed (C:=cv36) (by decide +kernel)
def cv37 : Cover := ⟨(.split 0 (.split 2 (.stop 704 1 4164 7685) (.split 4 (.split 3 (.stop 0 65 68 0) (.stop 0 323 453 0)) (.stop 129 1603 30920 129))) (.stop 576 1473 25986 6275)),
(.split 0 (.split 4 (.stop 1728 961 11906 2051) (.stop 0 966 585 0)) (.stop 256 1 642 3463)),
(.split 9 (.stop 0 961 323 0) (.stop 256 897 2371 30917)),
(.split 0 (.stop 128 1921 258 1283) (.split 5 (.stop 1344 3713 130 39364) (.stop 704 257 14020 11909))),
(.split 4 (.stop 0 769 322 196) (.stop 128 194 5573 6278)),
(.split 2 (.stop 0 513 770 3) (.stop 3200 1537 21058 26692)),
(.split 0 (.stop 0 961 514 387) (.stop 896 2945 37955 6980)),
(.split 1 (.stop 0 641 0 641) (.stop 704 1409 25283 13316))⟩
theorem ban37 : Removed atlas 37 3 3 := removed (C:=cv37) (by decide +kernel)
def cv38 : Cover := ⟨(.split 0 (.stop 0 129 515 196) (.split 15 (.split 4 (.split 18 (.stop 0 321 66 0) (.stop 0 451 1093 0)) (.stop 2432 1409 3782 30922)) (.stop 896 2945 67524 139333))),
(.split 3 (.stop 192 1345 4162 192) (.split 7 (.stop 192 4163 1348 192) (.stop 192 897 2051 14022))),
(.split 4 (.stop 0 962 324 0) (.stop 256 2049 1219 30916)),
(.split 9 (.stop 0 962 324 0) (.stop 2048 257 1218 30916)),
(.split 2 (.stop 0 1025 1474 707) (.stop 0 257 1346 2757)),
(.split 2 (.stop 0 705 1154 387) (.stop 896 3329 35138 18245)),
(.split 0 (.stop 0 769 1282 771) (.stop 576 3073 10499 36549)),
(.split 0 (.stop 0 129 642 131) (.stop 128 257 5698 68))⟩
theorem ban38 : Removed atlas 38 0 3 := removed (C:=cv38) (by decide +kernel)
def cv39 : Cover := ⟨(.split 0 (.stop 0 129 515 196) (.split 12 (.split 11 (.stop 0 65 324 0) (.stop 128 257 1858 324)) (.stop 512 1 1093 1863))),
(.split 14 (.stop 192 321 1090 192) (.split 7 (.stop 320 1346 4167 320) (.stop 129 322 1220 129))),
(.split 4 (.stop 0 962 324 0) (.stop 256 2049 1219 30916)),
(.split 9 (.stop 0 962 324 0) (.stop 2048 257 1218 30916)),
(.split 2 (.stop 0 1025 1474 707) (.stop 0 257 1346 2757)),
(.split 2 (.stop 0 705 1154 387) (.stop 896 3329 35138 18245)),
(.split 0 (.stop 0 769 1282 771) (.stop 576 3073 10499 36549)),
(.split 0 (.stop 0 129 642 131) (.stop 128 257 5698 68))⟩
theorem ban39 : Removed atlas 38 1 3 := removed (C:=cv39) (by decide +kernel)
def cv40 : Cover := ⟨(.split 0 (.stop 0 129 515 196) (.split 8 (.stop 12608 2561 7938 53446) (.split 7 (.stop 704 65 7685 6278) (.stop 0 322 5575 0)))),
(.split 5 (.split 9 (.stop 896 385 642 6277) (.stop 0 967 586 0)) (.stop 3392 769 8387 33030)),
(.split 4 (.stop 0 962 324 0) (.stop 256 2049 1219 30916)),
(.split 1 (.split 2 (.split 4 (.stop 0 65 66 0) (.stop 256 2049 1219 30918)) (.stop 704 257 11907 14020)) (.stop 256 705 2051 11908)),
(.split 2 (.stop 0 1025 1474 707) (.stop 0 257 1346 2757)),
(.split 2 (.stop 0 705 1154 387) (.stop 896 3329 35138 18245)),
(.split 0 (.stop 0 769 1282 771) (.stop 576 3073 10499 36549)),
(.split 0 (.stop 0 129 642 131) (.stop 128 257 5698 68))⟩
theorem ban40 : Removed atlas 39 3 3 := removed (C:=cv40) (by decide +kernel)
def cv41 : Cover := ⟨(.split 0 (.stop 0 129 515 196) (.split 8 (.stop 2240 65 11907 20484) (.split 4 (.split 7 (.stop 0 65 583 0) (.stop 128 67 5575 128)) (.stop 2432 1409 3783 30923)))),
(.split 5 (.stop 192 1345 4162 192) (.split 6 (.split 3 (.stop 64 66 67 64) (.stop 896 23425 80194 537802)) (.stop 3584 1985 2946 30916))),
(.split 4 (.stop 0 962 324 0) (.stop 256 2049 1219 30916)),
(.split 1 (.split 2 (.split 4 (.stop 0 65 66 0) (.stop 256 2049 1219 30918)) (.stop 704 257 11907 14020)) (.stop 256 705 2051 11908)),
(.split 2 (.stop 0 1025 1474 707) (.stop 0 257 1346 2757)),
(.split 2 (.stop 0 705 1154 387) (.stop 896 3329 35138 18245)),
(.split 0 (.stop 0 769 1282 771) (.stop 576 3073 10499 36549)),
(.split 0 (.stop 0 129 642 131) (.stop 128 257 5698 68))⟩
theorem ban41 : Removed atlas 40 3 3 := removed (C:=cv41) (by decide +kernel)
def cv42 : Cover := ⟨(.split 0 (.stop 0 129 515 196) (.split 2 (.stop 1792 705 644 8390) (.split 8 (.stop 7680 321 4674 102021) (.split 12 (.stop 140736 11905 15620 29126) (.stop 769 323 2249 769))))),
(.split 14 (.stop 64 321 326 64) (.split 3 (.stop 704 1346 12614 704) (.stop 896 5121 13315 10501))),
(.split 4 (.stop 0 962 324 0) (.stop 256 2049 1219 30916)),
(.split 1 (.split 2 (.split 4 (.stop 0 65 66 0) (.stop 256 2049 1219 30918)) (.stop 704 257 11907 14020)) (.stop 256 705 2051 11908)),
(.split 2 (.stop 0 1025 1474 707) (.stop 0 257 1346 2757)),
(.split 2 (.stop 0 705 1154 387) (.stop 896 3329 35138 18245)),
(.split 0 (.stop 0 769 1282 771) (.stop 576 3073 10499 36549)),
(.split 0 (.stop 0 129 642 131) (.stop 128 257 5698 68))⟩
theorem ban42 : Removed atlas 41 2 3 := removed (C:=cv42) (by decide +kernel)
def cv43 : Cover := ⟨(.split 0 (.stop 0 129 515 196) (.split 2 (.stop 1792 705 644 8390) (.split 7 (.stop 15424 1025 8194 202693) (.split 12 (.stop 489920 35841 79748 100806) (.stop 769 323 2248 769))))),
(.split 14 (.stop 64 321 326 64) (.split 3 (.stop 704 1346 12614 704) (.stop 896 5121 13315 10501))),
(.split 4 (.stop 0 962 324 0) (.stop 256 2049 1219 30916)),
(.split 1 (.split 2 (.split 4 (.stop 0 65 66 0) (.stop 256 2049 1219 30918)) (.stop 704 257 11907 14020)) (.stop 256 705 2051 11908)),
(.split 2 (.stop 0 1025 1474 707) (.stop 0 257 1346 2757)),
(.split 2 (.stop 0 705 1154 387) (.stop 896 3329 35138 18245)),
(.split 0 (.stop 0 769 1282 771) (.stop 576 3073 10499 36549)),
(.split 0 (.stop 0 129 642 131) (.stop 128 257 5698 68))⟩
theorem ban43 : Removed atlas 42 2 3 := removed (C:=cv43) (by decide +kernel)
def cv44 : Cover := ⟨(.split 0 (.stop 0 129 515 196) (.split 8 (.stop 704 65 1155 6660) (.stop 0 1025 2 1027))),
(.split 3 (.stop 192 1345 4162 192) (.split 5 (.stop 64 1347 1352 64) (.stop 384 1793 386 1795))),
(.split 4 (.stop 0 962 324 0) (.stop 256 2049 1219 30916)),
(.split 9 (.stop 0 961 323 0) (.stop 896 257 2370 30917)),
(.split 2 (.stop 0 1025 1474 707) (.stop 0 257 1346 2757)),
(.split 2 (.stop 0 705 1154 387) (.stop 896 3329 35138 18245)),
(.split 0 (.stop 0 769 1282 771) (.stop 576 3073 10499 36549)),
(.split 0 (.stop 0 129 642 131) (.stop 128 257 5698 68))⟩
theorem ban44 : Removed atlas 43 3 3 := removed (C:=cv44) (by decide +kernel)
def cv45 : Cover := ⟨(.split 0 (.stop 0 129 515 196) (.split 15 (.split 4 (.split 18 (.stop 0 321 66 0) (.stop 0 451 1093 0)) (.stop 2432 1409 3782 30922)) (.stop 896 2945 67524 139333))),
(.split 3 (.stop 192 1345 4162 192) (.split 8 (.stop 11200 1153 20162 263941) (.split 1 (.stop 71744 14337 22530 585673) (.stop 1664 4673 7683 9925)))),
(.split 4 (.stop 0 962 324 0) (.stop 256 2049 1219 30916)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 2 (.stop 0 1025 1474 707) (.stop 0 257 1346 2757)),
(.split 2 (.stop 0 705 1154 387) (.stop 896 3329 35138 18245)),
(.split 0 (.stop 0 769 1282 771) (.stop 576 3073 10499 36549)),
(.split 0 (.stop 0 129 642 131) (.stop 128 257 5698 68))⟩
theorem ban45 : Removed atlas 44 0 3 := removed (C:=cv45) (by decide +kernel)
def cv46 : Cover := ⟨(.split 1 (.stop 0 129 3 708) (.split 7 (.stop 2240 65 20483 11908) (.split 4 (.split 8 (.stop 0 65 582 0) (.stop 128 67 5576 128)) (.stop 1408 2433 3783 30922)))),
(.split 5 (.split 2 (.stop 192 4162 1347 192) (.stop 896 23425 80194 537800)) (.stop 3392 769 8387 33030)),
(.split 0 (.split 3 (.split 4 (.stop 0 65 66 0) (.stop 2048 257 1218 30918)) (.stop 704 257 11907 14020)) (.stop 256 705 2051 11908)),
(.split 4 (.stop 0 962 324 0) (.stop 2048 257 1218 30916)),
(.split 1 (.stop 0 769 1282 771) (.stop 576 3073 10499 36549)),
(.split 1 (.stop 0 129 642 131) (.stop 128 257 5698 68)),
(.split 3 (.stop 0 1025 1474 707) (.stop 0 257 1346 2757)),
(.split 3 (.stop 0 705 1154 387) (.stop 896 3329 35138 18245))⟩
theorem ban46 : Removed atlas 45 3 3 := removed (C:=cv46) (by decide +kernel)
def cv47 : Cover := ⟨(.split 1 (.stop 0 129 3 708) (.split 7 (.stop 12608 2561 7938 53445) (.split 8 (.stop 704 65 6277 7686) (.stop 0 322 5574 0)))),
(.split 5 (.stop 192 1345 4162 192) (.split 2 (.stop 192 4163 1348 192) (.split 9 (.stop 8128 1089 6018 1668) (.stop 576 322 15433 576)))),
(.split 0 (.split 3 (.split 4 (.stop 0 65 66 0) (.stop 2048 257 1218 30918)) (.stop 704 257 11907 14020)) (.stop 256 705 2051 11908)),
(.split 4 (.stop 0 962 324 0) (.stop 2048 257 1218 30916)),
(.split 1 (.stop 0 769 1282 771) (.stop 576 3073 10499 36549)),
(.split 1 (.stop 0 129 642 131) (.stop 128 257 5698 68)),
(.split 3 (.stop 0 1025 1474 707) (.stop 0 257 1346 2757)),
(.split 3 (.stop 0 705 1154 387) (.stop 896 3329 35138 18245))⟩
theorem ban47 : Removed atlas 46 3 3 := removed (C:=cv47) (by decide +kernel)
def cv48 : Cover := ⟨(.split 1 (.stop 0 129 3 708) (.split 23 (.stop 3392 1409 6786 15429) (.stop 3584 1 185796 37957))),
(.split 14 (.stop 192 321 1090 192) (.split 2 (.stop 320 1346 4167 320) (.stop 129 322 1220 129))),
(.split 0 (.split 3 (.split 4 (.stop 0 65 66 0) (.stop 2048 257 1218 30918)) (.stop 704 257 11907 14020)) (.stop 256 705 2051 11908)),
(.split 4 (.stop 0 962 324 0) (.stop 2048 257 1218 30916)),
(.split 1 (.stop 0 769 1282 771) (.stop 576 3073 10499 36549)),
(.split 1 (.stop 0 129 642 131) (.stop 128 257 5698 68)),
(.split 3 (.stop 0 1025 1474 707) (.stop 0 257 1346 2757)),
(.split 3 (.stop 0 705 1154 387) (.stop 896 3329 35138 18245))⟩
theorem ban48 : Removed atlas 47 1 3 := removed (C:=cv48) (by decide +kernel)
def cv49 : Cover := ⟨(.split 1 (.stop 0 129 3 708) (.split 3 (.stop 1792 705 643 8389) (.split 8 (.stop 15424 1025 8194 202694) (.split 12 (.stop 163264 9089 38916 33222) (.stop 769 323 2249 769))))),
(.split 14 (.stop 64 321 326 64) (.split 0 (.stop 832 641 2438 3657) (.stop 896 4353 3459 14725))),
(.split 18 (.stop 0 129 770 1539) (.stop 320 1 16834 6275)),
(.split 4 (.stop 0 962 324 0) (.stop 2048 257 1218 30916)),
(.split 1 (.stop 0 769 1282 771) (.stop 576 3073 10499 36549)),
(.split 1 (.stop 0 129 642 131) (.stop 128 257 5698 68)),
(.split 3 (.stop 0 1025 1474 707) (.stop 0 257 1346 2757)),
(.split 3 (.stop 0 705 1154 387) (.stop 896 3329 35138 18245))⟩
theorem ban49 : Removed atlas 47 2 3 := removed (C:=cv49) (by decide +kernel)
def cv50 : Cover := ⟨(.split 1 (.stop 0 129 3 708) (.split 3 (.stop 1792 705 643 8389) (.split 7 (.stop 7680 321 4674 102022) (.split 12 (.stop 422336 27393 84100 86470) (.stop 769 323 2248 769))))),
(.split 14 (.stop 64 321 326 64) (.split 0 (.stop 832 641 2438 3657) (.stop 896 4353 3459 14725))),
(.split 20 (.stop 0 705 1346 1539) (.stop 1 4930 2244 1)),
(.split 4 (.stop 0 962 324 0) (.stop 2048 257 1218 30916)),
(.split 1 (.stop 0 769 1282 771) (.stop 576 3073 10499 36549)),
(.split 1 (.stop 0 129 642 131) (.stop 128 257 5698 68)),
(.split 3 (.stop 0 1025 1474 707) (.stop 0 257 1346 2757)),
(.split 3 (.stop 0 705 1154 387) (.stop 896 3329 35138 18245))⟩
theorem ban50 : Removed atlas 48 2 3 := removed (C:=cv50) (by decide +kernel)
def cv51 : Cover := ⟨(.split 1 (.stop 0 129 3 708) (.split 18 (.split 3 (.stop 256 321 11012 6470) (.stop 1408 10113 11202 220997)) (.stop 65216 19073 162563 1115077))),
(.split 2 (.stop 192 4161 1346 192) (.split 7 (.stop 11200 1153 20162 263942) (.split 0 (.stop 71744 14337 22530 585673) (.stop 1664 4673 7683 9925)))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 4 (.stop 0 962 324 0) (.stop 2048 257 1218 30916)),
(.split 1 (.stop 0 769 1282 771) (.stop 576 3073 10499 36549)),
(.split 1 (.stop 0 129 642 131) (.stop 128 257 5698 68)),
(.split 3 (.stop 0 1025 1474 707) (.stop 0 257 1346 2757)),
(.split 3 (.stop 0 705 1154 387) (.stop 896 3329 35138 18245))⟩
theorem ban51 : Removed atlas 49 0 3 := removed (C:=cv51) (by decide +kernel)
def cv52 : Cover := ⟨(.split 1 (.stop 0 129 3 708) (.split 7 (.stop 704 65 6659 1156) (.stop 0 1025 2 1027))),
(.split 2 (.stop 192 4161 1346 192) (.split 6 (.stop 64 1348 1352 64) (.stop 384 1793 386 1795))),
(.split 9 (.stop 0 961 323 0) (.stop 256 897 2371 30917)),
(.split 4 (.stop 0 962 324 0) (.stop 2048 257 1218 30916)),
(.split 1 (.stop 0 769 1282 771) (.stop 576 3073 10499 36549)),
(.split 1 (.stop 0 129 642 131) (.stop 128 257 5698 68)),
(.split 3 (.stop 0 1025 1474 707) (.stop 0 257 1346 2757)),
(.split 3 (.stop 0 705 1154 387) (.stop 896 3329 35138 18245))⟩
theorem ban52 : Removed atlas 50 3 3 := removed (C:=cv52) (by decide +kernel)
def cv53 : Cover := ⟨(.split 0 (.split 2 (.stop 704 1 7682 4163) (.split 7 (.stop 15424 5377 1538 22211) (.stop 16768 1857 7682 185797))) (.stop 0 513 4162 11205)),
(.split 0 (.split 4 (.stop 896 385 642 6277) (.stop 0 967 586 0)) (.stop 3392 769 8387 33030)),
(.split 0 (.stop 0 193 450 387) (.split 15 (.stop 12608 8961 3714 175940) (.stop 2944 1793 9090 199172))),
(.split 6 (.stop 0 193 450 387) (.split 20 (.stop 320 2433 48259 23236) (.stop 1664 7489 82306 840516))),
(.split 1 (.stop 0 641 0 641) (.stop 704 1409 25283 13316)),
(.split 0 (.stop 0 961 514 387) (.stop 896 2945 37955 6980)),
(.split 2 (.stop 0 513 770 3) (.stop 3200 1537 21058 26692)),
(.split 4 (.stop 0 769 322 196) (.stop 128 194 5573 6278))⟩
theorem ban53 : Removed atlas 51 1 3 := removed (C:=cv53) (by decide +kernel)
def cv54 : Cover := ⟨(.split 0 (.split 2 (.stop 704 1 7682 4163) (.split 7 (.stop 15424 5377 1538 22211) (.stop 16768 1857 7682 185797))) (.stop 0 513 4162 11205)),
(.split 0 (.split 4 (.stop 896 385 642 6277) (.stop 0 967 586 0)) (.stop 3392 769 8387 33030)),
(.split 0 (.stop 0 193 450 387) (.split 20 (.stop 64 1025 18691 9156) (.stop 0 257 3458 37252))),
(.split 6 (.stop 0 193 450 387) (.split 24 (.stop 192 1089 2 7683) (.stop 256 897 2371 92870))),
(.split 1 (.stop 0 641 0 641) (.stop 704 1409 25283 13316)),
(.split 0 (.stop 0 961 514 387) (.stop 896 2945 37955 6980)),
(.split 2 (.stop 0 513 770 3) (.stop 3200 1537 21058 26692)),
(.split 4 (.stop 0 769 322 196) (.stop 128 194 5573 6278))⟩
theorem ban54 : Removed atlas 51 2 3 := removed (C:=cv54) (by decide +kernel)
def cv55 : Cover := ⟨(.split 0 (.split 2 (.stop 704 1 7682 4163) (.split 4 (.split 3 (.stop 0 65 68 0) (.stop 0 323 453 0)) (.stop 129 1603 30921 129))) (.stop 0 513 4162 11205)),
(.split 0 (.split 4 (.stop 896 385 642 6277) (.stop 0 967 586 0)) (.stop 3392 769 8387 33030)),
(.split 0 (.stop 0 193 450 387) (.split 19 (.stop 192 1857 130 23171) (.stop 256 2049 1219 92871))),
(.split 23 (.stop 128 5761 642 4739) (.stop 1 4931 2245 1)),
(.split 1 (.stop 0 641 0 641) (.stop 704 1409 25283 13316)),
(.split 0 (.stop 0 961 514 387) (.stop 896 2945 37955 6980)),
(.split 2 (.stop 0 513 770 3) (.stop 3200 1537 21058 26692)),
(.split 4 (.stop 0 769 322 196) (.stop 128 194 5573 6278))⟩
theorem ban55 : Removed atlas 52 1 3 := removed (C:=cv55) (by decide +kernel)
def cv56 : Cover := ⟨(.split 0 (.split 2 (.stop 704 1 7682 4163) (.split 4 (.split 3 (.stop 0 65 68 0) (.stop 0 323 453 0)) (.stop 129 1603 30921 129))) (.stop 0 513 4162 11205)),
(.split 0 (.split 4 (.stop 896 385 642 6277) (.stop 0 967 586 0)) (.stop 3392 769 8387 33030)),
(.split 0 (.stop 0 193 450 387) (.split 6 (.stop 8384 20673 1410 190723) (.stop 704 257 14020 11909))),
(.split 9 (.stop 0 961 323 0) (.stop 896 257 2370 30917)),
(.split 1 (.stop 0 641 0 641) (.stop 704 1409 25283 13316)),
(.split 0 (.stop 0 961 514 387) (.stop 896 2945 37955 6980)),
(.split 2 (.stop 0 513 770 3) (.stop 3200 1537 21058 26692)),
(.split 4 (.stop 0 769 322 196) (.stop 128 194 5573 6278))⟩
theorem ban56 : Removed atlas 54 3 3 := removed (C:=cv56) (by decide +kernel)
def cv57 : Cover := ⟨(.split 0 (.split 2 (.stop 704 1 7682 4163) (.split 4 (.split 3 (.stop 0 65 68 0) (.stop 0 323 453 0)) (.stop 129 1603 30921 129))) (.stop 0 513 4162 11205)),
(.split 0 (.split 4 (.stop 896 385 642 6277) (.stop 0 967 586 0)) (.stop 3392 769 8387 33030)),
(.split 9 (.stop 0 961 323 0) (.stop 256 897 2371 30917)),
(.split 8 (.split 5 (.split 9 (.stop 0 65 66 0) (.stop 640 193 2 15432)) (.stop 704 257 14019 11908)) (.stop 512 3713 49218 71748)),
(.split 1 (.stop 0 641 0 641) (.stop 704 1409 25283 13316)),
(.split 0 (.stop 0 961 514 387) (.stop 896 2945 37955 6980)),
(.split 2 (.stop 0 513 770 3) (.stop 3200 1537 21058 26692)),
(.split 4 (.stop 0 769 322 196) (.stop 128 194 5573 6278))⟩
theorem ban57 : Removed atlas 55 3 3 := removed (C:=cv57) (by decide +kernel)
def cv58 : Cover := ⟨(.split 1 (.split 3 (.stop 704 1 4162 7683) (.split 4 (.split 2 (.stop 0 65 68 0) (.stop 0 323 453 0)) (.stop 128 1602 30922 128))) (.stop 0 513 4163 11204)),
(.split 0 (.stop 192 1345 4162 192) (.split 18 (.stop 64 1 2 2760) (.stop 4544 13697 40066 168900))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 2 (.stop 0 385 898 771) (.stop 192 1 2051 2757)),
(.split 4 (.stop 0 769 322 196) (.stop 256 707 14021 11910)),
(.split 0 (.stop 0 641 0 641) (.stop 704 1409 25283 13316)),
(.split 1 (.stop 0 961 514 387) (.stop 896 2945 37955 6980))⟩
theorem ban58 : Removed atlas 56 0 3 := removed (C:=cv58) (by decide +kernel)
def cv59 : Cover := ⟨(.split 1 (.split 3 (.stop 704 1 4162 7683) (.split 4 (.split 2 (.stop 0 65 68 0) (.stop 0 323 453 0)) (.stop 128 1602 30922 128))) (.stop 0 513 4163 11204)),
(.split 0 (.stop 192 1345 4162 192) (.split 1 (.split 4 (.stop 960 193 130 7686) (.stop 576 322 15432 576)) (.stop 3584 1985 2946 30916))),
(.split 12 (.stop 0 129 2 195) (.split 18 (.stop 64 1 1026 708) (.stop 512 4097 190020 223813))),
(.split 23 (.stop 128 5761 642 4739) (.stop 1 4931 2245 1)),
(.split 2 (.stop 0 385 898 771) (.stop 192 1 2051 2757)),
(.split 4 (.stop 0 769 322 196) (.stop 256 707 14021 11910)),
(.split 0 (.stop 0 641 0 641) (.stop 704 1409 25283 13316)),
(.split 1 (.stop 0 961 514 387) (.stop 896 2945 37955 6980))⟩
theorem ban59 : Removed atlas 56 1 3 := removed (C:=cv59) (by decide +kernel)
def cv60 : Cover := ⟨(.split 1 (.split 3 (.stop 704 1 4162 7683) (.split 4 (.split 2 (.stop 0 65 68 0) (.stop 0 323 453 0)) (.stop 128 1602 30922 128))) (.stop 0 513 4163 11204)),
(.split 0 (.stop 192 1345 4162 192) (.split 24 (.split 4 (.stop 4544 193 1282 36230) (.stop 576 322 15432 576)) (.stop 896 257 2370 92870))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 2 (.stop 0 385 898 771) (.stop 192 1 2051 2757)),
(.split 4 (.stop 0 769 322 196) (.stop 256 707 14021 11910)),
(.split 0 (.stop 0 641 0 641) (.stop 704 1409 25283 13316)),
(.split 1 (.stop 0 961 514 387) (.stop 896 2945 37955 6980))⟩
theorem ban60 : Removed atlas 57 0 3 := removed (C:=cv60) (by decide +kernel)
def cv61 : Cover := ⟨(.split 1 (.split 3 (.stop 704 1 4162 7683) (.split 12 (.stop 128 67 453 128) (.stop 10496 33025 12226 5700))) (.stop 0 513 4163 11204)),
(.split 0 (.stop 192 1345 4162 192) (.split 14 (.stop 64 323 328 64) (.stop 576 1410 1539 708))),
(.split 15 (.stop 0 705 1346 1539) (.stop 1 4930 2244 1)),
(.split 1 (.stop 0 193 450 387) (.split 18 (.stop 8384 19521 16386 300547) (.stop 1280 34177 209026 1277700))),
(.split 2 (.stop 0 385 898 771) (.stop 192 1 2051 2757)),
(.split 4 (.stop 0 769 322 196) (.stop 256 707 14021 11910)),
(.split 0 (.stop 0 641 0 641) (.stop 704 1409 25283 13316)),
(.split 1 (.stop 0 961 514 387) (.stop 896 2945 37955 6980))⟩
theorem ban61 : Removed atlas 57 2 3 := removed (C:=cv61) (by decide +kernel)
def cv62 : Cover := ⟨(.split 1 (.split 3 (.stop 704 1 4162 7683) (.split 4 (.split 2 (.stop 0 65 68 0) (.stop 0 323 453 0)) (.stop 128 1602 30922 128))) (.stop 0 513 4163 11204)),
(.split 0 (.stop 192 1345 4162 192) (.split 5 (.stop 64 1347 1352 64) (.stop 705 578 15175 705))),
(.split 7 (.split 6 (.split 9 (.stop 0 65 66 0) (.stop 896 257 2370 30919)) (.stop 704 257 14019 11908)) (.stop 512 3713 49218 71748)),
(.split 9 (.stop 0 961 323 0) (.stop 896 257 2370 30917)),
(.split 2 (.stop 0 385 898 771) (.stop 192 1 2051 2757)),
(.split 4 (.stop 0 769 322 196) (.stop 256 707 14021 11910)),
(.split 0 (.stop 0 641 0 641) (.stop 704 1409 25283 13316)),
(.split 1 (.stop 0 961 514 387) (.stop 896 2945 37955 6980))⟩
theorem ban62 : Removed atlas 58 3 3 := removed (C:=cv62) (by decide +kernel)
def cv63 : Cover := ⟨(.split 1 (.split 3 (.stop 704 1 4162 7683) (.split 4 (.split 2 (.stop 0 65 68 0) (.stop 0 323 453 0)) (.stop 128 1602 30922 128))) (.stop 0 513 4163 11204)),
(.split 0 (.stop 192 1345 4162 192) (.split 9 (.stop 2368 1281 258 12227) (.stop 3 584 971 3))),
(.split 9 (.stop 0 961 323 0) (.stop 256 897 2371 30917)),
(.split 1 (.stop 0 193 450 387) (.split 5 (.stop 8384 20673 1410 190723) (.stop 704 257 14020 11909))),
(.split 2 (.stop 0 385 898 771) (.stop 192 1 2051 2757)),
(.split 4 (.stop 0 769 322 196) (.stop 256 707 14021 11910)),
(.split 0 (.stop 0 641 0 641) (.stop 704 1409 25283 13316)),
(.split 1 (.stop 0 961 514 387) (.stop 896 2945 37955 6980))⟩
theorem ban63 : Removed atlas 59 3 3 := removed (C:=cv63) (by decide +kernel)
def cv64 : Cover := ⟨(.split 8 (.stop 0 1 706 131) (.split 1 (.stop 512 65 2629 3846) (.split 11 (.stop 37056 1281 4996 79749) (.stop 769 323 2249 769)))),
(.split 14 (.stop 192 321 1090 192) (.split 5 (.stop 704 1347 12615 704) (.stop 896 5121 10498 13316))),
(.split 7 (.split 6 (.split 9 (.stop 0 65 66 0) (.stop 896 257 2370 30919)) (.stop 704 257 14019 11908)) (.stop 512 3713 49218 71748)),
(.split 9 (.stop 0 961 323 0) (.stop 896 257 2370 30917)),
(.split 8 (.stop 0 129 642 131) (.stop 128 257 5698 68)),
(.split 5 (.stop 0 641 0 641) (.stop 1856 1153 25283 3460)),
(.split 3 (.stop 0 1537 1474 195) (.stop 0 257 1346 2756)),
(.split 1 (.stop 0 1537 1474 195) (.stop 0 257 1346 2756))⟩
theorem ban64 : Removed atlas 61 1 3 := removed (C:=cv64) (by decide +kernel)
def cv65 : Cover := ⟨(.split 7 (.stop 0 513 194 131) (.split 1 (.stop 512 65 3269 3206) (.split 11 (.stop 26816 1 2692 84102) (.stop 769 323 2249 769)))),
(.split 14 (.stop 192 321 1090 192) (.split 8 (.stop 0 129 453 906) (.stop 896 4353 14722 3460))),
(.split 9 (.stop 0 961 323 0) (.stop 256 897 2371 30917)),
(.split 23 (.stop 128 5761 642 4739) (.stop 1 4931 2245 1)),
(.split 5 (.stop 0 705 1154 387) (.stop 896 3329 35138 18245)),
(.split 5 (.stop 0 1025 1474 707) (.stop 0 257 1346 2757)),
(.split 3 (.stop 0 1537 1474 195) (.stop 0 257 1346 2756)),
(.split 1 (.stop 0 1537 1474 195) (.stop 0 257 1346 2756))⟩
theorem ban65 : Removed atlas 62 1 3 := removed (C:=cv65) (by decide +kernel)
def cv66 : Cover := ⟨(.split 8 (.stop 0 1 706 131) (.split 0 (.stop 512 65 3205 3270) (.split 11 (.stop 1216 1 132 2181) (.stop 769 323 2248 769)))),
(.split 14 (.stop 192 321 1090 192) (.split 3 (.stop 704 2433 386 9930) (.stop 0 193 642 2758))),
(.split 7 (.split 6 (.split 9 (.stop 0 65 66 0) (.stop 896 257 2370 30919)) (.stop 704 257 14019 11908)) (.stop 512 3713 49218 71748)),
(.split 9 (.stop 0 961 323 0) (.stop 896 257 2370 30917)),
(.split 2 (.stop 0 1537 1474 195) (.stop 0 257 1346 2756)),
(.split 0 (.stop 0 1537 1474 195) (.stop 0 257 1346 2756)),
(.split 6 (.stop 0 705 1154 387) (.stop 896 3329 35138 18245)),
(.split 6 (.stop 0 1025 1474 707) (.stop 0 257 1346 2757))⟩
theorem ban66 : Removed atlas 63 1 3 := removed (C:=cv66) (by decide +kernel)
def cv67 : Cover := ⟨(.split 7 (.stop 0 513 194 131) (.split 0 (.stop 512 65 3845 2630) (.split 11 (.stop 37056 1 3716 116870) (.stop 769 323 2248 769)))),
(.split 14 (.stop 192 321 1090 192) (.split 3 (.stop 704 2433 386 9930) (.stop 0 193 642 2758))),
(.split 9 (.stop 0 961 323 0) (.stop 256 897 2371 30917)),
(.split 23 (.stop 0 769 130 1540) (.stop 320 1 6274 16835)),
(.split 2 (.stop 0 1537 1474 195) (.stop 0 257 1346 2756)),
(.split 0 (.stop 0 1537 1474 195) (.stop 0 257 1346 2756)),
(.split 7 (.stop 0 129 642 131) (.stop 128 257 5698 68)),
(.split 6 (.stop 0 641 0 641) (.stop 1856 1153 25283 3460))⟩
theorem ban67 : Removed atlas 64 1 3 := removed (C:=cv67) (by decide +kernel)
def cv68 : Cover := ⟨(.split 7 (.stop 0 513 194 131) (.split 15 (.stop 3392 1409 6786 15428) (.stop 3584 1 37958 185799))),
(.split 14 (.stop 64 321 326 64) (.split 6 (.stop 320 1347 4166 320) (.stop 129 1219 325 129))),
(.split 9 (.stop 0 961 323 0) (.stop 256 897 2371 30917)),
(.split 8 (.split 5 (.split 9 (.stop 0 65 66 0) (.stop 640 193 2 15432)) (.stop 704 257 14019 11908)) (.stop 512 3713 49218 71748)),
(.split 2 (.stop 0 1537 1474 195) (.stop 0 257 1346 2756)),
(.split 0 (.stop 0 1537 1474 195) (.stop 0 257 1346 2756)),
(.split 7 (.stop 0 129 642 131) (.stop 128 257 5698 68)),
(.split 6 (.stop 0 641 0 641) (.stop 1856 1153 25283 3460))⟩
theorem ban68 : Removed atlas 64 2 3 := removed (C:=cv68) (by decide +kernel)
def cv69 : Cover := ⟨(.split 3 (.stop 0 1 706 131) (.split 15 (.split 4 (.split 18 (.stop 0 321 66 0) (.stop 0 451 1093 0)) (.stop 128 705 2 15431)) (.stop 896 2945 139334 67527))),
(.split 0 (.stop 64 1345 1350 64) (.split 6 (.stop 64 1348 1352 64) (.stop 128 1537 643 10500))),
(.split 9 (.stop 0 961 323 0) (.stop 256 897 2371 30917)),
(.split 4 (.stop 0 961 323 0) (.stop 896 257 2370 30917)),
(.split 3 (.stop 0 129 642 131) (.stop 128 257 5698 68)),
(.split 0 (.stop 0 641 0 641) (.stop 1856 1153 25283 3460)),
(.split 1 (.stop 0 705 1154 387) (.stop 896 3329 35138 18245)),
(.split 1 (.stop 0 1025 1474 707) (.stop 0 257 1346 2757))⟩
theorem ban69 : Removed atlas 65 0 3 := removed (C:=cv69) (by decide +kernel)
def cv70 : Cover := ⟨(.split 3 (.stop 0 1 706 131) (.split 11 (.split 12 (.stop 0 65 327 0) (.stop 128 257 1858 324)) (.stop 512 1 1860 1094))),
(.split 14 (.stop 64 321 326 64) (.split 6 (.stop 320 1347 4166 320) (.stop 129 1219 325 129))),
(.split 9 (.stop 0 961 323 0) (.stop 256 897 2371 30917)),
(.split 4 (.stop 0 961 323 0) (.stop 896 257 2370 30917)),
(.split 3 (.stop 0 129 642 131) (.stop 128 257 5698 68)),
(.split 0 (.stop 0 641 0 641) (.stop 1856 1153 25283 3460)),
(.split 1 (.stop 0 705 1154 387) (.stop 896 3329 35138 18245)),
(.split 1 (.stop 0 1025 1474 707) (.stop 0 257 1346 2757))⟩
theorem ban70 : Removed atlas 65 2 3 := removed (C:=cv70) (by decide +kernel)
def cv71 : Cover := ⟨(.split 11 (.split 20 (.split 12 (.stop 0 66 326 0) (.stop 64 321 2 131)) (.stop 4992 385 18242 304068)) (.stop 512 1 1858 1092)),
(.split 14 (.stop 64 321 326 64) (.split 5 (.stop 1088 385 3460 12233) (.stop 384 1025 7685 23175))),
(.split 1 (.stop 128 1729 450 131) (.stop 512 4097 11203 63300)),
(.split 2 (.stop 0 129 514 3) (.stop 512 4097 11202 63301)),
(.split 34 (.stop 0 11073 9346 1284) (.stop 256 2049 1219 278726)),
(.split 12 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 8 (.stop 0 1537 1474 195) (.stop 0 257 1346 2756)),
(.split 6 (.stop 0 1537 1474 195) (.stop 0 257 1346 2756))⟩
theorem ban71 : Removed atlas 17 2 1 := removed (C:=cv71) (by decide +kernel)
def cv72 : Cover := ⟨(.split 12 (.split 15 (.split 11 (.stop 0 66 323 0) (.stop 64 321 2 131)) (.stop 4992 385 18242 304069)) (.stop 512 1 1091 1861)),
(.split 14 (.stop 192 321 1090 192) (.split 8 (.stop 704 2433 386 9930) (.stop 0 193 642 2758))),
(.split 1 (.stop 128 1729 450 131) (.stop 512 4097 11203 63300)),
(.split 2 (.stop 0 129 514 3) (.stop 512 4097 11202 63301)),
(.split 7 (.stop 0 1537 1474 195) (.stop 0 257 1346 2756)),
(.split 5 (.stop 0 1537 1474 195) (.stop 0 257 1346 2756)),
(.split 11 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 34 (.stop 0 11073 9346 1284) (.stop 896 257 2370 278726))⟩
theorem ban72 : Removed atlas 18 1 2 := removed (C:=cv72) (by decide +kernel)
def cv73 : Cover := ⟨(.split 0 (.stop 0 129 515 196) (.split 2 (.stop 1792 705 644 8390) (.split 30 (.split 6 (.stop 297216 1665 56258 2891273) (.split 15 (.split 33 (.stop 140736 720129 41410 276868) (.stop 15680 24449 23170 241284)) (.stop 8000 833 23171 22408))) (.stop 31232 7489 310403 5778374)))),
(.split 14 (.stop 64 321 326 64) (.split 3 (.stop 704 1346 12614 704) (.stop 896 5121 13315 10501))),
(.split 4 (.stop 0 962 324 0) (.stop 256 2049 1219 30916)),
(.split 9 (.stop 0 962 324 0) (.stop 2048 257 1218 30916)),
(.split 2 (.stop 0 1025 1474 707) (.stop 0 257 1346 2757)),
(.split 2 (.stop 0 705 1154 387) (.stop 896 3329 35138 18245)),
(.split 0 (.stop 0 769 1282 771) (.stop 576 3073 10499 36549)),
(.split 0 (.stop 0 129 642 131) (.stop 128 257 5698 68))⟩
theorem ban73 : Removed atlas 38 2 1 := removed (C:=cv73) (by decide +kernel)
def cv74 : Cover := ⟨(.split 3 (.stop 0 1 706 131) (.split 1 (.stop 1792 705 8387 645) (.split 33 (.split 7 (.stop 297216 1665 56258 2891270) (.split 20 (.split 30 (.stop 140736 720129 41410 276868) (.stop 15680 24449 23170 241284)) (.stop 8000 833 23171 22408))) (.stop 31232 7489 310403 5778377)))),
(.split 14 (.stop 192 321 1090 192) (.split 0 (.stop 704 1347 12615 704) (.stop 896 5121 10498 13316))),
(.split 9 (.stop 0 961 323 0) (.stop 256 897 2371 30917)),
(.split 4 (.stop 0 961 323 0) (.stop 896 257 2370 30917)),
(.split 3 (.stop 0 129 642 131) (.stop 128 257 5698 68)),
(.split 0 (.stop 0 641 0 641) (.stop 1856 1153 25283 3460)),
(.split 1 (.stop 0 705 1154 387) (.stop 896 3329 35138 18245)),
(.split 1 (.stop 0 1025 1474 707) (.stop 0 257 1346 2757))⟩
theorem ban74 : Removed atlas 65 1 2 := removed (C:=cv74) (by decide +kernel)
def rules : List (ℕ × ℕ × ℕ) := [(1,3,3),(2,3,3),(3,1,3),(4,1,3),(5,3,3),(6,3,3),(9,2,3),(10,2,3),(11,3,3),(12,3,3),(13,2,3),(14,2,3),(15,3,3),(16,3,3),(17,1,3),(18,2,3),(19,1,3),(20,1,3),(21,1,3),(21,2,3),(22,3,3),(23,3,3),(25,1,3),(25,2,3),(26,0,3),(26,1,3),(27,0,3),(27,2,3),(28,3,3),(29,3,3),(30,3,3),(31,3,3),(32,0,3),(32,1,3),(32,2,3),(35,2,3),(36,3,3),(37,3,3),(38,0,3),(38,1,3),(39,3,3),(40,3,3),(41,2,3),(42,2,3),(43,3,3),(44,0,3),(45,3,3),(46,3,3),(47,1,3),(47,2,3),(48,2,3),(49,0,3),(50,3,3),(51,1,3),(51,2,3),(52,1,3),(54,3,3),(55,3,3),(56,0,3),(56,1,3),(57,0,3),(57,2,3),(58,3,3),(59,3,3),(61,1,3),(62,1,3),(63,1,3),(64,1,3),(64,2,3),(65,0,3),(65,2,3),(17,2,1),(18,1,2),(38,2,1),(65,1,2)]
set_option maxRecDepth 8192 in
theorem banned : Banned atlas rules :=
  Banned.extend ban0 <|
  Banned.extend ban1 <|
  Banned.extend ban2 <|
  Banned.extend ban3 <|
  Banned.extend ban4 <|
  Banned.extend ban5 <|
  Banned.extend ban6 <|
  Banned.extend ban7 <|
  Banned.extend ban8 <|
  Banned.extend ban9 <|
  Banned.extend ban10 <|
  Banned.extend ban11 <|
  Banned.extend ban12 <|
  Banned.extend ban13 <|
  Banned.extend ban14 <|
  Banned.extend ban15 <|
  Banned.extend ban16 <|
  Banned.extend ban17 <|
  Banned.extend ban18 <|
  Banned.extend ban19 <|
  Banned.extend ban20 <|
  Banned.extend ban21 <|
  Banned.extend ban22 <|
  Banned.extend ban23 <|
  Banned.extend ban24 <|
  Banned.extend ban25 <|
  Banned.extend ban26 <|
  Banned.extend ban27 <|
  Banned.extend ban28 <|
  Banned.extend ban29 <|
  Banned.extend ban30 <|
  Banned.extend ban31 <|
  Banned.extend ban32 <|
  Banned.extend ban33 <|
  Banned.extend ban34 <|
  Banned.extend ban35 <|
  Banned.extend ban36 <|
  Banned.extend ban37 <|
  Banned.extend ban38 <|
  Banned.extend ban39 <|
  Banned.extend ban40 <|
  Banned.extend ban41 <|
  Banned.extend ban42 <|
  Banned.extend ban43 <|
  Banned.extend ban44 <|
  Banned.extend ban45 <|
  Banned.extend ban46 <|
  Banned.extend ban47 <|
  Banned.extend ban48 <|
  Banned.extend ban49 <|
  Banned.extend ban50 <|
  Banned.extend ban51 <|
  Banned.extend ban52 <|
  Banned.extend ban53 <|
  Banned.extend ban54 <|
  Banned.extend ban55 <|
  Banned.extend ban56 <|
  Banned.extend ban57 <|
  Banned.extend ban58 <|
  Banned.extend ban59 <|
  Banned.extend ban60 <|
  Banned.extend ban61 <|
  Banned.extend ban62 <|
  Banned.extend ban63 <|
  Banned.extend ban64 <|
  Banned.extend ban65 <|
  Banned.extend ban66 <|
  Banned.extend ban67 <|
  Banned.extend ban68 <|
  Banned.extend ban69 <|
  Banned.extend ban70 <|
  Banned.extend ban71 <|
  Banned.extend ban72 <|
  Banned.extend ban73 <|
  Banned.extend ban74 <|
  (fun _ h => False.elim (List.not_mem_nil h))

end P11
end Fan

namespace Fan.P11
def mark (q : ℕ) (d : Fin 3) : Mark :=
  match 3*q+d.val with
  | 0 => ⟨0,⟨1,1,0⟩,⟨0,1,0⟩⟩
  | 12 => ⟨2,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 22 => ⟨1,⟨-11,-5,9⟩,⟨-1,2,0⟩⟩
  | 26 => ⟨1,⟨-5,-11,-9⟩,⟨-2,0,1⟩⟩
  | 30 => ⟨2,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 42 => ⟨2,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 53 => ⟨1,⟨-5,-11,9⟩,⟨-2,0,-1⟩⟩
  | 55 => ⟨1,⟨-11,-5,-9⟩,⟨-1,2,0⟩⟩
  | 60 => ⟨2,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 73 => ⟨0,⟨2,2,-3⟩,⟨-1,0,-1⟩⟩
  | 74 => ⟨1,⟨1,1,15⟩,⟨0,1,0⟩⟩
  | 100 => ⟨1,⟨1,1,-15⟩,⟨0,1,0⟩⟩
  | 101 => ⟨0,⟨2,2,3⟩,⟨-1,0,1⟩⟩
  | 103 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 116 => ⟨0,⟨-1,-4,0⟩,⟨-1,0,0⟩⟩
  | 124 => ⟨1,⟨13,7,-3⟩,⟨-1,2,0⟩⟩
  | 144 => ⟨1,⟨13,7,3⟩,⟨-1,2,0⟩⟩
  | 161 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 186 => ⟨1,⟨7,13,-3⟩,⟨1,0,2⟩⟩
  | 191 => ⟨1,⟨7,13,3⟩,⟨1,0,-2⟩⟩
  | 196 => ⟨0,⟨-4,-1,0⟩,⟨0,-1,0⟩⟩
  | _ => ⟨0,⟨0,0,0⟩,⟨0,0,0⟩⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem checked : ∀ q : Fin atlas.size, ∀ d e : Fin 3, Test atlas rules mark q.val d e := by
  decide +kernel

end Fan.P11

namespace Fan.P11

theorem cone (three : Three) {n : ℕ} (hn : n%16=10) {t : ℤ} (ht : Shift t)
    (sp : Split (6*(n:ℤ)-t^2)) : Cone n t :=
  Checked.cone (A:=atlas) (rs:=rules) (lab:=mark) ⟨verified,banned,checked⟩
    three hn ht (fun _ f => initial sp f)

end Fan.P11

def Remaining10 := ∀ n : ℕ, n%16=10 → ∀ c : ℕ, Coeff c →
  ¬Wide.Five (6*(n:ℤ)-(required c)^2) →
  ¬Fan.P11.Split (6*(n:ℤ)-(required c)^2) → Cone n (required c)

theorem further (ho : OddCase) (hh : Remaining10) : Target ∧ CubeTarget := by
  refine closedReduction ho ?_
  intro n hn c hc h
  by_cases hs : Fan.P11.Split (6*(n:ℤ)-(required c)^2)
  · exact Fan.P11.cone OMAmo302465R1H1Legendre.legendre_three_squares hn
      (by unfold required Shift;split_ifs <;> simp) hs
  · exact hh n hn c hc h hs

end PowerEight
end

section
namespace PowerEight

namespace Fan

def minor (R : Mat) := R.a.x*R.b.y+R.a.y*R.b.x

def quat (a b c d : ℤ) : Mat :=
  ⟨⟨a^2+b^2-c^2-d^2,2*(b*c-a*d),2*(b*d+a*c)⟩,
   ⟨2*(b*c+a*d),a^2+c^2-b^2-d^2,2*(c*d-a*b)⟩,
   ⟨2*(b*d-a*c),2*(c*d+a*b),a^2+d^2-b^2-c^2⟩⟩

def adjustR (R : Mat) (u : Bool) : Mat :=
  if u then ⟨R.a,neg R.b,R.c⟩ else ⟨R.b,neg R.a,R.c⟩

def quart (a b : ℤ) := a^4+b^4-6*a^2*b^2
def change (a b c d : ℤ) := quart a d-quart b c

lemma adjustR_minor (a b c d : ℤ) (u : Bool) :
    minor (adjustR (quat a b c d) u) = -change a b c d := by
  cases u <;> simp [adjustR,minor,quat,neg,sm,change,quart] <;> ring

lemma adjustR_N (a b c d : ℤ) (u : Bool) (v : Vec) :
    N (act (adjustR (quat a b c d) u) v)=(a^2+b^2+c^2+d^2)^2*N v := by
  have h : N (act (adjustR (quat a b c d) u) v) = N (act (quat a b c d) v) := by
    cases u <;> simp [adjustR,N,dot,act,neg,sm] <;> ring
  rw [h]
  simp only [quat,N,act,dot];ring

def Diagonal (p : ℤ) (R : Mat) :=
  Dvd 3 (sub R.a ⟨p,0,0⟩) ∧ Dvd 3 (sub R.b ⟨0,p,0⟩) ∧ 3∣R.c.x ∧ 3∣R.c.y

def Turns (p : ℤ) :=
  ∃ R : Mat, (∀ v, N (act R v)=p^2*N v) ∧ Diagonal p R ∧ minor R<0

def MatchQ (p a b c d : ℤ) :=
  p=a^2+b^2+c^2+d^2 ∧ 0<change a b c d ∧
  ((a%3=0 ∧ b%3≠0 ∧ c%3=0 ∧ d%3=0) ∨ (a%3≠0 ∧ b%3=0 ∧ c%3=0 ∧ d%3=a%3))

instance (p a b c d : ℤ) : Decidable (MatchQ p a b c d) := by unfold MatchQ;infer_instance

theorem MatchQ.turns {p a b c d : ℤ} (h : MatchQ p a b c d) : Turns p := by
  rcases h with ⟨rfl,h,u⟩
  let k := decide (a%3=0)
  refine ⟨adjustR (quat a b c d) k,adjustR_N a b c d k,?_,by rw [adjustR_minor];omega⟩
  rcases u with ⟨ha,hb,hc,hd⟩|⟨ha,hb,hc,hd⟩
  · simp [k,ha,adjustR,quat,Diagonal,Dvd,neg,sm,sub]
    all_goals simp only [Int.dvd_iff_emod_eq_zero,sq,Int.add_emod,Int.sub_emod,Int.mul_emod,Int.neg_emod,Int.emod_emod,ha,hc,hd] <;>
      rcases (show b%3=1 ∨ b%3=2 by omega) with g|g <;> norm_num [g]
  · simp [k,ha,adjustR,quat,Diagonal,Dvd,neg,sm,sub]
    all_goals simp only [Int.dvd_iff_emod_eq_zero,sq,Int.add_emod,Int.sub_emod,Int.mul_emod,Int.neg_emod,Int.emod_emod,hb,hc,hd] <;>
      rcases (show a%3=1 ∨ a%3=2 by omega) with g|g <;> norm_num [g]

end Fan

namespace Fan

def signs (s t : ℤ) (v : Vec) : Vec := ⟨s*v.x,t*v.y,v.z⟩
def flipR (R : Mat) (s t : ℤ) (v : Vec) := signs s t (act R (signs s t v))

theorem signs_N {s t : ℤ} (hs : s^2=1) (ht : t^2=1) (v : Vec) :
    N (signs s t v)=N v := by
  simp only [N,dot,signs]
  linear_combination v.x^2*hs+v.y^2*ht

lemma dot_3 {r : Vec} (h : Dvd 3 r) (v : Vec) : (3:ℤ) ∣ dot r v :=
  dvd_add (dvd_add (dvd_mul_of_dvd_left h.1 _) (dvd_mul_of_dvd_left h.2.1 _))
    (dvd_mul_of_dvd_left h.2.2 _)

theorem flip_frame {R : Mat} {p m z : ℤ} {v : Vec} (h : Diagonal p R)
    (L : ∀ v, N (act R v)=p^2*N v) (hz : z%3≠0) (f : Fr m z (sm p v)) {s t : ℤ}
    (hs : s^2=1) (ht : t^2=1) : Fr m z (flipR R s t v) := by
  have hx := dot_3 h.1 (signs s t v)
  have hy := dot_3 h.2.1 (signs s t v)
  rw [dot_sub] at hx hy
  have ha := dvd_mul_of_dvd_right hx s
  have hb := dvd_mul_of_dvd_right hy t
  rw [mul_sub,show s*dot ⟨p,0,0⟩ (signs s t v)=p*v.x by
    simp only [dot,signs];linear_combination (p*v.x)*hs] at ha
  rw [mul_sub,show t*dot ⟨0,p,0⟩ (signs s t v)=p*v.y by
    simp only [dot,signs];linear_combination (p*v.y)*ht] at hb
  have hu : N (flipR R s t v)=N (sm p v) := by
    rw [flipR,signs_N hs ht,L,signs_N hs ht,N,N,dot_sm,dot_right]
    ring
  have eq := f.norm
  have i := f.a3
  have j := f.b3
  have k := f.e3
  simp only [sm] at eq i j k
  refine ⟨?_,?_,?_,?_⟩
  · simp only [N,dot,sm] at hu
    linear_combination hu+eq
  · change s*dot R.a (signs s t v)%3=z%3
    omega
  · change t*dot R.b (signs s t v)%3=z%3
    omega
  · change dot R.c (signs s t v)%3=0
    have h0 : p%3≠0 := by
      by_contra h0
      have hi : (p*v.x)%3=0 := by rw [Int.mul_emod,h0];simp
      have hj : (p*v.y)%3=0 := by rw [Int.mul_emod,h0];simp
      omega
    have q : Prime (3:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    have d := (q.dvd_or_dvd (show (3:ℤ)∣p*v.z by omega)).resolve_left (by omega)
    exact Int.dvd_iff_emod_eq_zero.mp (dvd_add
      (dvd_add (dvd_mul_of_dvd_left h.2.2.1 _) (dvd_mul_of_dvd_left h.2.2.2 _))
      (dvd_mul_of_dvd_right d _))

def score (v : Vec) := v.x*v.y
lemma average (R : Mat) (v : Vec) :
    score (flipR R 1 1 v) + score (flipR R 1 (-1) v) +
    score (flipR R (-1) 1 v) + score (flipR R (-1) (-1) v) = 4 * minor R * score v := by
  simp only [flipR,signs,act,dot,minor,score]
  ring

lemma positive {v : Vec} {m z : ℤ} (h : AllBad m z) (f : Fr m z v) (hz : z%3≠0) :
    0<score v := by
  have a := f.a3
  have b := f.b3
  have H : ¬(v.x<0 ∧ v.y>0 ∨ v.x>0 ∧ v.y<0) :=
    fun g => (h v f).1 (angle_of_cross g (by omega) (by omega) f.e3)
  unfold score
  rcases (show 0<v.x ∧ 0<v.y ∨ v.x<0 ∧ v.y<0 by omega) with ⟨u,w⟩|⟨u,w⟩
  · exact mul_pos u w
  · exact mul_pos_of_neg_of_neg u w

theorem Turns.escape {m z p : ℤ} {v : Vec} (h : Turns p)
    (hz : z%3≠0) (no : AllBad m z) (f : Fr m z (sm p v)) : False := by
  obtain ⟨R,L,k,g⟩ := h
  have b := positive no f hz
  have B : 0<score v := pos_of_mul_pos_right
    (show 0<p^2*score v by convert b using 1;simp only [sm,score];ring) (sq_nonneg _)
  have neg := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by decide : (0:ℤ)<4) g) B
  rw [← average] at neg
  have d (s t : ℤ) (hs : s^2=1) (ht : t^2=1) : 0<score (flipR R s t v) :=
    positive no (flip_frame k L hz f hs ht) hz
  exact (not_lt_of_ge (le_of_lt (add_pos (add_pos (add_pos (d 1 1 rfl rfl)
    (d 1 (-1) rfl (by decide))) (d (-1) 1 (by decide) rfl)) (d (-1) (-1) (by decide) (by decide))))) neg
end Fan

namespace Fan

lemma change_pos {a b c d : ℤ} (h : 6*(b^2+c^2+d^2)<a^2) : 0<change a b c d := by
  have q : 0<a^2 := by nlinarith [sq_nonneg b,sq_nonneg c,sq_nonneg d]
  have x : b^2≤a^2 := by nlinarith [sq_nonneg c,sq_nonneg d]
  have y : c^2≤a^2 := by nlinarith [sq_nonneg b,sq_nonneg d]
  have h1 := mul_lt_mul_of_pos_right h q
  unfold change quart
  nlinarith only [h1,mul_le_mul_of_nonneg_right x (sq_nonneg b),
    mul_le_mul_of_nonneg_right y (sq_nonneg c),sq_nonneg (b*c),
    sq_nonneg (a*b),sq_nonneg (a*c),sq_nonneg (d^2)]

lemma chooseMatch {p a i j k : ℤ} (hp : p%3≠0) (h : p=a^2+i^2+j^2+k^2)
    (hl : 6*(p-a^2)<a^2) (hr : (p-a^2)%3=1) : Turns p := by
  have go (x y z : ℤ) (hx : x%3≠0) (hy : y%3=0) (hz : z%3=0)
      (e : p=a^2+x^2+y^2+z^2) : Turns p := by
    by_cases ha : a%3=0
    · exact MatchQ.turns (a:=a) (b:=x) (c:=y) (d:=z)
        ⟨e,change_pos (by linarith),Or.inl ⟨ha,hx,hy,hz⟩⟩
    have u : ∃ w : ℤ, w^2=x^2 ∧ w%3=a%3 := by
      by_cases q : x%3=a%3
      · exact ⟨x,rfl,q⟩
      · exact ⟨-x,neg_sq _,by omega⟩
    obtain ⟨w,hw,hw'⟩ := u
    exact MatchQ.turns (a:=a) (b:=y) (c:=z) (d:=w)
      ⟨by linarith,change_pos (by linarith),Or.inr ⟨ha,hy,hz,hw'⟩⟩
  have u := sq_three i
  have v := sq_three j
  have w := sq_three k
  have g : (i%3≠0 ∧ j%3=0 ∧ k%3=0) ∨ (j%3≠0 ∧ k%3=0 ∧ i%3=0) ∨
      (k%3≠0 ∧ i%3=0 ∧ j%3=0) := by omega
  rcases g with ⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩
  · exact go i j k x y z h
  · exact go j k i x y z (by linarith)
  · exact go k i j x y z (by linarith)

lemma remThree {p a : ℕ} (hp : p%3≠0) (hp3 : p%3=1 ↔ a%3=0) :
    ((p:ℤ)-(a:ℤ)^2)%3=1 := by
  rcases sq_three (a:ℤ) with ⟨h,k⟩|⟨h,k⟩ <;> omega

lemma remFour {p a : ℕ} (ho : p%2=1) (al : a^2≤p) (hp2 : p%4=1 ↔ a%2=0) :
    (p-a^2)%4=1 ∨ (p-a^2)%4=2 := by
  have s := sq_four (a:ℤ)
  have ea : (↑(p-a^2):ℤ)=(p:ℤ)-(a:ℤ)^2 := by rw [Nat.cast_sub al,Nat.cast_pow]
  omega

lemma exFour {m : ℕ} (h : m%4=1 ∨ m%4=2) : ∀ j k : ℕ, m ≠ 4^j*(8*k+7) := by
  rintro (_|j) k e
  · simp at e;omega
  · have g : 4∣m := ⟨4^j*(8*k+7),by rw [e,pow_succ'];ring⟩
    omega

theorem from_near (three : Three) {p a : ℕ} (hp : p%3≠0) (ho : p%2=1)
    (al : a^2≤p) (hp3 : p%3=1 ↔ a%3=0) (hp2 : p%4=1 ↔ a%2=0)
    (bound : 6*((p:ℤ)-(a:ℤ)^2)<(a:ℤ)^2) : Turns p := by
  have ea : (↑(p-a^2):ℤ)=(p:ℤ)-(a:ℤ)^2 := by rw [Nat.cast_sub al,Nat.cast_pow]
  have r3 := remThree hp hp3
  obtain ⟨x,y,z,e⟩ := three _ (exFour (remFour ho al hp2))
  have u : (x:ℤ)^2+y^2+z^2=(p:ℤ)-(a:ℤ)^2 := by rw [← ea];exact_mod_cast e
  exact chooseMatch (a:=a) (i:=x) (j:=y) (k:=z) (by omega) (by linarith) bound r3

theorem turns_large (three : Three) (p : ℕ) (hp : p%3≠0) (ho : p%2=1)
    (big : 6561≤p) : Turns p := by
  have ex : ∃ i : ℕ, i<6 ∧ (p%3=1 ↔ i%3=0) ∧ (p%4=1 ↔ i%2=0) := by
    by_cases m : p%3=1 <;> by_cases n : p%4=1
    · exact ⟨0,by omega⟩
    · exact ⟨3,by omega⟩
    · exact ⟨2,by omega⟩
    · exact ⟨1,by omega⟩
  obtain ⟨i,hi,hi3,hi2⟩ := ex
  let r := Nat.sqrt p
  have low : r^2≤p := by rw [sq];exact Nat.sqrt_le p
  have high : p<(r+1)^2 := by rw [sq];exact Nat.lt_succ_sqrt p
  have r0 : 81≤r := by nlinarith only [high,big]
  let a := r-((r+6-i)%6)
  have a3 : a%3=i%3 := by unfold a;omega
  have a2 : a%2=i%2 := by unfold a;omega
  have a0 : a≤r ∧ r≤a+5 := by unfold a;omega
  have al : a^2≤p := le_trans (Nat.pow_le_pow_left a0.1 2) low
  have ah : p<(a+6)^2 := lt_of_lt_of_le high (Nat.pow_le_pow_left (by omega) 2)
  have bound : 6*((p:ℤ)-(a:ℤ)^2)<(a:ℤ)^2 := by
    have a76 : (76:ℤ)≤a := by omega
    have hf : (p:ℤ)<((a:ℤ)+6)^2 := by exact_mod_cast ah
    nlinarith only [a76,hf]
  exact from_near three hp ho al (by rw [a3];exact hi3) (by rw [a2];exact hi2) bound
end Fan

namespace Fan

def outlier (p : ℕ) := p=1 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=31 ∨ p=41 ∨ p=55 ∨ p=107
instance (p : ℕ) : Decidable (outlier p) := by unfold outlier;infer_instance

def quatData : ℕ := 0x5f1226831950b3988603a0cc308ce5e1e267b0093b2d7c600a0c05424e59120e83195033970486a0c05414e5b1e1a7b01b1b2d88486a0c0308ce65120e8348f1739a0303a0c03c74e611e1a7b189392d70480a0c00ca4e5f120e8318f1b3988480a0c0189ce5e1e0e7b0033b2d7c306a0cc482ce59060e83183273970303a0c0483ce6d0c0e7b49b092d88303a0c0009ce65060e8318f17397c300a0c0482ce6a120e7b015272d70180a0c02484e5f060e8348f0b3988180a0c0480ce5e12267b01b0f2d7c000a0c0306ce61180e7b1832339786009ec61884e5b121a7b01b0b2d603069ec0008ce6712027b18f0f39406069ac02474e61121a7b01b032da09069ac00c84e64120e7b18f0b39603009ec63054e5e120e7b009332d903069ec03c24e6112027b18f0339783069ec03c14e5b0c0e7b18c2f2d600009ec63044e6706027b1891739903009ec00c74e610c0e7b498032d783009ec0303ce64060e7b1831b39709009ac02454e5e060e7b003332d900009ec0006ce6106027b4890339780009ec0185ce621e266b0092f2d7060c9ac0300ce681e0e6b18317398860c9acc2424e651e1a6b00f272d586069ac0005ce591e026b1890b39b83069ac00c54e5f1e1a6b015172d400009ac02424e5c1e0e6b1890339a06069ac02414e621e0e6b0032f2db83009ac00c44e5f1e026b1830f397878c98c0182ce530c0e6b00f232da06009ac0003ce59180e6b1830b39706069ac0180ce56120e6b0150f2d886069ac0002ce5c12266b1830339583069ac00c14e6212266b0150b2d706009ac0000ce5f180e6b195052d886009acc48bc865121a6b015032da03069ac018a4b5912026b18f1d2d9078698c04854b5f121a6b183292d7878698c048bc85c120e6b186272da03009ac000a4b62120e6b00f1b2d703069ac04844b5f12026b1920f2d883069acc4824b650c0e6b003272da00009acc4814b5906026b1920b2d703009ad83044b5f0c0e6b00f172d883009ac04824b5c060e6b192032d8460698c04814b62060e6b18c1b2d700009ac024d485f06026b30f0f2d880009ad83024b5f2a0e53003232d8460098c01884b67120e631891d2d9048698cc3054b6b1e265300f0f2d7848698cc1874b5b120e6330f032d6030398c00084b531e0e5300f0b2d9048098c03054b61120e6318f052d7848098c01874b71120e5300f032d8430698c018cc867060e631831d2d9030398c03044b591e2653009172d7830398c00074b5b060e63189152d8430098cc3014b651e26530031b2d9018098cc1854b61060e63186172d7818098c03024b5f1e265318c032d8400098c03014b612a024b3090b2d7c60c94c01854b591e0e53003172d7078694c018bc8671e324b183152d8878694c630a48651e0e530090b2d5860394c00054b5b1e324b189052d7078094cc1824b5f1e0e53009032d8878094cc1814b611e324b1860b2da060394c00044b591226530030f2d9460694c01824b551e024b186032d6460094c01814b651226530030b2d7c60694cc308c8641e264b183052d7060394c00024b5f122653003032d8860394c00014b581e0e4b1922f157c60094c0308c859120e5348f17217048694c03c748671e024b19b15158848694c00ca4865120e5318f1b21a030394c0189c8641e0e4b31b0f157048094cc482c85f120e5318327218848094c0483c8611e024b31b0b157c30694c0009c859060e5318f17217030394c0482c867180e4b18935158830394c02484865060e5348f0b217c30094c0480c86412264b19b05157018094c0306c85f060e5318323218818094c61884861180e4b18f2d157c00094c0008c85b121a4b18f0f216030692c0247486712024b18335157890f8cc00c84861121a4b18f0b21406008ec63054864120e4b18633156030092c03c2485e120e4b18f03219030692c03c1486112024b1951d157830692c6304485b0c0e4b18917216000092c00c7486706024b19223159030092c0303c8610c0e4b1831b217830092c02454864060e4b315171590a808cc0006c85e060e4b48903219000092c0185c86106024b1862f157800092c0300c8651e1a3b1831721586068ecc24248591e023b1951515b83068ec0005c85f1e1a3b1890b21400008ec00c5485c1e0e3b3150f15a06068ec024248621e0e3b1890321b83008ec0241485f1e023b1832d15849068cc00c448530c0e3b1830f21a06008ec0182c859180e3b3150315706068ec0003c856120e3b1830b21886068ec0180c85c12263b1950515583068ec0002c86212263b1830321706008ec00c1485f180e3b18f1d15886008ec0000c865121a3b1832915a03068ec648b425912023b1862715787868cc000a455f121a3b00f1b15a86038cc0484455c120e3b1920f15a03008ecc4824562120e3b0032715703068ecc481455f12023b1920b15883068ed830445650c0e3b00f1715a00008ec0482455906023b1920315703008ec0481455f0c0e3b18c1b15883008ec618d425c060e3b30f0f15906038cd83024562060e3b0032315700008ec0188455f06023b1891d15880008ecc3054567120e3300f0f15904868ccc18745531e0e2330f0315784868cc0008455b120e3300f0b15603038cc03054571120e2318f0515904808cc01874561120e3300f0315784808cc000cc2591e26231831d15843068cc03044567060e330091715903038cc000745651e26231891515783038ccc301455b060e330031b15843008ccc185455f1e26231861715901808cc03024561060e3318c0315781808cc030145591e0e233090b15840008cc0185456124261b00317158878688c000bc2651e0e2318315155860388cc24a4267240e1b0090b157078088c0005455f1e0e2318905158878088cc182455b240e1b0090315a060388cc18145591226231860b159460688c00044561240e1b0030f156460088c0182456512262318603157c60688c0181455e1e261b0030b157060388c0308c25f12262318305158860388c0002455b1e1a1b00303157c60088c00014559120e2318f1b097048688c0189c2611e1a1b01b0efd8848688cc482c265120e231832709a030388c0483c25e1e0e1b01b0afd7048088c0009c25f120e2318f17098848088c0482c26d0c0e1b01b02fd7c30688c02484259060e2348f0b097030388c0480c26a120e1b00932fd8830388c0306c265060e2318323097c30088c6188425e12261b18c2efd7018088c0008c25f060e2318f0f098818088c0247425b121a1b49802fd7c00088c00c8426712021b18f0b09a090082c63054261121a1b00332fd7090682c03c24264120e1b18f03096030086c03c1425e120e1b0092efd9030686c6304426112021b18917097830686c00c7425b0c0e1b00f26fd6000086c0303c26706021b1831b099030086c024542610c0e1b01516fd7830086c0006c264060e1b48903098860c82c0185c25e060e1b0032efd9000086c0300c26106021b18317097800086cc242425f1e1a0b00f22fd4000082c0005c25c1e0e0b1890b09a060682c00c542621e0e0b0150efdb830082c0242425f1e020b18903099090380c024142530c0e0b0150afda060082c00c44259180e0b1830f097060682c0182c256120e0b01502fd8860682c0003c25c12260b1830b095830682c0180c26212260b18328fd7060082c0002c25f180e0b18303098860082c00c14265121a0b00f1afda030682c0000c25912020b1920efda860380cc4823f5f121a0b00326fd9078080cc4813f5c120e0b1920afda030082d83043f62120e0b00f16fd7030682c04823f5f12020b19202fd8830682c04813f650c0e0b18c1afda000082c00cd3c5906020b30f0efd7030082d83023f5f0c0e0b00322fd8830082c01883f5c060e0b1891cfd7860380cc3053f62060e0b00f0efd7000082cc1873f5f06020b30f02fd8800082c00083f71120df300f0afd7848680c03053f5b120e0318f04fd6030380c01873f591e25f300f02fd9048080c66013c61120e031831cfd7848080c03043f651e25f300916fd8430680c00073f67060e0318914fd9030380cc3013f5f1e25f30031afd7830380cc1853f5b060e0318616fd8430080c03023f591e0df318c02fd9018080c03013f61060e033090afd7818080c01853f651e0df300316fd8400080c00cb3c611e31eb18314fd707807cc024a3c5f1e0df30090afd887807cc00053f551e01eb18904fda06037ccc1823f591225f300902fd946067ccc1813f641e25eb1860afd646007cc00043f651225f30030efd7c6067cc01823f581e0deb18602fd706037cc01813f5f1225f30030afd886037cc0189bc671e01eb18304fd7c6007cc00023f59120df300302fd704867cc00013f641e0deb18f2ce5884867cc0009bc65120df318f16f1a03037cc0482bc611e01eb18334e5704807cc02483c5f120df348f0af1884807cc0480bc67180deb18632e57c3067cc0306bc59060df318322f1703037cc61883c641225eb1951ce5883037cc0008bc65060df318f0ef17c3007cc02473c61180deb19222e5701807cc00c83c5f060df318f0af1881807cc63053c671201eb31516e57c0007cc03c23c611219eb18f02f1a060c76c03c13c64120deb1862ee5603007ac63043c5e120deb18916f1903067ac00c73c611201eb19514e5783067ac0303bc5b0c0deb1831af1600007ac02453c670601eb3150ee5903007ac0006bc610c0deb48902f1783007ac0185bc64060deb1832ce5b830676c0300bc5e060deb18316f1900007acc2423c610601eb31502e5780007ac0005bc621e0ddb1890af1b830076c00c53c5f1e01db19504e57890374c02423c530c0ddb18902f1a060076c02413c59180ddb18f1ce57060676c00c43c56120ddb1830ef18860676c0182bc5c1225db18626e55830676c0003bc621225db1830af17060076c0180bc5f180ddb1920ee58860076c0002bc651219db18302f1a030676c00c13c591201db1920ae59078074c0000bc5f1219db00f16e57878074c0482395c120ddb19202e5a030076c04813962120ddb18c1ae57030676c6604365f1201db30f0ee58830676d830239650c0ddb00322e5a000076c018839590601db1891ce57030076cc305395f0c0ddb00f0ee58830076cc187395c060ddb30f02e58460074c00083962060ddb00f0ae57000076c0305395f0601db18f04e58800076c0187395b120dd300f02e56030374c630a36651e25c31831ce59048074c03043961120dd300916e57848074c0007395f1e25c318914e58430674cc3013967060dd30031ae59030374cc18539591e0dc318616e57830374c0302395b060dd318c02e58430074c030139651e0dc33090ae59018074c01853961060dd300316e57818074c0542365f1e0dc318314e58400074c05413661240dbb0090ae5a060370c000539591225c318904e59460670cc182395e1e25bb00902e56460070cc18139651225c31860ae57c60670c0004395b1e19bb0030ee57060370c0182395f1225c318602e58860370c018139611e19bb0030ae57c60070c0009b659120dc318304e57048670c0002395e1e0dbb00302e58848670c00013965120dc348f0ad9a030370c0480b66d0c0dbb00332cd7048070c0306b65f120dc318322d98848070c6188366a120dbb0092ecd7c30670c0008b659060dc318f0ed97030370c0247365e1225bb00f26cd8830370c00c83665060dc318f0ad97c30070c6305365b1219bb01516cd7018070c03c2365f060dc318f02d98818070c03c136611219bb0032ecd7c00070c63043664120dbb18916d9603006ec00c7365e120dbb00f22cd903066ec0303b6611201bb1831ad9783066ec0245365b0c0dbb0150ecd600006ec0006b6670601bb48902d9903006ec0185b6610c0dbb0150acd783006ec0300b664060dbb18316d9a06066acc242365e060dbb01502cd900006ec0005b6610601bb1890ad9780006ec00c536530c0dab18328cda06006ac02423659180dab18902d9706066ac02413656120dab00f1acd886066ac00c4365c1225ab1830ed9583066ac0182b6621225ab00326cd706006ac0003b65f180dab1830ad9886006ac0180b6651219ab00f16cda03066ac0002b6591201ab18302d97878068c00c1365f1219ab18c1acd6060368c0000b65c120dab30f0ecda03006ad83023362120dab00322cd703066ac0188335f1201ab1891ccd883066acc30533650c0dab00f0ecda00006acc18733590601ab30f02cd703006ac0008335f0c0dab00f0acd883006ac0305335c060dab18f04cd9048668c01873362060dab00f02cd700006acc24a305f0601ab1831ccd880006ac0304335f1e259300916cd9048068c00073361120da318914cd7848068cc30133591e0d930031acd8430668cc1853367060da318616cd9030368c030233651e0d9318c02cd7830368c0301335b060da33090acd8430068c0185335f1e0d9300316cd9018068c03c73061060da318314cd7818068c00ca30591225930090acd8400068c000533581e0d8b18904cd6460064cc182336512259300902cd7c60664cc18133671e018b1860acd7060364c0004335f1225930030ecd8860364c018233641e0d8b18602cd7c60064c01813359120d930030acd7048664c0480b0611e018b18304cd8848664c00023365120d9300302cda030364c00013367180d8b1862eb57048064c0008b05f120d9318f0ec18848064c0247306412258b19514b57c30664c00c83059060d9318f0ac17030364c63053061180d8b3150eb58830364c03c23065060d9318f02c17c30064c03c1306712018b1832cb57018064c6304305f060d9318916c18818064c00c73064120d8b31502b57c00064c0303b05e120d8b1831ac19030662c0245306112018b19504b57830662c0006b05b0c0d8b48902c16000062c0185b06706018b18f1cb59030062c0300b0610c0d8b18316c17830062cc2423064060d8b18626b56c60c5cc0005b05e060d8b1890ac19000062c00c5306106018b1920eb57800062c02423056120d7b18902c1886065ec0241305c12257b1920ab5583065ec00c4306212257b1830ec1706005ec0182b05f180d7b19202b5886005ec0003b06512197b1830ac1a03065ec0180b05912017b30f0eb5606035cc0002b05f12197b18302c16c6065cc00c1305c120d7b1891cb5a03005ec0000b062120d7b00f0eb5703065ecc1872d5f12017b30f02b5883065ec00082d650c0d7b00f0ab5a00005ec03052d5906017b18f04b5703005ec01872d5f0c0d7b00f02b5883005ec024a2a5c060d7b1831cb5784865cc03042d62060d7b00916b5700005ec00072d5f06017b18914b5880005ecc3012d61120d730031ab5784805ccc1852d651e0d6318616b5843065cc03022d67060d7318c02b5903035cc03012d5f1e0d633090ab5783035cc01852d5b060d7300316b5843005ccc482aa5912256318314b5901805cc0483aa61060d730090ab5781805cc00052d6512256318904b5840005ccc1822d611e195b00902b57060358cc1812d5f1225631860ab58860358c00042d5e1e0d5b0030eb57c60058c01822d59120d6318602b57048658c01812d6d0c0d5b0030ab58848658c0008aa65120d6318304b5a030358c00022d6a120d5b00302b57048058c00012d5f120d6318f0aa98848058c63052a5e12255b0150e9d7c30658c03c22a59060d6318f02a97030358c03c12a5b12195b0150a9d8830358c63042a65060d6318916a97c30058c00c72a6112195b015029d7018058c0303aa5f060d631831aa98818058c02452a5e120d5b183289d7c00058c0006aa6112015b48902a97830656c0185aa5b0c0d5b00f1a9d6000056c0300aa6706015b18316a99030056cc2422a610c0d5b003269d7830056c0005aa64060d5b1890aa97060652c00c52a5e060d5b00f169d9000056c02422a6106015b18902a97800056c02412a6212254b18c1a9d7060052c00c42a5f180d4b1830ea98860052c0182aa6512194b003229da030652c0003aa5912014b1830aa96c60650c0180aa5f12194b00f0e9d9c60050c0002aa5c120d4b18302a9a030052c00c12a62120d4b00f0a9d7030652c0000aa5f12014b18f049d8830652c018727650c0d4b00f029da000052c0541245906014b1831c9d7030052c0304275f0c0d4b009169d8830052c0007275c060d4b189149d6030350cc3012762060d4b0031a9d7000052cc185275f06014b186169d8800052c0302275f1e0d3318c029d8430650c03012767060d433090a9d9030350c01852759122533003169d7830350c0482a45b060d43183149d8430050c024824651225330090a9d9018050c00052761060d43189049d7818050cc182275f122533009029d8400050cc18127611e012b1860a9d7c6004cc00042759120d330030e9d704864cc01822767180d2b186029d884864cc01812765120d330030a9da03034cc6305246412252b183049d704804cc0002275f120d33003029d884804cc00012761180d2b18f1c857c3064cc63042459060d331891691703034cc00c7246712012b1862685883034cc0303a465060d331831a917c3004cc02452464120d2b1920e85701804cc0006a45f060d334890291881804cc0185a46112012b1920a857c0004cc0300a45b0c0d2b1831691600004acc242246706012b1920285903004ac0005a4610c0d2b1890a91783004ac00c52464060d2b30f0e855830646c0242245e060d2b1890291900004ac0241246106012b1891c85780004ac00c4246512191b1830e91a030646c0182a45912011b30f02859c60044c0003a45f12191b1830a918460644c0180a45c120d1b18f0485a030046c0002a462120d1b18302917030646c00c1245f12011b1831c858830646c0000a4650c0d1b0091685a000046c0007215906011b18914857030046cc301215f0c0d1b0031a858830046cc185215c060d1b18616859048044c03022162060d1b18c02857000046c0301215f06011b3090a858800046c01852167060d1300316859030344c03069e6512250318314857830344c61881e5b060d130090a858430044c0005215f12250318904859018044cc1822161060d1300902857818044cc1812159120d031860a858400044c0004216a120cfb0030e858848640c01822165120d031860285a030340c0181215e1224fb0030a857048040c63041e5f120d0318304858848040c0002215b1218fb00302857c30640c00012159060d031831a797030340c02451e611218fb00f166d8830340c00069e65060d0348902797c30040c01859e5e120cfb18c1a6d7018040c03009e5f060d0318316798818040cc2421e5b0c0cfb003226d7c00040c00059e670600fb1890a79903003ec00c51e610c0cfb00f0e6d783003ec02421e64060cfb1890279886003ac02411e5e060cfb00f0a6d900003ec00c41e610600fb1830e79780003ec01829e5f1218eb00f026d9060338c00039e5c120ceb1830a79a03003ac01809e62120ceb009166d703063ac00029e5f1200eb1830279883063ac00c11e650c0ceb0031a6da00003ac00009e590600eb186166d703003ac03021b5f0c0ceb18c026d883003ac03011b5c060ceb3090a6d7848038c01851b62060ceb003166d700003ac0247185f0600eb183146d880003ac00c8185f1224d30090a6d7830338c00051b5b060ce3189046d8430038cc1821b59120cd3009026d9018038cc1811b61060ce31860a6d7818038c00041b65120cd30030e6d8400038c01821b61180ccb186026d7048034c01811b5f120cd30030a6d8848034c024518671200cb183046d7c30634c00021b59060cd3003026d7030334c00011b64120ccb1891c558830334c03009865060cd318316617c30034cc24218611200cb30f02557018034c0005985f060cd31890a618818034c00c518670600cb18f04557c00034c024218610c0ccb18902617830032c02411864060ccb1831c55906032cc00c4185e060ccb1830e619000032c018298610600cb18914557800032c00039862120cbb1830a61703062ec0180985f1200bb1861655883062ec000298650c0cbb1830261a00002ec00c118590600bb3090a55703002ec0000985f0c0cbb0031655883002ec03c2125c060cbb1831455843062cc03c11262060cbb0090a55700002ec0005155f0600bb1890455880002ecc182155b060cb30090255843002ccc1811565120ca31860a55901802cc00041561060cb30030e55781802cc0182155f120ca31860255840002cc0181156112189b0030a557c30628c03009259060ca318304557030328c0002155e120c9b00302558830328c00011565060ca31890a497c30028c00c5125b0c0c9b009163d7018028c0242125f060ca318902498818028c024112610c0c9b0031a3d7c00028c00c41264060c9b1830e499048620c0182925e060c9b18c023d9000026c0003926106009b1830a497800026c018092650c0c8b003163d9048020c0002925906008b18302497030022c00c1125f0c0c8b0090a3d8830022c0000925c060c8b189043d9030320cc1820f62060c8b009023d7000022cc1810f5f06008b1860a3d8800022c00040f5f120c730030e3d9018020c01820f61060c83186023d7818020c01810f5e120c6b0030a3d8400020c00c50c6112006b183043d883031cc00020f65060c73003023d7c3001cc00010f5c120c5b1861a0d701801cc00c40c5f060c731830e31881801cc01828c64060c6b189140d7c0001cc00038c5e060c6b1830a31900001ac01808c6106006b1860e25780001ac00028c5f0c0c5b18302318830016c00c10c5c060c5b1860a257830314c00008c62060c5b0030e257000016c0182095f06005b18602258800016c01810961060c530030a257818014c00c4060000000318304258400014c000209610c0c3b00302258430608c0001095f060c431830a198818010c0180865e060c3b0030e0d7c00010c000286610600380000001780000ec00c10662060c2b0030a0c0000000c0000865f0600280000001880000ac00c2005f060c13003020d8400008c00010300000000000000000000000000000
def qentry (i : ℕ) := quatData >>> (29*i)
def pack (p i : ℕ) := MatchQ p (i%128:ℕ) (i / 128 %128:ℕ) (i / 16384 %128:ℕ)
  ((i / 2097152 %256:ℕ) - (96:ℤ))

instance (p i : ℕ) : Decidable (pack p i) := by unfold pack;infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cover_small : ∀ i : Fin 1094,
    (outlier (6*i.val+1) ∨ pack (6*i.val+1) (qentry (2*i.val))) ∧
    (outlier (6*i.val+5) ∨ pack (6*i.val+5) (qentry (2*i.val+1))) := by decide +kernel

theorem all_turns (three : Three) {p : ℕ} (hp : p%3≠0) (ho : p%2=1)
    (ex : ¬outlier p) : Turns p := by
  by_cases h : 6561≤p
  · exact turns_large three p hp ho h
  let j : Fin 1094 := ⟨p/6,by omega⟩
  have u := cover_small j
  rcases (show p=6*j.val+1 ∨ p=6*j.val+5 by unfold j;dsimp;omega) with hx|hx
  · rw [← hx] at u
    exact MatchQ.turns (u.1.resolve_left ex)
  · rw [← hx] at u
    exact MatchQ.turns (u.2.resolve_left ex)

end Fan

namespace Fan
def coversFactor (p : ℤ) (L : List Mat) (C : Cover) :=
  (∀ i : Fin L.length, Rotation p (L.get i)) ∧ Covers L C
instance (p : ℤ) (L : List Mat) (C : Cover) : Decidable (coversFactor p L C) := by
  unfold coversFactor;infer_instance

def Escape (p : ℤ) := ∀ {m z : ℤ} {v : Vec}, z%3≠0 → AllBad m z → Fr m z (sm p v) → False

theorem small_escape {p : ℤ} {L : List Mat} {C : Cover} (check : coversFactor p L C)
    (hp : 0<p) (h : p%3≠0) : Escape p := by
  intro m z v _ no f
  apply eliminates check.2 (no _ f)
  intro R hr
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr
  have d : Dvd p (act (L.get i) (sm p v)) := by
    rw [act_sm]
    exact ⟨dvd_mul_right _ _,dvd_mul_right _ _,dvd_mul_right _ _⟩
  obtain ⟨w,g,e⟩ := f.rotate (check.1 i) h d
  rw [e]
  exact (no w g).scale hp

end Fan

namespace Fan
def sel5 : List Mat := [⟨⟨-4,-3,0⟩,⟨3,-4,0⟩,⟨0,0,5⟩⟩,⟨⟨-4,0,-3⟩,⟨0,5,0⟩,⟨3,0,-4⟩⟩,⟨⟨-4,0,3⟩,⟨0,5,0⟩,⟨-3,0,-4⟩⟩]
def selC5 : Cover := ⟨(.split 5 (.split 11 (.stop 192 321 834 192) (.stop 1152 129 5700 5062)) (.stop 1152 129 5698 5060)),
(.split 8 (.split 3 (.stop 1216 1153 130 901) (.stop 256 193 3141 256)) (.stop 192 1858 3139 192)),
(.split 4 (.stop 0 321 578 0) (.stop 2 324 583 2)),
(.split 4 (.stop 0 321 578 0) (.stop 3 324 583 3)),
(.split 1 (.stop 0 578 323 0) (.stop 128 1 66 837)),
(.split 1 (.stop 0 1 322 195) (.stop 640 129 10818 3779)),
(.split 0 (.stop 0 578 323 0) (.stop 128 1 66 837)),
(.split 0 (.stop 0 1 322 195) (.stop 640 129 10818 3779))⟩
theorem esc5 : Escape 5 := small_escape (L:=sel5) (C:=selC5) (by decide +kernel) (by decide) (by decide)
def sel7 : List Mat := [⟨⟨-2,-6,-3⟩,⟨-3,-2,6⟩,⟨-6,3,-2⟩⟩,⟨⟨-2,-6,3⟩,⟨-3,-2,-6⟩,⟨6,-3,-2⟩⟩,⟨⟨-2,-3,-6⟩,⟨-6,-2,3⟩,⟨-3,6,-2⟩⟩,⟨⟨-2,3,-6⟩,⟨6,-2,-3⟩,⟨-3,-6,-2⟩⟩,⟨⟨-2,6,-3⟩,⟨3,-2,-6⟩,⟨-6,-3,-2⟩⟩,⟨⟨-2,6,3⟩,⟨3,-2,6⟩,⟨6,3,-2⟩⟩]
def selC7 : Cover := ⟨(.split 15 (.stop 0 578 324 0) (.split 20 (.stop 20544 2945 12930 34883) (.split 19 (.stop 384 450 8007 384) (.stop 0 69 1739 0)))),
(.split 16 (.stop 192 385 898 1094) (.split 27 (.stop 2496 193 12419 7428) (.stop 512 6337 6211 512))),
(.split 4 (.split 2 (.stop 128 193 386 1283) (.stop 896 385 9795 4420)) (.stop 3 836 1734 3)),
(.split 9 (.split 0 (.stop 128 257 642 1283) (.stop 320 1 3523 1284)) (.stop 2 836 1734 2)),
(.split 11 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 0 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 10 (.stop 0 513 386 132) (.stop 320 1 1283 3524)),
(.split 2 (.stop 0 513 770 515) (.stop 448 2177 2179 16069))⟩
theorem esc7 : Escape 7 := small_escape (L:=sel7) (C:=selC7) (by decide +kernel) (by decide) (by decide)
def sel11 : List Mat := [⟨⟨-7,-6,-6⟩,⟨6,2,-9⟩,⟨6,-9,2⟩⟩,⟨⟨-7,6,-6⟩,⟨-6,2,9⟩,⟨6,9,2⟩⟩,⟨⟨-7,6,6⟩,⟨-6,2,-9⟩,⟨-6,-9,2⟩⟩,⟨⟨2,6,9⟩,⟨-6,-7,6⟩,⟨9,-6,2⟩⟩]
def selC11 : Cover := ⟨(.split 0 (.stop 0 1 259 580) (.split 18 (.stop 1984 65 20867 12036) (.stop 1024 1 1026 3))),
(.split 2 (.split 4 (.stop 1728 961 11906 2051) (.stop 129 1219 15432 129)) (.stop 256 1 642 3463)),
(.split 14 (.stop 0 961 323 0) (.stop 256 2049 1219 30917)),
(.split 9 (.stop 0 961 323 0) (.stop 2048 257 1218 30917)),
(.split 4 (.stop 0 769 322 196) (.stop 0 897 14021 4166)),
(.split 0 (.stop 0 513 770 3) (.stop 3200 1537 21058 26692)),
(.split 1 (.stop 0 1025 898 132) (.stop 1664 193 23171 30916)),
(.split 0 (.stop 0 1537 1282 3) (.stop 320 1 2051 5572))⟩
theorem esc11 : Escape 11 := small_escape (L:=sel11) (C:=selC11) (by decide +kernel) (by decide) (by decide)
def sel31 : List Mat := [⟨⟨-14,-27,-6⟩,⟨18,-14,21⟩,⟨-21,6,22⟩⟩,⟨⟨-14,-21,-18⟩,⟨-6,22,-21⟩,⟨27,-6,-14⟩⟩,⟨⟨-14,-18,-21⟩,⟨27,-14,-6⟩,⟨-6,-21,22⟩⟩,⟨⟨-14,-6,-27⟩,⟨-21,22,6⟩,⟨18,21,-14⟩⟩,⟨⟨-14,6,27⟩,⟨21,22,6⟩,⟨-18,21,-14⟩⟩]
def selC31 : Cover := ⟨(.split 5 (.split 24 (.stop 512 1 3139 17797) (.stop 89600 64897 65602 245956)) (.stop 6400 513 297538 27716)),
(.split 14 (.split 4 (.stop 832 1985 20866 51079) (.stop 12800 63939 87236 1882757)) (.stop 1792 10051 190405 176520)),
(.split 19 (.stop 0 1985 450 1283) (.stop 192 7042 1155 245957)),
(.split 17 (.stop 128 3329 5762 1475) (.stop 0 2113 29698 81285)),
(.split 1 (.stop 0 129 1922 2051) (.stop 4416 1 132867 118981)),
(.split 2 (.stop 0 6337 3586 131) (.stop 128 12929 630851 638788)),
(.split 0 (.stop 0 2817 3842 1283) (.stop 10112 2305 353090 115013)),
(.split 0 (.stop 0 3713 4738 2179) (.stop 640 1 3906 19781))⟩
theorem esc31 : Escape 31 := small_escape (L:=sel31) (C:=selC31) (by decide +kernel) (by decide) (by decide)
def sel41 : List Mat := [⟨⟨-40,-9,0⟩,⟨9,-40,0⟩,⟨0,0,41⟩⟩,⟨⟨-40,0,-9⟩,⟨0,41,0⟩,⟨9,0,-40⟩⟩,⟨⟨-31,-24,-12⟩,⟨-12,-4,39⟩,⟨-24,33,-4⟩⟩,⟨⟨-31,-24,12⟩,⟨-12,-4,-39⟩,⟨24,-33,-4⟩⟩,⟨⟨-31,12,24⟩,⟨24,-4,33⟩,⟨12,39,-4⟩⟩,⟨⟨-4,24,-33⟩,⟨12,-31,-24⟩,⟨-39,-12,-4⟩⟩]
def selC41 : Cover := ⟨(.split 8 (.split 24 (.split 29 (.stop 57600 57281 1282 71939) (.stop 38336 168962 130307 430277)) (.stop 384 3009 514 215109)) (.stop 2496 3649 44548 259717)),
(.split 8 (.stop 0 129 1027 710) (.stop 192 5698 23875 192)),
(.split 12 (.stop 0 513 1154 2179) (.stop 2688 257 120642 26180)),
(.split 17 (.stop 0 577 450 2692) (.stop 2816 65 52418 154755)),
(.split 9 (.stop 0 3777 3202 2563) (.stop 8448 5697 860613 8448)),
(.split 1 (.stop 0 385 3010 2499) (.stop 5632 513 718914 251843)),
(.split 9 (.stop 0 1473 2050 2563) (.stop 0 23876 16453 0)),
(.split 0 (.stop 0 385 3010 2499) (.stop 5632 513 718914 251843))⟩
theorem esc41 : Escape 41 := small_escape (L:=sel41) (C:=selC41) (by decide +kernel) (by decide) (by decide)
def sel55 : List Mat := [⟨⟨-35,-42,-6⟩,⟨-30,19,42⟩,⟨-30,30,-35⟩⟩,⟨⟨-35,-42,6⟩,⟨-30,19,-42⟩,⟨30,-30,-35⟩⟩,⟨⟨-35,-30,-30⟩,⟨-42,19,30⟩,⟨-6,42,-35⟩⟩,⟨⟨-35,6,-42⟩,⟨30,-35,-30⟩,⟨-30,-42,19⟩⟩,⟨⟨-35,30,-30⟩,⟨6,-35,-42⟩,⟨-42,-30,19⟩⟩,⟨⟨-35,30,-30⟩,⟨42,19,-30⟩,⟨-6,-42,-35⟩⟩]
def selC55 : Cover := ⟨(.split 17 (.stop 0 4163 5572 0) (.split 20 (.stop 0 4163 5572 0) (.stop 512 45569 56259 1837380))),
(.split 26 (.stop 192 1153 514 9158) (.stop 1 1860 7110 1)),
(.split 14 (.stop 0 6977 4162 0) (.stop 576 514 8579 774342)),
(.split 14 (.stop 0 6977 4162 0) (.stop 8960 1 689862 168903)),
(.split 0 (.stop 0 385 3010 707) (.stop 64 1 6978 3460)),
(.split 5 (.stop 0 1473 3330 259) (.stop 15104 8321 1246018 119620)),
(.split 0 (.stop 0 10881 8258 707) (.stop 3712 65 112579 285060)),
(.split 1 (.stop 0 1473 3330 259) (.stop 15104 8321 1246018 119620))⟩
theorem esc55 : Escape 55 := small_escape (L:=sel55) (C:=selC55) (by decide +kernel) (by decide) (by decide)
def sel107 : List Mat := [⟨⟨-73,-78,-6⟩,⟨42,-46,87⟩,⟨-66,57,62⟩⟩,⟨⟨-73,-78,6⟩,⟨42,-46,-87⟩,⟨66,-57,62⟩⟩,⟨⟨-73,-66,-42⟩,⟨-6,62,-87⟩,⟨78,-57,-46⟩⟩,⟨⟨-73,-66,42⟩,⟨-6,62,87⟩,⟨-78,57,-46⟩⟩,⟨⟨-46,87,-42⟩,⟨57,62,66⟩,⟨78,6,-73⟩⟩]
def selC107 : Cover := ⟨(.split 11 (.stop 0 4609 4930 515) (.split 24 (.stop 20672 1345 1416325 1921030) (.stop 10688 710913 64195 732676))),
(.split 14 (.stop 192 17793 2306 963) (.stop 512 4546 2883 732679)),
(.split 17 (.stop 0 641 4098 2563) (.stop 12160 3841 1328450 95812)),
(.split 13 (.stop 0 641 4098 2563) (.stop 12160 3841 1328450 95812)),
(.split 6 (.stop 0 4353 7938 1283) (.stop 32384 16385 5218114 397124)),
(.split 1 (.stop 0 769 5122 387) (.stop 2688 1537 260162 177988)),
(.split 0 (.stop 0 4353 7938 1283) (.stop 32384 16385 5218114 397124)),
(.split 0 (.stop 0 11905 15490 8835) (.stop 6720 769 184835 766917))⟩
theorem esc107 : Escape 107 := small_escape (L:=sel107) (C:=selC107) (by decide +kernel) (by decide) (by decide)
end Fan

namespace Fan

theorem escape_all (three : Three) {p : ℕ} (hp : p%3≠0) (ho : p%2=1) (h1 : p≠1) : Escape p := by
  by_cases ex : outlier p
  · rcases ex with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · contradiction
    · exact esc5
    · exact esc7
    · exact esc11
    · exact esc31
    · exact esc41
    · exact esc55
    · exact esc107
  · intro hz no f
    exact (all_turns three hp ho ex).escape hz no f

lemma mod8 {p : ℕ} (ho : p%2=1) : (p:ℤ)^2%8=1 := by
  have g : (p:ℤ)%8=1 ∨ (p:ℤ)%8=3 ∨ (p:ℤ)%8=5 ∨ (p:ℤ)%8=7 := by omega
  rw [sq,Int.mul_emod]
  rcases g with e|e|e|e <;> rw [e] <;> decide

lemma scaled_initial (three : Three) {n p : ℕ} {t : ℤ}
    (hn : n%16=10) (ht : Shift t) (ho : p%2=1) (hp : p%3≠0)
    (e : (p:ℤ)^2 ∣ 6*(n:ℤ)-t^2) : ∃ v, Fr (6*(n:ℤ)-t^2) t (sm p v) := by
  obtain ⟨m,he⟩ := e
  have p2 : 0<(p:ℤ)^2 := pow_pos (by omega) _
  have h3 : (p:ℤ)^2%3=1 := by have := sq_three p;omega
  have x : (6*(n:ℤ)-t^2)%3=2 ∧ 0<6*(n:ℤ)-t^2 ∧ t%3≠0 := by
    rcases ht with rfl|rfl|rfl <;> norm_num <;> omega
  rw [he] at x
  have hm : 0 < m := pos_of_mul_pos_right x.2.1 p2.le
  have h3m : m%3=2 := by
    have y := x.1
    rw [Int.mul_emod,h3,one_mul,Int.emod_emod] at y
    exact y
  have ex : ∀ i j : ℕ, m.toNat≠4^i*(8*j+7) := by
    rintro i j h
    have y : m=4^i*(8*(j:ℤ)+7) := by
      conv_lhs => rw [← Int.toNat_of_nonneg hm.le]
      exact_mod_cast h
    have odd : ((p:ℤ)^2*(8*(j:ℤ)+7))%8=7 := by
      rw [Int.mul_emod,mod8 ho,one_mul];omega
    rw [y,← mul_assoc,mul_comm ((p:ℤ)^2),mul_assoc] at he
    rcases i with _|_|i
    · rw [pow_zero,one_mul] at he
      rcases ht with rfl|rfl|rfl <;> norm_num at he <;> omega
    · rw [pow_one] at he
      rcases ht with rfl|rfl|rfl <;> norm_num at he <;> omega
    · have d : 16∣6*(n:ℤ)-t^2 :=
        ⟨4^i*((p:ℤ)^2*(8*(j:ℤ)+7)),by rw [he,pow_add];ring⟩
      rcases ht with rfl|rfl|rfl <;> norm_num at d <;> omega
  obtain ⟨a,b,c,h⟩ := three _ ex
  have g : (a:ℤ)^2+b^2+c^2=m := by
    conv_rhs => rw [← Int.toNat_of_nonneg hm.le]
    exact_mod_cast h
  have t0 : ((p:ℤ)*t)%3≠0 := by
    rw [Int.mul_emod]
    rcases (show (p:ℤ)%3=1 ∨ (p:ℤ)%3=2 by omega) with u|u <;> rw [u] <;> omega
  obtain ⟨a,b,c,⟨u,r,s,w⟩,_⟩ := orient h3m t0 g
  have z {v : ℤ} (h : v%3=((p:ℤ)*t)%3) : ((p:ℤ)*v)%3=t%3 := by
    rw [Int.mul_emod,h,← Int.mul_emod,← mul_assoc,← sq,Int.mul_emod,h3,one_mul,Int.emod_emod]
  refine ⟨⟨a,b,c⟩,⟨?_,z r,z s,?_⟩⟩
  · simp only [sm];rw [he,← u];ring
  · change ((p:ℤ)*c)%3=0
    rw [Int.mul_emod,w,mul_zero];rfl

theorem square_factor (three : Three) {n p : ℕ} {t : ℤ}
    (hn : n%16=10) (ht : Shift t) (ho : p%2=1) (h1 : p≠1)
    (e : (p:ℤ)^2 ∣ 6*(n:ℤ)-t^2) : Cone n t := by
  have hp : p%3≠0 := by
    intro h
    have z : (3:ℤ)∣p := by omega
    have d := dvd_trans (dvd_pow z (by decide : (2:ℕ)≠0)) e
    rcases ht with rfl|rfl|rfl <;> norm_num at d <;> omega
  obtain ⟨v,f⟩ := scaled_initial three hn ht ho hp e
  by_contra h
  exact escape_all three hp ho h1 (by rcases ht with rfl|rfl|rfl <;> decide) (all_bad hn ht h) f

end Fan

def Restricted10 := ∀ n : ℕ, n%16=10 → ∀ c : ℕ, Coeff c →
  ¬Wide.Five (6*(n:ℤ)-(required c)^2) →
  ¬Fan.P11.Split (6*(n:ℤ)-(required c)^2) →
  (∀ p : ℕ, p%2=1 → p≠1 → ¬(p:ℤ)^2 ∣ 6*(n:ℤ)-(required c)^2) → Cone n (required c)

theorem partial3 (ho : OddCase) (hh : Restricted10) : Target ∧ CubeTarget := by
  refine further ho ?_
  intro n hn c hc h hs
  by_contra bad
  apply bad
  apply hh n hn c hc h hs
  intro p op h1 e
  have ht : Shift (required c) := by unfold required Shift;split_ifs <;> simp
  exact bad (Fan.square_factor OMAmo302465R1H1Legendre.legendre_three_squares hn ht op h1 e)
end PowerEight
end

section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a004432.R1.H1.R1.H4.lean (via LTS Wiki)
-- The lift, Abel summation, Frobenius determinant and prime mass estimates
-- come from that file, which incorporates proofs/oeis-a004432.lean.
-- The comparison below is modified to allow every small splitting prime.
namespace A004432ShortVectors

open MeasureTheory Module
open scoped ENNReal

abbrev Coordinates := EuclideanSpace ℝ (Fin 4)

/-- The rank-four Minkowski bound needed for quaternion lattices of index p². -/
abbrev exists_short_vector (p : ℕ) (hp : 0 < p)
    (L : Submodule ℤ Coordinates) [DiscreteTopology L] [IsZLattice ℝ L]
    (hc : ZLattice.covolume L = (p : ℝ) ^ 2) :
    ∃ v : L, v ≠ 0 ∧ ‖(v : Coordinates)‖ ^ 2 < 2 * (p : ℝ) := by
  let b := Free.chooseBasis ℤ L
  let F := ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)
  have hfund := ZLattice.isAddFundamentalDomain b (volume : Measure Coordinates)
  change IsAddFundamentalDomain L F volume at hfund
  have hFfinite : volume F ≠ ⊤ :=
    (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne
  have hF : volume F = ENNReal.ofReal ((p : ℝ) ^ 2) := by
    rw [← hc, ZLattice.covolume_eq_measure_fundamentalDomain L volume hfund,
      measureReal_def, ENNReal.ofReal_toReal hFfinite]
  let r := Real.sqrt (2 * (p : ℝ))
  let B := Metric.ball (0 : Coordinates) r
  have hpr : 0 < (p : ℝ) := by exact_mod_cast hp
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hrsq : r ^ 2 = 2 * (p : ℝ) := Real.sq_sqrt (by positivity)
  have hvol : volume F * 2 ^ finrank ℝ Coordinates < volume B := by
    have hf : finrank ℝ Coordinates = 4 := by simp [Coordinates]
    have hball := InnerProductSpace.volume_ball_of_dim_even (k := 2) (by omega :
      finrank ℝ Coordinates = 2 * 2) (0 : Coordinates) r
    change volume B = _ at hball
    rw [hF, hball, hf, ← ENNReal.ofReal_pow hr]
    have h16 : (2 : ℝ≥0∞) ^ 4 = ENNReal.ofReal 16 := by norm_num
    rw [h16, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2
    have hpi : 8 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hnum := mul_lt_mul_of_pos_right hpi (sq_pos_of_pos hpr)
    rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hrsq]
    norm_num
    nlinarith
  have hsymm : ∀ x ∈ B, -x ∈ B := by
    intro x hx
    simpa [B, Metric.mem_ball, dist_zero_right] using hx
  have : Countable ↥L.toAddSubgroup := by
    change Countable ↥L
    exact b.repr.injective.countable
  obtain ⟨v, hv, hnorm⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (L := L.toAddSubgroup) hfund hsymm (convex_ball _ _) hvol
  have hnorm' : ‖(v : Coordinates)‖ < r := by
    simpa only [B, Metric.mem_ball, dist_zero_right] using hnorm
  refine ⟨v, hv, ?_⟩
  rw [← hrsq]
  exact pow_lt_pow_left₀ hnorm' (norm_nonneg _) (by decide)

/-- If squared norms in the lattice are integral multiples of p, the short
vector has squared norm exactly p. -/
abbrev exists_vector_of_squared_norm (p : ℕ) (hp : 0 < p)
    (L : Submodule ℤ Coordinates) [DiscreteTopology L] [IsZLattice ℝ L]
    (hc : ZLattice.covolume L = (p : ℝ) ^ 2)
    (hdiv : ∀ v : L, ∃ k : ℤ, ‖(v : Coordinates)‖ ^ 2 = (p : ℝ) * (k : ℝ)) :
    ∃ v : L, ‖(v : Coordinates)‖ ^ 2 = (p : ℝ) := by
  obtain ⟨v, hv, hlt⟩ := exists_short_vector p hp L hc
  obtain ⟨k, hk⟩ := hdiv v
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hv' : (v : Coordinates) ≠ 0 := fun h => hv (Subtype.ext h)
  have hpos : 0 < ‖(v : Coordinates)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv')
  rw [hk] at hpos hlt
  have hkpos : (0 : ℝ) < (k : ℝ) := pos_of_mul_pos_right hpos hp'.le
  have hklt : (k : ℝ) < 2 := by
    rw [mul_comm (2 : ℝ)] at hlt
    exact (mul_lt_mul_iff_right₀ hp').mp hlt
  have hk0 : (0 : ℤ) < k := by exact_mod_cast hkpos
  have hk2 : k < (2 : ℤ) := by exact_mod_cast hklt
  have hki : k = 1 := by omega
  exact ⟨v, by simpa [hki] using hk⟩

end A004432ShortVectors

open Module Matrix MeasureTheory

namespace A004432Congruence

/-- Rows generate all integer vectors with first two coordinates congruent
to A s + B t and B s - A t for the last two coordinates s,t. -/
private def generators (p A B : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![p,0,0,0; 0,p,0,0; A,B,1,0; B,-A,0,1]

private abbrev det_generators (p A B : ℝ) :
    (generators p A B).det = p ^ 2 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [Fin.prod_univ_four, generators, pow_two]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim ((by decide : ¬ _ ) hij)

/-- A norm-p integral quaternion in the two prescribed congruence planes.
The scalar and final coordinates are determined modulo p by the middle two. -/
abbrev exists_norm_lift (p : ℕ) (hp : 0 < p) (A B : ℤ)
    (hab : (A : ZMod p)^2 + (B : ZMod p)^2 + 1 = 0) :
    ∃ r s t u : ℤ, r^2+s^2+t^2+u^2 = (p : ℤ) ∧
      (r : ZMod p) = (A : ZMod p)*s + (B : ZMod p)*t ∧
      (u : ZMod p) = (B : ZMod p)*s - (A : ZMod p)*t := by
  classical
  let M := generators (p : ℝ) (A : ℝ) (B : ℝ)
  have hd : M.det = (p : ℝ)^2 := det_generators _ _ _
  have hne : M.det ≠ 0 := by rw [hd]; positivity
  let b := basisOfPiSpaceOfLinearIndependent (Matrix.linearIndependent_rows_of_det_ne_zero hne)
  have hb : ⇑b = M.row := coe_basisOfPiSpaceOfLinearIndependent _
  let L := Submodule.span ℤ (Set.range b)
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)
  let LE := ZLattice.comap ℝ L e.toLinearMap
  have hcov : ZLattice.covolume LE = (p : ℝ)^2 := by
    trans ZLattice.covolume L volume
    · exact ZLattice.covolume_comap L volume volume (e := e) (PiLp.volume_preserving_ofLp _)
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume (ZSpan.isAddFundamentalDomain b volume),
      ZSpan.volume_real_fundamentalDomain, hb]
    change |M.det| = _
    simp [hd]
  have integerCoords (v : LE) : ∃ r s t u : ℤ,
      (v : A004432ShortVectors.Coordinates) 0 = (r : ℝ) ∧
      (v : A004432ShortVectors.Coordinates) 1 = (u : ℝ) ∧
      (v : A004432ShortVectors.Coordinates) 2 = (s : ℝ) ∧
      (v : A004432ShortVectors.Coordinates) 3 = (t : ℝ) ∧
      (r : ZMod p) = (A : ZMod p)*s + (B : ZMod p)*t ∧
      (u : ZMod p) = (B : ZMod p)*s - (A : ZMod p)*t := by
    have hmem : e v.val ∈ Submodule.span ℤ (Set.range b) := v.property
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hmem
    rw [hb] at hc
    have hcoords (i : Fin 4) := congrFun hc i
    refine ⟨p*c 0 + A*c 2 + B*c 3, c 2, c 3, p*c 1 + B*c 2 - A*c 3,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := hcoords 0
      simp [Fin.sum_univ_four, M, generators, Matrix.row, e] at h
      push_cast
      linarith
    · have h := hcoords 1
      simp [Fin.sum_univ_four, M, generators, Matrix.row, e] at h
      push_cast
      linarith
    · have h := hcoords 2
      simpa [Fin.sum_univ_four, M, generators, Matrix.row, e] using h.symm
    · have h := hcoords 3
      simpa [Fin.sum_univ_four, M, generators, Matrix.row, e] using h.symm
    · simp
    · simp
  have normCoords (v : LE) (r s t u : ℤ)
      (hr : (v : A004432ShortVectors.Coordinates) 0 = (r : ℝ))
      (hu : (v : A004432ShortVectors.Coordinates) 1 = (u : ℝ))
      (hs : (v : A004432ShortVectors.Coordinates) 2 = (s : ℝ))
      (ht : (v : A004432ShortVectors.Coordinates) 3 = (t : ℝ)) :
      ‖(v : A004432ShortVectors.Coordinates)‖^2 =
        ((r^2+s^2+t^2+u^2 : ℤ) : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, hr, hu, hs, ht]
    push_cast
    ring
  have hdiv (v : LE) : ∃ k : ℤ, ‖(v : A004432ShortVectors.Coordinates)‖^2 =
      (p : ℝ) * (k : ℝ) := by
    obtain ⟨r,s,t,u,hr,hu,hs,ht,h₁,h₂⟩ := integerCoords v
    have hz : ((r^2+s^2+t^2+u^2 : ℤ) : ZMod p) = 0 := by
      push_cast
      rw [h₁, h₂]
      linear_combination ((s : ZMod p)^2+(t : ZMod p)^2)*hab
    obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    refine ⟨k, (normCoords v r s t u hr hu hs ht).trans ?_⟩
    exact_mod_cast hk
  obtain ⟨v,hv⟩ := A004432ShortVectors.exists_vector_of_squared_norm p hp LE hcov hdiv
  obtain ⟨r,s,t,u,hr,hu,hs,ht,h₁,h₂⟩ := integerCoords v
  refine ⟨r,s,t,u, ?_, h₁, h₂⟩
  rw [normCoords v r s t u hr hu hs ht] at hv
  exact_mod_cast hv

end A004432Congruence

namespace A004432Spacing

open Real Finset MeasureTheory

private abbrev deriv_weight {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => log t/t) ((1-log x)/x^2) x := by
  simpa only [inv_mul_cancel₀ hx.ne',mul_one] using
    (Real.hasDerivAt_log hx.ne').fun_div (hasDerivAt_id' x) hx.ne'

/-- Abel summation for an affine majorant of the number of primes.
The lower endpoint a need not be integral. -/
abbrev affine_weight_bound (v : ℕ → ℝ) (hv : ∀ p, 0 ≤ v p) {a b A B : ℝ}
    (ha : exp 1 ≤ a) (hab : a ≤ b)
    (hN : ∀ t ∈ Set.Icc a b, ∑ k ∈ Icc 0 ⌊t⌋₊, v k ≤ A+B*t) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (log (k:ℝ)/k)*v k ≤
      A*(log a/a)+B*(log a+(log b^2-log a^2)/2) := by
  let f (t : ℝ) := log t/t
  let N (t : ℝ) := ∑ k ∈ Icc 0 ⌊t⌋₊, v k
  let G (t : ℝ) := A+B*t
  let H (t : ℝ) := A*(log t/t)+B*(log t-log t^2/2)
  have ha0 := (exp_pos 1).trans_le ha
  have hloga : 1 ≤ log a := by
    simpa only [log_exp] using log_le_log (exp_pos 1) ha
  have hpos (t : ℝ) (ht : t ∈ Set.Icc a b) : 0 < t := ha0.trans_le ht.1
  have hdiff (t : ℝ) (ht : t ∈ Set.Icc a b) : DifferentiableAt ℝ f t :=
    (deriv_weight (hpos t ht)).differentiableAt
  have hdf (t : ℝ) (ht : t ∈ Set.Icc a b) : deriv f t=(1-log t)/t^2 :=
    (deriv_weight (hpos t ht)).deriv
  have hcont : ContinuousOn (fun t : ℝ => (1-log t)/t^2) (Set.Icc a b) := by
    refine ContinuousOn.div (continuousOn_const.sub (Real.continuousOn_log.mono fun t ht => ?_))
      (continuousOn_pow 2) fun t ht => (pow_pos (hpos t ht) 2).ne'
    exact (hpos t ht).ne'
  have hfint : IntegrableOn (deriv f) (Set.Icc a b) :=
    hcont.integrableOn_Icc.congr_fun (fun t ht => (hdf t ht).symm) measurableSet_Icc
  have hGcont : ContinuousOn G (Set.Icc a b) := by dsimp [G]; fun_prop
  have hGint : IntegrableOn (fun t => deriv f t*G t) (Set.Icc a b) :=
    (hcont.mul hGcont).integrableOn_Icc.congr_fun (fun t ht => by rw [hdf t ht]; rfl) measurableSet_Icc
  have hNint : IntegrableOn (fun t => deriv f t*N t) (Set.Icc a b) :=
    integrableOn_mul_sum_Icc v ha0.le hfint
  have hmono : ∫ t in Set.Ioc a b, deriv f t*G t ≤ ∫ t in Set.Ioc a b, deriv f t*N t := by
    refine setIntegral_mono_on (hGint.mono_set Set.Ioc_subset_Icc_self)
      (hNint.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc fun t ht => ?_
    have hmem : t ∈ Set.Icc a b := ⟨ht.1.le,ht.2⟩
    have hneg : deriv f t ≤ 0 := by
      rw [hdf t hmem]
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hloga.trans (log_le_log ha0 ht.1.le))) (sq_nonneg _)
    exact mul_le_mul_of_nonpos_left (hN t hmem) hneg
  have hintegral : ∫ t in Set.Ioc a b, deriv f t*G t = H b-H a := by
    rw [←intervalIntegral.integral_of_le hab]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have h := Real.hasDerivAt_log (hpos t ht).ne'
      have hd := ((deriv_weight (hpos t ht)).const_mul A).add
        ((h.sub ((h.pow 2).div_const 2)).const_mul B)
      rw [hdf t ht]
      apply hd.congr_deriv
      dsimp [G]
      field_simp [(hpos t ht).ne'] <;> ring
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hGint
  have hb0 := ha0.trans_le hab
  have hfb : 0 ≤ f b := div_nonneg (by linarith [log_le_log ha0 hab]) hb0.le
  have hfN := mul_le_mul_of_nonneg_left (hN b ⟨hab,le_rfl⟩) hfb
  have hdrop : 0 ≤ f a*N a := mul_nonneg (div_nonneg (by linarith) ha0.le)
    (sum_nonneg fun k _ => hv k)
  have he := sum_mul_eq_sub_sub_integral_mul v ha0.le hab hdiff hfint
  change (∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k*v k) =
    f b*N b-f a*N a-∫ t in Set.Ioc a b, deriv f t*N t at he
  have he' : f b*G b-(H b-H a)=A*(log a/a)+B*(log a+(log b^2-log a^2)/2) := by
    dsimp [f,G,H]
    field_simp [ha0.ne',hb0.ne'] <;> ring
  rw [←he']
  change (∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k*v k) ≤ _
  rw [he]
  rw [hintegral] at hmono
  linarith

end A004432Spacing
/-
Adaptation of the ELEM determinant formalization, copyright its contributors.
Source: https://github.com/DrMurphyIsIn/boundaries-of-class/tree/d7d82c3656586778391f224a82ab222b1530b106/determinant/formalization
The order, Frobenius calculation, complex embedding, node size and standing hypotheses
are specialized here to Z[sqrt(-n)]. The original module boundaries are marked below.

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

/- ELEM/Defs.lean -/
section

open QuadraticAlgebra

namespace A004432Det

def cq (q : ℕ) : ℕ := q / 4

abbrev OK (c : ℕ) : Type := QuadraticAlgebra ℤ (-(c : ℤ)) 0

abbrev Fp2 (c p : ℕ) : Type := QuadraticAlgebra (ZMod p) (-(c : ZMod p)) 0

def IsInert (c p : ℕ) : Prop := ∀ r : ZMod p, r ^ 2 ≠ -(c : ZMod p) + 0 * r

instance instFactField {c p : ℕ} [h : Fact (IsInert c p)] :
    Fact (∀ r : ZMod p, r ^ 2 ≠ -(c : ZMod p) + 0 * r) := h

noncomputable def A (x : ℕ) : ℝ := ∑ p ∈ Nat.primesLE x, Real.log p / p

open Classical in

noncomputable def Iinert (q x : ℕ) : ℝ :=
  ∑ p ∈ (Nat.primesLE x).filter (fun p => IsInert (cq q) p), Real.log p / p

noncomputable def B : ℝ := ∑' p : Nat.Primes, Real.log (p : ℕ) / ((p : ℕ) : ℝ) ^ 2

def Sof (R : ℕ) : ℕ := R / 12

def Jof (R : ℕ) : ℕ := (R + 47) / 48

noncomputable def A0 (q R : ℕ) : ℕ := ⌈Real.sqrt (R * Real.sqrt q)⌉₊

noncomputable def B0 (q R : ℕ) : ℕ := ⌈Real.sqrt (R / Real.sqrt q)⌉₊

abbrev Row (R : ℕ) : Type := Fin R × Fin (Sof R)

abbrev Node (q R : ℕ) : Type := Fin (2 * A0 q R + 1) × Fin (2 * B0 q R + 1)

abbrev Col (q R : ℕ) : Type := Node q R × Fin (Jof R)

noncomputable def node (q R : ℕ) (n : Node q R) : OK (cq q) :=
  ⟨(n.1 : ℤ) - A0 q R, (n.2 : ℤ) - B0 q R⟩

noncomputable def M (q R : ℕ) : Matrix (Row R) (Col q R) (OK (cq q)) :=
  fun rs zk =>
    ((rs.1 : ℕ).descFactorial (zk.2 : ℕ) : OK (cq q)) * node q R zk.1 ^ ((rs.1 : ℕ) - zk.2) *
      star (node q R zk.1) ^ (rs.2 : ℕ)

noncomputable def minor (q R : ℕ) (f : Row R → Col q R) : OK (cq q) :=
  ((M q R).submatrix id f).det

noncomputable def Delta (q R : ℕ) (f : Row R → Col q R) : ℝ :=
  ((QuadraticAlgebra.norm (minor q R f) : ℤ) : ℝ)

end A004432Det

end

/- ELEM/Hypotheses.lean -/
section

open Real

namespace A004432Det

structure AnalyticSetting (q : ℕ) : Prop where
  large : 32768 ≤ q
  four : 4 ∣ q

def LemmaTwoA : Prop :=
  ∀ m : ℕ, 2 ≤ m → Real.log m - 7 / 3 < A m ∧ A m < Real.log m + 3 / 2

def LemmaTwoTheta : Prop :=
  ∀ x : ℝ, 1 ≤ x → Chebyshev.theta x < 3 / 2 * x

def LemmaTwoB : Prop :=
  Summable (fun p : Nat.Primes => Real.log (p : ℕ) / ((p : ℕ) : ℝ) ^ 2) ∧ B < 2 / 3

def Nonvanishing : Prop :=
  ∀ q R : ℕ, AnalyticSetting q → R.Prime → IsInert (cq q) R → q ^ 4 < R → R ≤ q ^ 5 →
    ∃ f : Row R → Col q R, minor q R f ≠ 0

def SizeBound : Prop :=
  ∀ q R : ℕ, AnalyticSetting q → R.Prime → IsInert (cq q) R → q ^ 4 < R → R ≤ q ^ 5 →
    ∀ f : Row R → Col q R, minor q R f ≠ 0 →
      Real.log (Delta q R f) / ((R : ℝ) ^ 2 * Sof R) ≤
        9 / 16 * Real.log R + 25 / 96 * Real.log q + 25 / 24 * Real.log 2 + 6 * Real.log R / R

def DivisibilityBound : Prop :=
  ∀ q R : ℕ, AnalyticSetting q → R.Prime → IsInert (cq q) R → q ^ 4 < R → R ≤ q ^ 5 →
    ∀ f : Row R → Col q R, minor q R f ≠ 0 →
      Iinert q R - Iinert q R / (2 * Sof R) - 79 / 18 ≤
        Real.log (Delta q R f) / ((R : ℝ) ^ 2 * Sof R)

end A004432Det

end

/- ELEM/Frobenius.lean -/
section

open QuadraticAlgebra Polynomial

namespace A004432Det

variable {c p : ℕ}

def redHom (c p : ℕ) : OK c →+* Fp2 c p where
  toFun z := ⟨(z.re : ZMod p), (z.im : ZMod p)⟩
  map_one' := by ext <;> simp
  map_mul' z w := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' z w := by ext <;> simp

@[simp] theorem redHom_re (z : OK c) : (redHom c p z).re = (z.re : ZMod p) := rfl

@[simp] theorem redHom_im (z : OK c) : (redHom c p z).im = (z.im : ZMod p) := rfl

abbrev redHom_star (z : OK c) : redHom c p (star z) = star (redHom c p z) := by
  ext <;> simp

abbrev natCast_dvd_of_redHom_eq_zero {w : OK c} (h : redHom c p w = 0) : (p : OK c) ∣ w := by
  have hre : (w.re : ZMod p) = 0 := by simpa using congrArg QuadraticAlgebra.re h
  have him : (w.im : ZMod p) = 0 := by simpa using congrArg QuadraticAlgebra.im h
  rw [show (p : OK c) = algebraMap ℤ (OK c) (p : ℤ) by simp, algebraMap_dvd_iff]
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hre,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp him⟩

section field

variable [hp : Fact p.Prime] [hi : Fact (IsInert c p)]

instance : CharP (Fp2 c p) p := charP_of_injective_algebraMap algebraMap_injective p

omit hi in
abbrev star_omega_eq : star (ω : Fp2 c p) = -ω := by
  ext <;> simp

abbrev omega_sq_eq : (ω : Fp2 c p) ^ 2 = algebraMap (ZMod p) (Fp2 c p) (-(c : ZMod p)) := by
  ext <;> simp [pow_two]

abbrev omega_pow_ne_omega : (ω : Fp2 c p) ^ p ≠ ω := by
  intro h
  have : NeZero p := ⟨hp.out.ne_zero⟩
  set F := Fp2 c p
  set ι := algebraMap (ZMod p) F
  have hP : (X ^ p - X : F[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero F hp.out.one_lt
  have hnot : (ω : F) ∉ Finset.univ.image ι := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro x hx
    have had : (0 : ZMod p) = 1 := congrArg QuadraticAlgebra.im hx
    exact zero_ne_one had
  set Z : Finset F := insert ω (Finset.univ.image ι)
  have hcard : Z.card = p + 1 := by
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ algebraMap_injective,
      Finset.card_univ, ZMod.card]
  have hsub : Z.val ⊆ (X ^ p - X : F[X]).roots := by
    intro z hz
    rw [mem_roots hP, IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero]
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact h
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hz
      rw [← map_pow, ZMod.pow_card]
  have := card_le_degree_of_subset_roots hsub
  rw [hcard, FiniteField.X_pow_card_sub_X_natDegree_eq F hp.out.one_lt] at this
  omega

abbrev omega_pow_eq_star : (ω : Fp2 c p) ^ p = star ω := by
  set u := (ω : Fp2 c p) ^ p with hu
  have hu2 : u ^ 2 = algebraMap (ZMod p) (Fp2 c p) (-(c : ZMod p)) := by
    calc
      u ^ 2 = ((ω : Fp2 c p)^2)^p := by rw [hu, ←pow_mul, ←pow_mul, mul_comm]
      _ = (algebraMap (ZMod p) (Fp2 c p) (-(c : ZMod p)))^p := by rw [omega_sq_eq]
      _ = _ := by rw [←map_pow, ZMod.pow_card]

  have hprod : (u - ω) * (u - star ω) = 0 := by
    rw [star_omega_eq]
    linear_combination hu2 - omega_sq_eq (c := c) (p := p)
  rcases mul_eq_zero.mp hprod with h | h
  · exact absurd (sub_eq_zero.mp h) omega_pow_ne_omega
  · exact sub_eq_zero.mp h

abbrev pow_char_eq_star (w : Fp2 c p) : w ^ p = star w := by
  have hw : w = algebraMap (ZMod p) (Fp2 c p) w.re + algebraMap (ZMod p) (Fp2 c p) w.im * ω := by
    ext <;> simp
  rw [hw, add_pow_char, mul_pow, ← map_pow, ← map_pow, ZMod.pow_card, ZMod.pow_card,
    omega_pow_eq_star]
  ext <;> simp

end field

abbrev frobenius_dvd (hp : p.Prime) (hi : IsInert c p) (z : OK c) :
    (p : OK c) ∣ z ^ p - star z := by
  have := Fact.mk hp
  have := Fact.mk hi
  apply natCast_dvd_of_redHom_eq_zero
  rw [map_sub, map_pow, redHom_star, pow_char_eq_star, sub_self]

end A004432Det

end

/- ELEM/Nonvanishing/Minor.lean -/
section

namespace A004432Det

open Matrix Module

abbrev exists_det_submatrix_ne_zero {K : Type*} [Field K] {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] (A : Matrix m n K) (hA : LinearIndependent K A.row) :
    ∃ f : m → n, Function.Injective f ∧ (A.submatrix id f).det ≠ 0 := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K A.col
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card m = Fintype.card κ := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hli, Set.finrank, hspan,
      ← rank_eq_finrank_span_cols, hA.rank_matrix]
  let e : m ≃ κ := Fintype.equivOfCardEq hcard
  refine ⟨a ∘ e, ha.comp e.injective, ?_⟩
  have hcol : (A.submatrix id (a ∘ e)).col = A.col ∘ a ∘ e := by
    ext j i; rfl
  have hli' : LinearIndependent K (A.submatrix id (a ∘ e)).col := by
    rw [hcol]; exact hli.comp e e.injective
  exact ((isUnit_iff_isUnit_det _).mp (linearIndependent_cols_iff_isUnit.mp hli')).ne_zero

abbrev det_submatrix_ne_zero_of_map {S F : Type*} [CommRing S] [CommRing F] (φ : S →+* F)
    {m n : Type*} [Fintype m] [DecidableEq m] (A : Matrix m n S) (f : m → n)
    (h : ((A.map φ).submatrix id f).det ≠ 0) : (A.submatrix id f).det ≠ 0 := by
  intro h0
  apply h
  rw [submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]

abbrev exists_det_submatrix_ne_zero_of_map {S F : Type*} [CommRing S] [Field F] (φ : S →+* F)
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] (A : Matrix m n S)
    (hA : LinearIndependent F (A.map φ).row) :
    ∃ f : m → n, Function.Injective f ∧ (A.submatrix id f).det ≠ 0 := by
  obtain ⟨f, hf, hdet⟩ := exists_det_submatrix_ne_zero (A.map φ) hA
  exact ⟨f, hf, det_submatrix_ne_zero_of_map φ A f hdet⟩

end A004432Det

end

/- ELEM/Nonvanishing/Hermite.lean -/
section

namespace A004432Det

open Polynomial

abbrev le_rootMultiplicity_of_iterate_derivative {K : Type*} [Field K] {G : K[X]}
    (hG : G ≠ 0) {t : K} {J : ℕ} (hJ : ∀ m, m < J → m ≠ 0 → (m : K) ≠ 0)
    (hvan : ∀ k < J, (derivative^[k] G).eval t = 0) : J ≤ G.rootMultiplicity t := by
  rcases J with _ | n
  · exact Nat.zero_le _
  · refine Nat.succ_le_of_lt
      (lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors' hG
        (fun m hm => hvan m (Nat.lt_succ_of_le hm)) ?_)
    intro m hm hm0
    exact mem_nonZeroDivisors_of_ne_zero (hJ m (Nat.lt_succ_of_le hm) hm0)

abbrev card_mul_le_natDegree_of_iterate_derivative {K : Type*} [Field K] {G : K[X]}
    (hG : G ≠ 0) (Z : Finset K) {J : ℕ} (hJ : ∀ m, m < J → m ≠ 0 → (m : K) ≠ 0)
    (hvan : ∀ z ∈ Z, ∀ k < J, (derivative^[k] G).eval z = 0) :
    Z.card * J ≤ G.natDegree := by
  classical
  have hle : J • Z.val ≤ G.roots := by
    rw [Multiset.le_iff_count]
    intro a
    rw [Multiset.count_nsmul, count_roots]
    by_cases ha : a ∈ Z
    · rw [Multiset.count_eq_one_of_mem Z.nodup ha, mul_one]
      exact le_rootMultiplicity_of_iterate_derivative hG hJ (hvan a ha)
    · rw [Multiset.count_eq_zero_of_notMem ha, mul_zero]
      exact Nat.zero_le _
  calc Z.card * J = Multiset.card (J • Z.val) := by
        rw [Multiset.card_nsmul, mul_comm]; rfl
    _ ≤ Multiset.card G.roots := Multiset.card_le_card hle
    _ ≤ G.natDegree := card_roots' G

abbrev eq_zero_of_iterate_derivative_charP {K : Type*} [Field K] (p : ℕ) [CharP K p]
    {G : K[X]} (Z : Finset K) {J : ℕ} (hJp : J ≤ p) (hdeg : G.natDegree < Z.card * J)
    (hvan : ∀ z ∈ Z, ∀ k < J, (derivative^[k] G).eval z = 0) : G = 0 := by
  by_contra hG
  refine absurd (card_mul_le_natDegree_of_iterate_derivative hG Z ?_ hvan) (not_le.mpr hdeg)
  intro m hm hm0 h
  rw [CharP.cast_eq_zero_iff K p] at h
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h
  omega

abbrev descFactorial_add_mul_cast {K : Type*} [CommRing K] (R : ℕ) [CharP K R]
    (r s k : ℕ) : (((r + R * s).descFactorial k : ℕ) : K) = ((r.descFactorial k : ℕ) : K) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul, ih]
    by_cases hk : k ≤ r
    · rw [show r + R * s - k = (r - k) + R * s by omega, Nat.cast_add, Nat.cast_mul,
        CharP.cast_eq_zero K R, zero_mul, add_zero]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, mul_zero, mul_zero]

abbrev eval_iterate_derivative_X_pow_add_mul {K : Type*} [CommRing K] (R : ℕ) [CharP K R]
    (r s k : ℕ) (x : K) :
    (derivative^[k] (X ^ (r + R * s) : K[X])).eval x
      = ((r.descFactorial k : ℕ) : K) * x ^ (r - k) * (x ^ R) ^ s := by
  rw [iterate_derivative_X_pow_eq_natCast_mul, eval_mul, eval_natCast, eval_pow, eval_X,
    descFactorial_add_mul_cast R]
  by_cases hk : k ≤ r
  · rw [show r + R * s - k = (r - k) + R * s by omega, pow_add, pow_mul, mul_assoc]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
    simp

def derivMatrix {K : Type*} [CommRing K] {ι : Type*} (R S J : ℕ) (x w : ι → K) :
    Matrix (Fin R × Fin S) (ι × Fin J) K :=
  fun p c => (((p.1 : ℕ).descFactorial c.2 : ℕ) : K) * x c.1 ^ ((p.1 : ℕ) - c.2)
    * w c.1 ^ (p.2 : ℕ)

abbrev add_mul_injective {R S : ℕ} {p q : Fin R × Fin S}
    (h : (p.1 : ℕ) + R * p.2 = q.1 + R * q.2) : p = q := by
  have hR : 0 < R := p.1.pos
  have h1 : (p.1 : ℕ) = q.1 := by
    have := congrArg (· % R) h
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.1.isLt, Nat.mod_eq_of_lt q.1.isLt]
      using this
  have h2 : (p.2 : ℕ) = q.2 := by
    have := congrArg (· / R) h
    simpa [Nat.add_mul_div_left _ _ hR, Nat.div_eq_of_lt p.1.isLt, Nat.div_eq_of_lt q.1.isLt]
      using this
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

abbrev derivMatrix_rows_linearIndependent {K : Type*} [Field K] (R : ℕ) [CharP K R]
    {S J : ℕ} {ι : Type*} [Fintype ι] (hJR : J ≤ R) (hRS : R * S ≤ Fintype.card ι * J)
    (x : ι → K) (hx : Function.Injective x) :
    LinearIndependent K (derivMatrix R S J x (fun i => x i ^ R)).row := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg p
  have hRS0 : 0 < R * S := Nat.mul_pos p.1.pos p.2.pos
  let G : K[X] := ∑ q : Fin R × Fin S, C (g q) * X ^ ((q.1 : ℕ) + R * q.2)
  have hval : ∀ i : ι, ∀ k : Fin J, (derivative^[k] G).eval (x i) = 0 := by
    intro i k
    have h1 := congrFun hg (i, k)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
    rw [← h1, iterate_derivative_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [iterate_derivative_C_mul, eval_mul, eval_C, eval_iterate_derivative_X_pow_add_mul R]
    simp only [Matrix.row, derivMatrix, mul_assoc]
  have hdeg : G.natDegree < (Finset.univ.image x).card * J := by
    rw [Finset.card_image_of_injective _ hx, Finset.card_univ]
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := R * S - 1) ?_)
      (by omega)
    intro q _
    refine (natDegree_C_mul_X_pow_le _ _).trans ?_
    have hq1 := q.1.isLt
    have hq2 := q.2.isLt
    have : R * (q.2 : ℕ) + R ≤ R * S := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hq2
    omega
  have hG : G = 0 := by
    refine eq_zero_of_iterate_derivative_charP R _ hJR hdeg ?_
    intro z hz k hk
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    exact hval i ⟨k, hk⟩
  have hcoeff := congrArg (fun P : K[X] => P.coeff ((p.1 : ℕ) + R * p.2)) hG
  simp only [G, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at hcoeff
  rw [Finset.sum_eq_single p] at hcoeff
  · simpa using hcoeff
  · intro q _ hqp
    split_ifs with h
    · exact absurd (add_mul_injective h).symm hqp
    · exact mul_zero _
  · intro hp; exact absurd (Finset.mem_univ p) hp

end A004432Det

end

/- ELEM/Nonvanishing/Params.lean -/
section

open QuadraticAlgebra

namespace A004432Det

abbrev Jof_le {R : ℕ} (hR : 1 ≤ R) : Jof R ≤ R := by
  unfold Jof; omega

abbrev le_A0_mul_B0 {q : ℕ} (R : ℕ) (hq : 0 < q) : R ≤ A0 q R * B0 q R := by
  have hsq : 0 < √(q : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hq)
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have key : (R : ℝ) ≤ (A0 q R : ℝ) * B0 q R := by
    calc (R : ℝ) = √((R : ℝ) * √q) * √((R : ℝ) / √q) := by
          rw [← Real.sqrt_mul (by positivity),
            show (R : ℝ) * √q * (R / √q) = R * R by field_simp, Real.sqrt_mul_self hR0]
      _ ≤ A0 q R * B0 q R :=
          mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  exact_mod_cast key

abbrev four_mul_le_card_node {q : ℕ} (R : ℕ) (hq : 0 < q) :
    4 * R ≤ Fintype.card (Node q R) := by
  have h := le_A0_mul_B0 R hq
  simp only [Node, Fintype.card_prod, Fintype.card_fin]
  nlinarith

abbrev R_mul_Sof_le {q : ℕ} (R : ℕ) (hq : 0 < q) :
    R * Sof R ≤ Fintype.card (Node q R) * Jof R := by
  have hn := four_mul_le_card_node R hq
  have h12 : 12 * Sof R ≤ R := by unfold Sof; omega
  have h48 : R ≤ 48 * Jof R := by unfold Jof; omega
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 48 by norm_num)
  calc 48 * (R * Sof R) = 4 * R * (12 * Sof R) := by ring
    _ ≤ 4 * R * R := Nat.mul_le_mul_left _ h12
    _ ≤ Fintype.card (Node q R) * (48 * Jof R) := Nat.mul_le_mul hn h48
    _ = 48 * (Fintype.card (Node q R) * Jof R) := by ring

abbrev two_ceil_sqrt_add_one_le {x : ℝ} {R : ℕ} (hx : 16 * x ≤ (R : ℝ) ^ 2)
    (hR : 6 ≤ R) : 2 * ⌈√x⌉₊ + 1 ≤ R := by
  have hR6 : (6 : ℝ) ≤ R := by exact_mod_cast hR
  have hs : √x ≤ (R : ℝ) / 4 := by
    rw [Real.sqrt_le_left (by positivity)]
    have : ((R : ℝ) / 4) ^ 2 = (R : ℝ) ^ 2 / 16 := by ring
    rw [this]; linarith
  have hc : (⌈√x⌉₊ : ℝ) < √x + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have : ((2 * ⌈√x⌉₊ + 1 : ℕ) : ℝ) < R := by push_cast; linarith
  exact (by exact_mod_cast this : 2 * ⌈√x⌉₊ + 1 < R).le

abbrev sixteen_mul_lt {q R : ℕ} (hq : 3 ≤ q) (hR : q ^ 4 < R) : 16 * q < R ∧ 16 ≤ R := by
  have h9 : 9 ≤ q * q := Nat.mul_le_mul hq hq
  have h27 : 27 ≤ q * q * q := Nat.mul_le_mul h9 hq
  have h4 : q ^ 4 = q * q * q * q := by ring
  have : 16 * q ≤ q * q * q * q := Nat.mul_le_mul_right q (by omega)
  constructor <;> nlinarith

abbrev two_A0_add_one_le {q R : ℕ} (hq : 3 ≤ q) (hR : q ^ 4 < R) : 2 * A0 q R + 1 ≤ R := by
  obtain ⟨h16q, h16⟩ := sixteen_mul_lt hq hR
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hsq : √(q : ℝ) ≤ q :=
    Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast (show 1 ≤ q by omega)))
  have h16q' : (16 : ℝ) * q < R := by exact_mod_cast h16q
  have hmain : 16 * ((R : ℝ) * √q) ≤ (R : ℝ) ^ 2 := by
    have : 16 * √(q : ℝ) ≤ R := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hR0]
  exact two_ceil_sqrt_add_one_le hmain (by omega)

abbrev two_B0_add_one_le {q R : ℕ} (hq : 3 ≤ q) (hR : q ^ 4 < R) : 2 * B0 q R + 1 ≤ R := by
  obtain ⟨-, h16⟩ := sixteen_mul_lt hq hR
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have h16' : (16 : ℝ) ≤ R := by exact_mod_cast h16
  have h1 : (1 : ℝ) ≤ √(q : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    rw [one_pow]; exact_mod_cast (show 1 ≤ q by omega)
  have hdiv : (R : ℝ) / √q ≤ R := div_le_self hR0 h1
  have hmain : 16 * ((R : ℝ) / √q) ≤ (R : ℝ) ^ 2 := by nlinarith
  exact two_ceil_sqrt_add_one_le hmain (by omega)

abbrev redHom_node_injective {q R : ℕ} (hA : 2 * A0 q R + 1 ≤ R) (hB : 2 * B0 q R + 1 ≤ R) :
    Function.Injective (fun n : Node q R => redHom (cq q) R (node q R n)) := by
  intro n n' h
  have hre := congrArg QuadraticAlgebra.re h
  have him := congrArg QuadraticAlgebra.im h
  simp only [redHom_re, redHom_im, node] at hre him
  push_cast at hre him
  rw [sub_left_inj] at hre him
  have h1 := n.1.isLt
  have h1' := n'.1.isLt
  have h2 := n.2.isLt
  have h2' := n'.2.isLt
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    at hre him
  exact Prod.ext (Fin.ext hre) (Fin.ext him)

end A004432Det

end

/- ELEM/Nonvanishing/Main.lean -/
section

open QuadraticAlgebra

namespace A004432Det

abbrev map_redHom_M (q R : ℕ) [Fact R.Prime] [Fact (IsInert (cq q) R)] :
    (M q R).map (redHom (cq q) R) =
      derivMatrix R (Sof R) (Jof R) (fun n => redHom (cq q) R (node q R n))
        (fun n => redHom (cq q) R (node q R n) ^ R) := by
  refine Matrix.ext fun rs zk => ?_
  simp only [Matrix.map_apply, M, derivMatrix, map_mul, map_pow, map_natCast, redHom_star,
    pow_char_eq_star]

abbrev nonvanishing : Nonvanishing := by
  intro q R hq hR hi h4 _h5
  have := Fact.mk hR
  have := Fact.mk hi
  have hq3 : 3 ≤ q := le_trans (by norm_num) hq.large
  have hLI : LinearIndependent (Fp2 (cq q) R) ((M q R).map (redHom (cq q) R)).row := by
    rw [map_redHom_M]
    exact derivMatrix_rows_linearIndependent R (Jof_le hR.one_lt.le)
      (R_mul_Sof_le R (by omega)) _
      (redHom_node_injective (two_A0_add_one_le hq3 h4) (two_B0_add_one_le hq3 h4))
  obtain ⟨f, -, hf⟩ := exists_det_submatrix_ne_zero_of_map (redHom (cq q) R) (M q R) hLI
  exact ⟨f, hf⟩

end A004432Det

end

/- ELEM/Size/Leibniz.lean -/
section

open Matrix Equiv Finset

namespace A004432Det.Size

abbrev norm_det_le_factorial_mul_prod {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (b : n → ℝ) (hb : ∀ i j, ‖A i j‖ ≤ b i) :
    ‖A.det‖ ≤ ((Fintype.card n).factorial : ℝ) * ∏ i, b i := by
  calc ‖A.det‖ = ‖∑ σ : Perm n, Perm.sign σ • ∏ i, A (σ i) i‖ := by rw [det_apply]
    _ ≤ ∑ σ : Perm n, ‖Perm.sign σ • ∏ i, A (σ i) i‖ := norm_sum_le _ _
    _ = ∑ σ : Perm n, ∏ i, ‖A (σ i) i‖ := by
        refine sum_congr rfl fun σ _ => ?_
        rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h, norm_prod]
    _ ≤ ∑ σ : Perm n, ∏ i, b (σ i) := by
        gcongr with σ _ i _
        exact hb (σ i) i
    _ = ∑ _σ : Perm n, ∏ i, b i := by
        refine sum_congr rfl fun σ _ => ?_
        exact Equiv.prod_comp σ b
    _ = ((Fintype.card n).factorial : ℝ) * ∏ i, b i := by
        simp [Fintype.card_perm]

end A004432Det.Size

end

/- ELEM/Size/Embedding.lean -/
section

open QuadraticAlgebra

namespace A004432Det.Size

noncomputable def psi (c : ℕ) : ℂ := ⟨0, Real.sqrt c⟩

abbrev psi_mul_psi {c : ℕ} (_hc : 1 ≤ c) :
    psi c * psi c = (-(c : ℤ)) • (1 : ℂ) + (0 : ℤ) • psi c := by
  have hs := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) c)
  apply Complex.ext <;> simp [psi, zsmul_eq_mul, hs]

noncomputable def emb (c : ℕ) (hc : 1 ≤ c) : OK c →ₐ[ℤ] ℂ :=
  QuadraticAlgebra.lift ⟨psi c, psi_mul_psi hc⟩

abbrev emb_apply {c : ℕ} (hc : 1 ≤ c) (z : OK c) :
    emb c hc z = (z.re : ℂ) + (z.im : ℂ) * psi c := by
  simp [emb, zsmul_eq_mul]

abbrev normSq_emb {c : ℕ} (hc : 1 ≤ c) (z : OK c) :
    Complex.normSq (emb c hc z) = ((QuadraticAlgebra.norm z : ℤ) : ℝ) := by
  have hs := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) c)
  rw [emb_apply, Complex.normSq_apply, QuadraticAlgebra.norm_def]
  simp only [psi, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im]
  push_cast
  linear_combination (z.im : ℝ)^2 * hs

abbrev norm_emb_sq {c : ℕ} (hc : 1 ≤ c) (z : OK c) :
    ‖emb c hc z‖ ^ 2 = ((QuadraticAlgebra.norm z : ℤ) : ℝ) := by
  rw [← normSq_emb hc z, Complex.normSq_eq_norm_sq]

abbrev norm_emb_star {c : ℕ} (hc : 1 ≤ c) (z : OK c) :
    ‖emb c hc (star z)‖ = ‖emb c hc z‖ := by
  have h : ‖emb c hc (star z)‖ ^ 2 = ‖emb c hc z‖ ^ 2 := by
    rw [norm_emb_sq, norm_emb_sq, QuadraticAlgebra.norm_star]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

end A004432Det.Size

end

/- ELEM/Size/Bound.lean -/
section

open QuadraticAlgebra Finset

namespace A004432Det.Size

abbrev cq_four_mul {q : ℕ} (h : 4 ∣ q) : 4 * cq q = q := by
  unfold cq; omega

abbrev two_mul_sum_le (R S : ℕ) :
    2 * ∑ i : Fin R × Fin S, ((i.1 : ℕ) + (i.2 : ℕ)) ≤ R * S * (R + S) := by
  have hR := Finset.sum_range_id_mul_two R
  have hS := Finset.sum_range_id_mul_two S
  have eR : ∑ i : Fin R, (i : ℕ) = ∑ i ∈ range R, i := Fin.sum_univ_eq_sum_range (fun i => i) R
  have eS : ∑ i : Fin S, (i : ℕ) = ∑ i ∈ range S, i := Fin.sum_univ_eq_sum_range (fun i => i) S
  have hsum : ∑ i : Fin R × Fin S, ((i.1 : ℕ) + (i.2 : ℕ)) =
      S * ∑ i : Fin R, (i : ℕ) + R * ∑ i : Fin S, (i : ℕ) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Finset.mul_sum]
  rw [hsum, eR, eS]
  have h1 : R * (R - 1) ≤ R * R := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h2 : S * (S - 1) ≤ S * S := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  nlinarith

noncomputable def Tof (q R : ℕ) : ℝ := 2 * Real.sqrt (R * Real.sqrt q)

abbrev params {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) :
    181 ≤ Real.sqrt q ∧ 100 ≤ Real.sqrt (R / Real.sqrt q) ∧
      Real.sqrt (R * Real.sqrt q) = Real.sqrt (R / Real.sqrt q) * Real.sqrt q ∧
      10000 * Real.sqrt q ≤ R := by
  have hqR : (32768 : ℝ) ≤ q := by exact_mod_cast hq
  have hq4R : (q : ℝ) ^ 4 < R := by exact_mod_cast hq4
  set u : ℝ := Real.sqrt q with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = q := Real.sq_sqrt (by positivity)
  have hu181 : 181 ≤ u := by nlinarith
  have huq : u ≤ q := by nlinarith
  have hq3 : (10000 : ℝ) ≤ (q : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hqR 3
    norm_num at this; linarith
  have hRu : 10000 * u ≤ R := by
    have : 10000 * (q : ℝ) ≤ (q : ℝ) ^ 4 := by nlinarith
    linarith
  have ht0 : 0 ≤ Real.sqrt (R / u) := Real.sqrt_nonneg _
  have ht2 : Real.sqrt (R / u) ^ 2 = R / u := Real.sq_sqrt (by positivity)
  refine ⟨hu181, ?_, ?_, hRu⟩
  · have h : (10000 : ℝ) ≤ R / u := by rw [le_div_iff₀ (by linarith)]; linarith
    nlinarith
  · have h : (Real.sqrt (R / u) * u) ^ 2 = R * u := by
      rw [mul_pow, ht2]; field_simp
    rw [← h, Real.sqrt_sq (mul_nonneg ht0 hu0)]

abbrev one_le_Tof {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) : 1 ≤ Tof q R := by
  obtain ⟨hu, ht, hst, -⟩ := params hq hq4
  unfold Tof; rw [hst]; nlinarith

abbrev Tof_le {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) : Tof q R ≤ R := by
  obtain ⟨hu, -, -, hRu⟩ := params hq hq4
  have hs0 : 0 ≤ Real.sqrt (R * Real.sqrt q) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (R * Real.sqrt q) ^ 2 = R * Real.sqrt q :=
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  unfold Tof
  nlinarith

abbrev log_Tof {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) :
    Real.log (Tof q R) = Real.log 2 + Real.log R / 2 + Real.log q / 4 := by
  obtain ⟨hu, -, -, hRu⟩ := params hq hq4
  have hR : (0 : ℝ) < R := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hs : 0 < Real.sqrt (R * Real.sqrt q) := Real.sqrt_pos.mpr (by positivity)
  unfold Tof
  rw [Real.log_mul (by norm_num) hs.ne', Real.log_sqrt (by positivity),
    Real.log_mul hR.ne' (by positivity), Real.log_sqrt hq0.le]
  ring

abbrev node_sq_le {u t a b c : ℝ} (hu : 181 ≤ u) (ht : 100 ≤ t) (hc : c=u^2/4)
    (ha : a^2≤(t*u+1)^2) (hb : b^2≤(t+1)^2) :
    a*a+0*a*b-(-c)*b*b≤(2*(t*u))^2 := by
  have hbig : (100:ℝ)*181 ≤ t*u := mul_le_mul ht hu (by norm_num) (by linarith)
  have hA : (t*u+1)^2 ≤ (3/2*(t*u))^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hB : (t+1)^2 ≤ (2*t)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hB' := mul_le_mul_of_nonneg_left (hb.trans hB) (by positivity : 0 ≤ u^2/4)
  rw [hc]
  nlinarith only [ha,hA,hB',sq_nonneg (t*u)]

abbrev sq_sub_le {x A s : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 2 * A) (hA : A < s + 1) :
    (x - A) ^ 2 ≤ (s + 1) ^ 2 := by
  have h1 : (x - A) ^ 2 ≤ A ^ 2 := by nlinarith
  nlinarith

abbrev norm_node_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : q ^ 4 < R)
    (hc1 : 1 ≤ cq q) (n : Node q R) : ‖emb (cq q) hc1 (node q R n)‖ ≤ Tof q R := by
  obtain ⟨hu, ht, hst, -⟩ := params hq hq4
  have hcR : 4 * (cq q : ℝ) = q := by exact_mod_cast cq_four_mul hq4div
  have hu2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt (Nat.cast_nonneg _)
  have hc : (cq q : ℝ) = Real.sqrt q ^ 2 / 4 := by rw [hu2]; linarith
  have hi : ((n.1 : ℕ) : ℝ) ≤ 2 * (A0 q R : ℝ) := by
    have := n.1.isLt; exact_mod_cast (by omega : (n.1 : ℕ) ≤ 2 * A0 q R)
  have hj : ((n.2 : ℕ) : ℝ) ≤ 2 * (B0 q R : ℝ) := by
    have := n.2.isLt; exact_mod_cast (by omega : (n.2 : ℕ) ≤ 2 * B0 q R)
  have hA0 : (A0 q R : ℝ) < Real.sqrt (R * Real.sqrt q) + 1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have hB0 : (B0 q R : ℝ) < Real.sqrt (R / Real.sqrt q) + 1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  rw [hst] at hA0
  have ha := sq_sub_le (Nat.cast_nonneg _) hi hA0
  have hb := sq_sub_le (Nat.cast_nonneg _) hj hB0
  have key : ((QuadraticAlgebra.norm (node q R n) : ℤ) : ℝ) ≤ Tof q R ^ 2 := by
    rw [QuadraticAlgebra.norm_def]
    unfold Tof
    rw [hst]
    simp only [node]
    push_cast
    exact node_sq_le hu ht hc ha hb
  rw [← norm_emb_sq hc1] at key
  have hT0 : 0 ≤ Tof q R := by unfold Tof; positivity
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hT0 two_ne_zero).mp key

noncomputable def rowBound (q R : ℕ) (i : Row R) : ℝ :=
  Tof q R ^ ((i.1 : ℕ) + (i.2 : ℕ)) * ((R : ℝ) / Tof q R) ^ Jof R

abbrev entry_real_le {R T e : ℝ} {r s k J Rn : ℕ} (hRn : (Rn : ℝ) = R) (hT1 : 1 ≤ T)
    (hRT : 1 ≤ R / T) (he0 : 0 ≤ e) (he : e ≤ T) (hr : r < Rn) (hk : k ≤ J) :
    ((r.descFactorial k : ℕ) : ℝ) * e ^ (r - k) * e ^ s ≤ T ^ (r + s) * (R / T) ^ J := by
  have hT0 : 0 < T := by linarith
  have hR0 : 0 ≤ R := by
    have := (le_div_iff₀ hT0).mp hRT
    linarith
  by_cases hkr : k ≤ r
  · have hd : ((r.descFactorial k : ℕ) : ℝ) ≤ R ^ k := by
      have h1 : r.descFactorial k ≤ r ^ k := Nat.descFactorial_le_pow r k
      have h2 : r ^ k ≤ Rn ^ k := Nat.pow_le_pow_left hr.le k
      rw [← hRn]; exact_mod_cast h1.trans h2
    have hRk : R ^ k = (R / T) ^ k * T ^ k := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hT0.ne')]
    have hpow : T ^ (r - k) * T ^ k = T ^ r := by
      rw [← pow_add, Nat.sub_add_cancel hkr]
    calc ((r.descFactorial k : ℕ) : ℝ) * e ^ (r - k) * e ^ s
        ≤ R ^ k * T ^ (r - k) * T ^ s := by
          have h1 := pow_le_pow_left₀ he0 he (r - k)
          have h2 := pow_le_pow_left₀ he0 he s
          have h3 : 0 ≤ R ^ k := pow_nonneg hR0 k
          have h4 : 0 ≤ T ^ (r - k) := by positivity
          exact mul_le_mul (mul_le_mul hd h1 (by positivity) h3) h2 (by positivity)
            (mul_nonneg h3 h4)
      _ = (R / T) ^ k * (T ^ (r - k) * T ^ k) * T ^ s := by rw [hRk]; ring
      _ = (R / T) ^ k * T ^ (r + s) := by rw [hpow, pow_add]; ring
      _ ≤ (R / T) ^ J * T ^ (r + s) := by
          gcongr
      _ = T ^ (r + s) * (R / T) ^ J := by ring
  · have hd : r.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [hd]
    have : 0 ≤ T ^ (r + s) * (R / T) ^ J := by positivity
    simpa using this

abbrev norm_entry_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : q ^ 4 < R)
    (hc1 : 1 ≤ cq q) (f : Row R → Col q R) (i j : Row R) :
    ‖emb (cq q) hc1 (M q R i (f j))‖ ≤ rowBound q R i := by
  have hT1 := one_le_Tof hq hq4
  have hTR := Tof_le hq hq4
  have hRT : 1 ≤ (R : ℝ) / Tof q R := by rw [le_div_iff₀ (by linarith)]; linarith
  have he := norm_node_le hq hq4div hq4 hc1 (f j).1
  unfold M rowBound
  rw [map_mul, map_mul, map_pow, map_pow, map_natCast, norm_mul, norm_mul, norm_pow, norm_pow,
    norm_emb_star, Complex.norm_natCast]
  exact entry_real_le rfl hT1 hRT (norm_nonneg _) he i.1.isLt ((f j).2.isLt).le

abbrev norm_minor_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : q ^ 4 < R)
    (hc1 : 1 ≤ cq q) (f : Row R → Col q R) :
    ‖emb (cq q) hc1 (minor q R f)‖ ≤
      ((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i := by
  have h := norm_det_le_factorial_mul_prod
    ((emb (cq q) hc1 : OK (cq q) →+* ℂ).mapMatrix ((M q R).submatrix id f)) (rowBound q R)
    (fun i j => norm_entry_le hq hq4div hq4 hc1 f i j)
  have hcard : Fintype.card (Row R) = R * Sof R := by simp [Row]
  rw [hcard, ← RingHom.map_det] at h
  exact h

abbrev log_rowBound {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) (i : Row R) :
    Real.log (rowBound q R i) = (((i.1 : ℕ) + (i.2 : ℕ) : ℕ) : ℝ) * Real.log (Tof q R) +
      (Jof R : ℝ) * (Real.log R - Real.log (Tof q R)) := by
  have hT0 : 0 < Tof q R := by linarith [one_le_Tof hq hq4]
  have hR0 : (0 : ℝ) < R := by linarith [Tof_le hq hq4]
  unfold rowBound
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_div hR0.ne' hT0.ne']

abbrev one_le_rowBound {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) (i : Row R) :
    1 ≤ rowBound q R i := by
  have hT1 := one_le_Tof hq hq4
  have hTR := Tof_le hq hq4
  have hRT : 1 ≤ (R : ℝ) / Tof q R := by rw [le_div_iff₀ (by linarith)]; linarith
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hT1) (one_le_pow₀ hRT)

abbrev log_Delta_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : q ^ 4 < R)
    (f : Row R → Col q R) :
    Real.log (Delta q R f) ≤
      2 * (Real.log ((R * Sof R).factorial : ℝ) + ∑ i, Real.log (rowBound q R i)) := by
  have hc1 : 1 ≤ cq q := by have := cq_four_mul hq4div; omega
  have hD := norm_minor_le hq hq4div hq4 hc1 f
  have hb1 := one_le_rowBound hq hq4
  have hprod1 : 1 ≤ ∏ i, rowBound q R i := by
    exact Finset.one_le_prod (fun i _ => hb1 i)
  have hfac1 : (1 : ℝ) ≤ ((R * Sof R).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hP1 := one_le_mul_of_one_le_of_one_le hfac1 hprod1
  have hlogP : Real.log (((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i) =
      Real.log ((R * Sof R).factorial : ℝ) + ∑ i, Real.log (rowBound q R i) := by
    rw [Real.log_mul (by positivity) (by linarith),
      Real.log_prod (fun i _ => (by linarith [hb1 i] : rowBound q R i ≠ 0))]
  rw [← hlogP]
  have hDelta : Delta q R f = ‖emb (cq q) hc1 (minor q R f)‖ ^ 2 := by
    rw [norm_emb_sq]; rfl
  have hle : Delta q R f ≤ (((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i) ^ 2 := by
    rw [hDelta]; exact pow_le_pow_left₀ (norm_nonneg _) hD 2
  rcases (show (0 : ℝ) ≤ Delta q R f by rw [hDelta]; positivity).eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero]
    have := Real.log_nonneg hP1
    linarith
  · calc Real.log (Delta q R f)
        ≤ Real.log ((((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i) ^ 2) :=
          Real.log_le_log h0 hle
      _ = 2 * Real.log (((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i) := by
          rw [Real.log_pow]; norm_num

abbrev final_arith {R S J lR lT lN sm lF lB Y l2 lq : ℝ} (hR : 0 < R) (hS : 0 < S)
    (hS12 : S * 12 ≤ R) (hJ48 : J * 48 ≤ R + 47) (hlT0 : 0 ≤ lT) (hlTR : lT ≤ lR)
    (hlN : lN ≤ 2 * lR) (hsm : 2 * sm ≤ R * S * (R + S)) (hlF : lF ≤ R * S * lN)
    (hlB : lB = sm * lT + R * S * (J * (lR - lT)))
    (hY : Y ≤ 2 * (lF + lB)) (hlT : lT = l2 + lR / 2 + lq / 4) :
    Y / (R ^ 2 * S) ≤ 9 / 16 * lR + 25 / 96 * lq + 25 / 24 * l2 + 6 * lR / R := by
  rw [div_le_iff₀ (by positivity)]
  have hRS0 : 0 ≤ R * S := by positivity
  have pa : 2 * lF ≤ 4 * (R * S * lR) := by nlinarith
  have pb : 2 * sm * lT ≤ 13 / 12 * (R ^ 2 * S * lT) := by
    have h1 := mul_le_mul_of_nonneg_right hsm hlT0
    have h2 : R * S * (R + S) ≤ 13 / 12 * (R ^ 2 * S) := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 hlT0
    linarith
  have pc : 2 * (R * S * (J * (lR - lT))) ≤ R ^ 2 * S * (lR - lT) / 24 + 2 * (R * S * lR) := by
    have hd : 0 ≤ lR - lT := by linarith
    have h1 : J ≤ R / 48 + 1 := by linarith
    have h2 : 0 ≤ R * S * (lR - lT) := mul_nonneg hRS0 hd
    have h3 : 0 ≤ R * S * lT := mul_nonneg hRS0 hlT0
    have h4 := mul_le_mul_of_nonneg_left h1 h2
    nlinarith
  have hrhs : (9 / 16 * lR + 25 / 96 * lq + 25 / 24 * l2 + 6 * lR / R) * (R ^ 2 * S) =
      R ^ 2 * S * (25 / 24 * lT + lR / 24) + 6 * (R * S * lR) := by
    rw [hlT]; field_simp; ring
  rw [hrhs, hlB] at *
  nlinarith

abbrev sizeBound : A004432Det.SizeBound := by
  intro q R hq _hRp _hRi hq4 _hR5 f _hf
  have hq0 := hq.large
  have hq4div := hq.four
  have hT1 := one_le_Tof hq0 hq4
  have hTR := Tof_le hq0 hq4
  have hR0 : (0 : ℝ) < R := by linarith
  have hS1 : 1 ≤ Sof R := by
    have h : (12 : ℝ) ≤ R := by
      obtain ⟨hu, -, -, hRu⟩ := params hq0 hq4
      linarith
    have : 12 ≤ R := by exact_mod_cast h
    unfold Sof; omega
  have hSpos : (0 : ℝ) < Sof R := by exact_mod_cast hS1
  have hS12 : (Sof R : ℝ) * 12 ≤ R := by exact_mod_cast Nat.div_mul_le_self R 12
  have hJ48 : (Jof R : ℝ) * 48 ≤ R + 47 := by
    have : (R + 47) / 48 * 48 ≤ R + 47 := Nat.div_mul_le_self _ _
    exact_mod_cast this
  have hNR : ((R * Sof R : ℕ) : ℝ) = R * Sof R := by push_cast; ring
  have hNpos : (0 : ℝ) < ((R * Sof R : ℕ) : ℝ) := by rw [hNR]; positivity
  have hlogfac : Real.log ((R * Sof R).factorial : ℝ) ≤
      (R : ℝ) * Sof R * Real.log ((R * Sof R : ℕ) : ℝ) := by
    have h : ((R * Sof R).factorial : ℝ) ≤ ((R * Sof R : ℕ) : ℝ) ^ (R * Sof R) := by
      exact_mod_cast Nat.factorial_le_pow _
    calc Real.log ((R * Sof R).factorial : ℝ)
        ≤ Real.log (((R * Sof R : ℕ) : ℝ) ^ (R * Sof R)) := Real.log_le_log (by positivity) h
      _ = (R : ℝ) * Sof R * Real.log ((R * Sof R : ℕ) : ℝ) := by
          rw [Real.log_pow, hNR]
  have hlN : Real.log ((R * Sof R : ℕ) : ℝ) ≤ 2 * Real.log R := by
    have h : ((R * Sof R : ℕ) : ℝ) ≤ (R : ℝ) ^ 2 := by
      rw [hNR]
      have : (Sof R : ℝ) ≤ R := by linarith
      nlinarith
    calc Real.log ((R * Sof R : ℕ) : ℝ) ≤ Real.log ((R : ℝ) ^ 2) := Real.log_le_log hNpos h
      _ = 2 * Real.log R := by rw [Real.log_pow]; norm_num
  have hsumb : ∑ i : Row R, Real.log (rowBound q R i) =
      ((∑ i : Row R, ((i.1 : ℕ) + (i.2 : ℕ)) : ℕ) : ℝ) * Real.log (Tof q R) +
        (R : ℝ) * Sof R * ((Jof R : ℝ) * (Real.log R - Real.log (Tof q R))) := by
    simp only [log_rowBound hq0 hq4, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    simp [Row, Finset.sum_add_distrib]
    ring
  have hsum2 : 2 * ((∑ i : Row R, ((i.1 : ℕ) + (i.2 : ℕ)) : ℕ) : ℝ) ≤
      (R : ℝ) * Sof R * (R + Sof R) := by
    exact_mod_cast two_mul_sum_le R (Sof R)
  exact final_arith hR0 hSpos hS12 hJ48 (Real.log_nonneg hT1)
    (Real.log_le_log (by linarith) hTR) hlN hsum2 hlogfac hsumb (log_Delta_le hq0 hq4div hq4 f)
    (log_Tof hq0 hq4)

end A004432Det.Size

end

/- ELEM/Divisibility/Det.lean -/
section

open Matrix

namespace A004432Det.Divisibility

abbrev det_eq_one_of_fst_unitriangular {K : Type*} [CommRing K] {R S : ℕ}
    (U : Matrix (Fin R × Fin S) (Fin R × Fin S) K) (hdiag : ∀ i, U i i = 1)
    (hlow : ∀ i j, i ≠ j → ¬ (j.1 < i.1) → U i j = 0) : U.det = 1 := by
  classical
  let e : Fin R × Fin S ≃ Lex (Fin R × Fin S) := toLex
  rw [← det_reindex_self e U]
  have htri : (reindex e e U).IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    simp only [reindex_apply, submatrix_apply]
    apply hlow
    · intro h
      exact (ne_of_lt hij') (e.symm.injective h)
    · intro h
      have h1 : (ofLex j).1 < (ofLex i).1 := h
      rcases Prod.Lex.lt_iff.mp hij' with h2 | ⟨h2, -⟩
      · exact absurd (h1.trans h2) (lt_irrefl _)
      · exact absurd (h2 ▸ h1) (lt_irrefl _)
  rw [det_of_isLowerTriangular _ htri]
  refine Finset.prod_eq_one fun i _ => ?_
  simp only [reindex_apply, submatrix_apply]
  exact hdiag _

abbrev det_submatrix_mul_of_fst_unitriangular {K : Type*} [CommRing K] {R S : ℕ} {ι : Type*}
    (U : Matrix (Fin R × Fin S) (Fin R × Fin S) K) (hdiag : ∀ i, U i i = 1)
    (hlow : ∀ i j, i ≠ j → ¬ (j.1 < i.1) → U i j = 0)
    (M : Matrix (Fin R × Fin S) ι K) (f : Fin R × Fin S → ι) :
    ((U * M).submatrix id f).det = (M.submatrix id f).det := by
  have h : (U * M).submatrix id f = U * M.submatrix id f := by
    ext i j
    simp [Matrix.mul_apply]
  rw [h, det_mul, det_eq_one_of_fst_unitriangular U hdiag hlow, one_mul]

abbrev pow_sum_dvd_det {K : Type*} [CommRing K] {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m K) (x : K) (e : m → ℕ) (h : ∀ i j, x ^ e i ∣ A i j) :
    x ^ (∑ i, e i) ∣ A.det := by
  rw [det_apply]
  refine Finset.dvd_sum fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  apply Dvd.dvd.mul_left
  rw [← Equiv.sum_comp σ e, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => h (σ i) i

end A004432Det.Divisibility

end

/- ELEM/Divisibility/Rows.lean -/
section

open Polynomial QuadraticAlgebra Finset

namespace A004432Det.Divisibility

section poly

variable {K : Type*} [CommRing K]

abbrev iterate_derivative_add' (k : ℕ) (a b : K[X]) :
    derivative^[k] (a + b) = derivative^[k] a + derivative^[k] b := by
  simp_rw [← Module.End.pow_apply, map_add]

abbrev pow_dvd_eval_iterate_derivative (p : ℕ) {z t : K} (hz : (p : K) ∣ z ^ p - t) :
    ∀ (h k : ℕ) (G : K[X]), (p : K) ^ h ∣ (derivative^[k] (G * (X ^ p - C t) ^ h)).eval z := by
  intro h
  induction h with
  | zero => intro k G; simp
  | succ h ih =>
    intro k
    induction k with
    | zero =>
      intro G
      simp only [Function.iterate_zero, id_eq, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
      exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hz _) _
    | succ k ihk =>
      intro G
      have hd : derivative (G * (X ^ p - C t) ^ (h + 1)) =
          derivative G * (X ^ p - C t) ^ (h + 1) +
            C (p : K) * ((G * C ((h + 1 : ℕ) : K) * X ^ (p - 1)) * (X ^ p - C t) ^ h) := by
        rw [derivative_mul, derivative_pow, derivative_sub, derivative_X_pow, derivative_C,
          Nat.add_one_sub_one]
        ring
      rw [Function.iterate_succ_apply, hd, iterate_derivative_add', iterate_derivative_C_mul,
        eval_add, eval_mul, eval_C]
      exact dvd_add (ihk _) (by rw [pow_succ']; exact mul_dvd_mul_left _ (ih k _))

abbrev expand_row (p r s h : ℕ) (hph : p * h ≤ r) (t : K) :
    C (t ^ s) * X ^ (r - p * h) * (X ^ p - C t) ^ h =
      ∑ i ∈ range (h + 1), C ((-1) ^ i * (h.choose i : K) * t ^ (s + i)) * X ^ (r - p * i) := by
  rw [show (X ^ p - C t : K[X]) = -C t + X ^ p by ring, add_pow, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hih : i ≤ h := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hpi : p * i ≤ p * h := Nat.mul_le_mul_left p hih
  have hsplit : r - p * i = (r - p * h) + p * (h - i) := by
    rw [Nat.mul_sub]
    generalize p * i = a at *
    generalize p * h = b at *
    omega
  rw [hsplit]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, pow_add, pow_mul]
  ring

abbrev eval_iterate_derivative_row (p r s h k : ℕ) (hph : p * h ≤ r) (z t : K) :
    (derivative^[k] (C (t ^ s) * X ^ (r - p * h) * (X ^ p - C t) ^ h)).eval z =
      ∑ i ∈ range (h + 1), (-1) ^ i * (h.choose i : K) *
        (((r - p * i).descFactorial k : ℕ) * z ^ (r - p * i - k) * t ^ (s + i)) := by
  rw [expand_row p r s h hph, iterate_derivative_sum, eval_finsetSum]
  refine sum_congr rfl fun i _ => ?_
  rw [iterate_derivative_C_mul, iterate_derivative_X_pow_eq_natCast_mul, eval_mul, eval_C,
    eval_mul, eval_natCast, eval_pow, eval_X]
  ring

end poly

def hgt (p S r s : ℕ) : ℕ := min (r / p) (S - 1 - s)

abbrev mul_hgt_le (p S r s : ℕ) : p * hgt p S r s ≤ r :=
  (Nat.mul_le_mul_left p (min_le_left _ _)).trans (Nat.mul_div_le r p)

def Umat (K : Type*) [CommRing K] (R S p : ℕ) : Matrix (Fin R × Fin S) (Fin R × Fin S) K :=
  fun a b =>
    if (a.2 : ℕ) ≤ b.2 ∧ (b.2 : ℕ) - a.2 ≤ hgt p S a.1 a.2 ∧ (b.1 : ℕ) + p * ((b.2 : ℕ) - a.2) = a.1
    then (-1) ^ ((b.2 : ℕ) - a.2) * ((hgt p S a.1 a.2).choose ((b.2 : ℕ) - a.2) : K) else 0

abbrev Umat_diag (K : Type*) [CommRing K] (R S p : ℕ) (a : Fin R × Fin S) :
    Umat K R S p a a = 1 := by
  simp [Umat]

abbrev Umat_low (K : Type*) [CommRing K] (R S p : ℕ) (hp : 0 < p) (a b : Fin R × Fin S)
    (hab : a ≠ b) (hlt : ¬ (b.1 < a.1)) : Umat K R S p a b = 0 := by
  unfold Umat
  rw [if_neg]
  rintro ⟨h1, -, h3⟩
  rcases Nat.eq_zero_or_pos ((b.2 : ℕ) - a.2) with h0 | h0
  · apply hab
    rw [h0, mul_zero, add_zero] at h3
    exact Prod.ext (Fin.ext h3.symm) (Fin.ext (by omega))
  · apply hlt
    have : 0 < p * ((b.2 : ℕ) - a.2) := Nat.mul_pos hp h0
    show (b.1 : ℕ) < a.1
    omega

variable (q R : ℕ)

noncomputable def Mtil (p : ℕ) : Matrix (Row R) (Col q R) (OK (cq q)) := fun rs zk =>
  (derivative^[zk.2] (C (star (node q R zk.1) ^ (rs.2 : ℕ)) *
      X ^ ((rs.1 : ℕ) - p * hgt p (Sof R) rs.1 rs.2) *
      (X ^ p - C (star (node q R zk.1))) ^ hgt p (Sof R) rs.1 rs.2)).eval (node q R zk.1)

abbrev sum_fst_Umat_mul (p : ℕ) (rs : Row R) (zk : Col q R) (y : Fin (Sof R)) :
    ∑ x : Fin R, Umat (OK (cq q)) R (Sof R) p rs (x, y) * M q R (x, y) zk =
      if (rs.2 : ℕ) ≤ y ∧ (y : ℕ) - rs.2 ≤ hgt p (Sof R) rs.1 rs.2 then
        (-1) ^ ((y : ℕ) - rs.2) * ((hgt p (Sof R) rs.1 rs.2).choose ((y : ℕ) - rs.2) : OK (cq q)) *
          ((((rs.1 : ℕ) - p * ((y : ℕ) - rs.2)).descFactorial zk.2 : ℕ) *
            node q R zk.1 ^ ((rs.1 : ℕ) - p * ((y : ℕ) - rs.2) - zk.2) *
            star (node q R zk.1) ^ (y : ℕ))
      else 0 := by
  obtain ⟨r, s⟩ := rs
  set h := hgt p (Sof R) r s
  split_ifs with hc
  · have hle : p * ((y : ℕ) - s) ≤ r :=
      (Nat.mul_le_mul_left p hc.2).trans (mul_hgt_le p (Sof R) r s)
    have hlt : (r : ℕ) - p * ((y : ℕ) - s) < R := by omega
    rw [sum_eq_single ⟨(r : ℕ) - p * ((y : ℕ) - s), hlt⟩]
    · rw [Umat, if_pos ⟨hc.1, hc.2, by simp only; omega⟩]
      rfl
    · intro x _ hx
      rw [Umat, if_neg, zero_mul]
      rintro ⟨-, -, h3⟩
      apply hx
      ext
      simp only at h3 ⊢
      omega
    · simp
  · refine sum_eq_zero fun x _ => ?_
    rw [Umat, if_neg (fun h' => hc ⟨h'.1, h'.2.1⟩), zero_mul]

abbrev Umat_mul_M (p : ℕ) : Umat (OK (cq q)) R (Sof R) p * M q R = Mtil q R p := by
  refine Matrix.ext fun rs zk => ?_
  obtain ⟨r, s⟩ := rs
  set h := hgt p (Sof R) r s with hh
  rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_comm]
  simp_rw [sum_fst_Umat_mul q R p (r, s) zk]
  rw [Mtil, eval_iterate_derivative_row p r s h zk.2 (mul_hgt_le p (Sof R) r s)]

  set F : ℕ → OK (cq q) := fun y =>
    if (s : ℕ) ≤ y ∧ y - s ≤ h then
      (-1) ^ (y - s) * (h.choose (y - s) : OK (cq q)) *
        ((((r : ℕ) - p * (y - s)).descFactorial zk.2 : ℕ) *
          node q R zk.1 ^ ((r : ℕ) - p * (y - s) - zk.2) * star (node q R zk.1) ^ y)
    else 0 with hF
  have hS : (s : ℕ) + (h + 1) ≤ Sof R := by
    have : h ≤ Sof R - 1 - s := min_le_right _ _
    have := s.isLt
    omega
  refine (Fin.sum_univ_eq_sum_range F (Sof R)).trans ?_
  have hsub : Ico (s : ℕ) (s + (h + 1)) ⊆ range (Sof R) := by
    intro y hy
    simp only [mem_Ico] at hy
    simp only [mem_range]
    omega
  rw [← sum_subset hsub]
  · rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ h := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [hF]
    simp only [Nat.add_sub_cancel_left, le_add_iff_nonneg_right, zero_le, true_and, hi', if_true]
  · intro y _ hy
    simp only [mem_Ico, not_and, not_lt] at hy
    rw [hF]
    simp only
    rw [if_neg]
    rintro ⟨h1, h2⟩
    have := hy h1
    omega

abbrev minor_eq_det_Mtil {p : ℕ} (hp : 0 < p) (f : Row R → Col q R) :
    minor q R f = ((Mtil q R p).submatrix id f).det := by
  rw [minor, ← Umat_mul_M q R p, det_submatrix_mul_of_fst_unitriangular _ (Umat_diag _ _ _ p)
    (Umat_low _ _ _ p hp)]

abbrev pow_dvd_minor {p : ℕ} (hp : p.Prime) (hi : IsInert (cq q) p) (f : Row R → Col q R) :
    (p : OK (cq q)) ^ (∑ i : Row R, hgt p (Sof R) i.1 i.2) ∣ minor q R f := by
  classical
  rw [minor_eq_det_Mtil q R hp.pos]
  refine pow_sum_dvd_det _ _ (fun i : Row R => hgt p (Sof R) i.1 i.2) fun i j => ?_
  exact pow_dvd_eval_iterate_derivative p (frobenius_dvd hp hi _) _ _ _

abbrev pow_two_mul_dvd_norm_minor {p : ℕ} (hp : p.Prime) (hi : IsInert (cq q) p)
    (f : Row R → Col q R) :
    (p : ℤ) ^ (2 * ∑ i : Row R, hgt p (Sof R) i.1 i.2) ∣ QuadraticAlgebra.norm (minor q R f) := by
  obtain ⟨y, hy⟩ := pow_dvd_minor q R hp hi f
  rw [hy, map_mul, map_pow, QuadraticAlgebra.norm_natCast, ← pow_mul]
  exact dvd_mul_right _ _

end A004432Det.Divisibility

end

/- ELEM/Divisibility/Count.lean -/
section

open Finset

namespace A004432Det.Divisibility

abbrev two_mul_sum_range_id_real (n : ℕ) : 2 * ∑ j ∈ range n, (j : ℝ) = n * ((n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

abbrev two_mul_sum_min_ge (k S : ℕ) :
    2 * (S : ℝ) * k - (k : ℝ) ^ 2 - k ≤ 2 * ∑ j ∈ range S, ((min k j : ℕ) : ℝ) := by
  rcases le_total S k with hSk | hkS
  · have : ∑ j ∈ range S, ((min k j : ℕ) : ℝ) = ∑ j ∈ range S, (j : ℝ) :=
      sum_congr rfl fun j hj => by
        rw [min_eq_right (by have := mem_range.mp hj; omega)]
    rw [this, two_mul_sum_range_id_real]
    have : (S : ℝ) ≤ k := by exact_mod_cast hSk
    nlinarith
  · rw [← sum_range_add_sum_Ico _ hkS]
    have h1 : ∑ j ∈ range k, ((min k j : ℕ) : ℝ) = ∑ j ∈ range k, (j : ℝ) :=
      sum_congr rfl fun j hj => by
        rw [min_eq_right (by have := mem_range.mp hj; omega)]
    have h2 : ∑ j ∈ Ico k S, ((min k j : ℕ) : ℝ) = ∑ j ∈ Ico k S, (k : ℝ) :=
      sum_congr rfl fun j hj => by
        rw [min_eq_left (mem_Ico.mp hj).1]
    rw [h1, h2, mul_add, two_mul_sum_range_id_real, sum_const, Nat.card_Ico, nsmul_eq_mul,
      Nat.cast_sub hkS]
    ring_nf
    exact le_refl _

abbrev floor_sum_ge (p : ℕ) (hp : 0 < p) (R : ℕ) :
    (R : ℝ) * ((R : ℝ) - p) ≤ 2 * p * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) := by
  induction R using Nat.strong_induction_on with
  | _ R ih =>
    rcases lt_or_ge R p with hRp | hRp
    · have h0 : 0 ≤ ∑ r ∈ range R, ((r / p : ℕ) : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
      have : ((R : ℝ) - p) < 0 := by
        have : (R : ℝ) < p := by exact_mod_cast hRp
        linarith
      have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
      have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
      nlinarith
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hRp
      have hm : m < p + m := by omega
      have ihm := ih m hm
      rw [sum_range_add]
      have hzero : ∑ x ∈ range p, ((x / p : ℕ) : ℝ) = 0 :=
        sum_eq_zero fun x hx => by rw [Nat.div_eq_of_lt (mem_range.mp hx), Nat.cast_zero]
      have hstep : ∀ x : ℕ, (((p + x) / p : ℕ) : ℝ) = ((x / p : ℕ) : ℝ) + 1 := fun x => by
        rw [add_comm p x, Nat.add_div_right x hp, Nat.cast_add, Nat.cast_one]
      rw [hzero, sum_congr rfl fun x _ => hstep x, sum_add_distrib, sum_const, card_range,
        nsmul_eq_mul, mul_one, Nat.cast_add]
      nlinarith

abbrev sum_range_sq_le (R : ℕ) : ∑ r ∈ range R, ((r : ℝ)) ^ 2 ≤ (R : ℝ) ^ 3 / 3 := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ]
    push_cast
    have : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    nlinarith

abbrev sum_range_le (R : ℕ) : ∑ r ∈ range R, (r : ℝ) ≤ (R : ℝ) ^ 2 / 2 := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ]
    push_cast
    have : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    nlinarith

abbrev two_mul_sum_hgt_ge (p R S : ℕ) (hp : 0 < p) :
    (S : ℝ) * R * (R - p) / p - (R : ℝ) ^ 3 / (3 * p ^ 2) - (R : ℝ) ^ 2 / (2 * p) ≤
      2 * ∑ i : Fin R × Fin S, (hgt p S i.1 i.2 : ℝ) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hrow : ∀ r : Fin R, ∑ s : Fin S, (hgt p S r s : ℝ) =
      ((∑ j ∈ range S, min ((r : ℕ) / p) j : ℕ) : ℝ) := by
    intro r
    rw [← Nat.cast_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun s => hgt p S r s) S]
    exact sum_range_reflect (fun j => min ((r : ℕ) / p) j) S
  have hper : ∀ r : ℕ, 2 * (S : ℝ) * ((r / p : ℕ) : ℝ) - ((r : ℝ) / p) ^ 2 - (r : ℝ) / p ≤
      2 * ((∑ j ∈ range S, min (r / p) j : ℕ) : ℝ) := by
    intro r
    have hk0 : (0 : ℝ) ≤ ((r / p : ℕ) : ℝ) := Nat.cast_nonneg _
    have hk : ((r / p : ℕ) : ℝ) ≤ (r : ℝ) / p := Nat.cast_div_le
    generalize r / p = k at hk hk0 ⊢
    have h1 := two_mul_sum_min_ge k S
    rw [Nat.cast_sum]
    nlinarith
  rw [Fintype.sum_prod_type]
  simp_rw [hrow]
  rw [Fin.sum_univ_eq_sum_range (fun r => ((∑ j ∈ range S, min (r / p) j : ℕ) : ℝ)) R]
  have hfl : (R : ℝ) * (R - p) ≤ 2 * p * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) :=
    floor_sum_ge p hp R
  have hsum := sum_le_sum fun r (_ : r ∈ range R) => hper r
  rw [← mul_sum] at hsum
  have e1 : ∑ r ∈ range R, (2 * (S : ℝ) * ((r / p : ℕ) : ℝ) - ((r : ℝ) / p) ^ 2 - (r : ℝ) / p) =
      2 * S * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) - (∑ r ∈ range R, (r : ℝ) ^ 2) / p ^ 2 -
        (∑ r ∈ range R, (r : ℝ)) / p := by
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_div, sum_div]
    simp only [div_pow]
  rw [e1] at hsum
  have a1 : (S : ℝ) * R * (R - p) / p ≤ 2 * S * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) := by
    rw [div_le_iff₀ hp']
    have : (0 : ℝ) ≤ S := Nat.cast_nonneg _
    nlinarith
  have a2 : (∑ r ∈ range R, (r : ℝ) ^ 2) / p ^ 2 ≤ (R : ℝ) ^ 3 / (3 * p ^ 2) := by
    rw [show (R : ℝ) ^ 3 / (3 * p ^ 2) = (R : ℝ) ^ 3 / 3 / p ^ 2 by ring]
    exact div_le_div_of_nonneg_right (sum_range_sq_le R) (by positivity)
  have a3 : (∑ r ∈ range R, (r : ℝ)) / p ≤ (R : ℝ) ^ 2 / (2 * p) := by
    rw [show (R : ℝ) ^ 2 / (2 * p) = (R : ℝ) ^ 2 / 2 / p by ring]
    exact div_le_div_of_nonneg_right (sum_range_le R) hp'.le
  linarith

end A004432Det.Divisibility

end

/- ELEM/Primes/Numerics.lean -/
section

namespace A004432Det.Primes

open Real

abbrev log_four_eq : log 4 = 2 * log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num

abbrev log_four_lt_three_halves : log 4 < 3 / 2 := by
  rw [log_four_eq]
  linarith [log_two_lt_d9]

abbrev log_three_lt : log 3 < 5 / 3 * log 2 := by
  have h : log ((3 : ℝ) ^ 3) < log ((2 : ℝ) ^ 5) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

abbrev log_five_lt : log 5 < 7 / 3 * log 2 := by
  have h : log ((5 : ℝ) ^ 3) < log ((2 : ℝ) ^ 7) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

abbrev three_halves_lt_log_seven : 3 / 2 < log 7 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h3 : exp 3 < 49 := by
    have he : exp 3 = exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [he]
    have h1 := exp_one_lt_d9
    have h0 := (exp_pos 1).le
    calc exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 := by gcongr
      _ < 49 := by norm_num
  have hsq : exp (3 / 2) ^ 2 = exp 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  nlinarith [exp_pos (3 / 2)]

end A004432Det.Primes

end

/- ELEM/Primes/Theta.lean -/
section

namespace A004432Det.Primes

open Real Finset

abbrev theta_lt_three_halves_mul {x : ℝ} (hx : 0 < x) : Chebyshev.theta x < 3 / 2 * x :=
  (Chebyshev.theta_le_log4_mul_x hx.le).trans_lt
    (mul_lt_mul_of_pos_right log_four_lt_three_halves hx)

abbrev sum_log_le_theta {s : Finset ℕ} {n : ℕ} (hs : s ⊆ Nat.primesLE n) :
    ∑ p ∈ s, log (p : ℝ) ≤ Chebyshev.theta n := by
  rw [Chebyshev.theta_eq_sum_primesLE_log]
  exact sum_le_sum_of_subset_of_nonneg hs fun p _ _ => log_natCast_nonneg p

abbrev sum_log_lt_three_halves_mul {s : Finset ℕ} {n : ℕ} (hs : s ⊆ Nat.primesLE n)
    (hn : 0 < n) : ∑ p ∈ s, log (p : ℝ) < 3 / 2 * n :=
  (sum_log_le_theta hs).trans_lt (theta_lt_three_halves_mul (by exact_mod_cast hn))

end A004432Det.Primes

end

/- ELEM/Primes/SumLogDivSq.lean -/
section

namespace A004432Det.Primes

open Real Finset

noncomputable def sumLogDivSqBound : ℝ :=
  log 2 / 4 + log 3 / 9 + log 5 / 25 + (log 5 + 1) / 10

abbrev sumLogDivSqBound_lt : sumLogDivSqBound < 2 / 3 := by
  unfold sumLogDivSqBound
  linarith [log_three_lt, log_five_lt, log_two_lt_d9]

abbrev two_mul_log_div_sq_le {n : ℝ} (hn : 7 ≤ n) :
    2 * (log n / n ^ 2) ≤ (log (n - 2) + 1) / (n - 2) - (log n + 1) / n := by
  have ha : 0 < n - 2 := by linarith
  have hn0 : 0 < n := by linarith

  have h1 : (n - 2) * log n - 2 ≤ (n - 2) * log (n - 2) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hn0 ha)
    rw [Real.log_div hn0.ne' ha.ne'] at h
    have h' : n / (n - 2) - 1 = 2 / (n - 2) := by field_simp; ring
    rw [h'] at h
    have h'' := mul_le_mul_of_nonneg_left h ha.le
    rw [mul_div_cancel₀ _ ha.ne'] at h''
    nlinarith

  have hl : 3 / 2 ≤ log n :=
    (three_halves_lt_log_seven.trans_le (Real.log_le_log (by norm_num) hn)).le
  have h2 : n ≤ (n - 2) * log n := by nlinarith
  have key : (n - 2) * ((n - 2) * (2 * log n + (log n + 1) * n)) ≤
      (n - 2) * ((log (n - 2) + 1) * n ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg n)]
  have key' : (n - 2) * (2 * log n + (log n + 1) * n) ≤ (log (n - 2) + 1) * n ^ 2 :=
    le_of_mul_le_mul_left key ha
  have hq : (2 * log n + (log n + 1) * n) / n ^ 2 ≤ (log (n - 2) + 1) / (n - 2) := by
    rw [div_le_div_iff₀ (by positivity) ha]
    linarith
  have he : (2 * log n + (log n + 1) * n) / n ^ 2 = 2 * (log n / n ^ 2) + (log n + 1) / n := by
    field_simp
  linarith

abbrev sum_odd_tail_le (K : ℕ) :
    ∑ k ∈ range K, log ((2 * k + 7 : ℕ) : ℝ) / ((2 * k + 7 : ℕ) : ℝ) ^ 2 ≤
      (log 5 + 1) / 10 := by
  set G : ℕ → ℝ := fun k => (log ((2 * k + 5 : ℕ) : ℝ) + 1) / ((2 * k + 5 : ℕ) : ℝ) with hG
  have hstep : ∀ k, 2 * (log ((2 * k + 7 : ℕ) : ℝ) / ((2 * k + 7 : ℕ) : ℝ) ^ 2) ≤
      G k - G (k + 1) := by
    intro k
    have h7 : (7 : ℝ) ≤ ((2 * k + 7 : ℕ) : ℝ) := by push_cast; linarith [k.cast_nonneg (α := ℝ)]
    have h := two_mul_log_div_sq_le h7
    have e1 : ((2 * k + 7 : ℕ) : ℝ) - 2 = ((2 * k + 5 : ℕ) : ℝ) := by push_cast; ring
    have e2 : ((2 * (k + 1) + 5 : ℕ) : ℝ) = ((2 * k + 7 : ℕ) : ℝ) := by push_cast; ring
    rw [e1] at h
    simp only [hG, e2]
    exact h
  have htel := Finset.sum_range_sub' G K
  have hGK : 0 ≤ G K := by
    simp only [hG]
    have : (1 : ℝ) ≤ ((2 * K + 5 : ℕ) : ℝ) := by push_cast; linarith [K.cast_nonneg (α := ℝ)]
    exact div_nonneg (by linarith [Real.log_nonneg this]) (by linarith)
  have hG0 : G 0 = (log 5 + 1) / 5 := by norm_num [hG]
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ range K) => hstep k
  rw [← Finset.mul_sum, htel, hG0] at hsum
  linarith

abbrev sum_log_div_sq_le {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    ∑ p ∈ s, log (p : ℝ) / (p : ℝ) ^ 2 ≤ sumLogDivSqBound := by
  set f : ℕ → ℝ := fun p => log (p : ℝ) / (p : ℝ) ^ 2 with hf
  have hf0 : ∀ p, 0 ≤ f p := fun p => div_nonneg (log_natCast_nonneg p) (sq_nonneg _)
  set K := s.sup id + 1
  set img := (range K).image (fun k => 2 * k + 7)
  have hsub : s ⊆ {2, 3, 5} ∪ img := by
    intro p hp
    have hpp := hs p hp
    have hle : p ≤ s.sup id := Finset.le_sup (f := id) hp
    rcases hpp.eq_two_or_odd' with h2 | hodd
    · simp [h2]
    · by_cases h35 : p = 3 ∨ p = 5
      · rcases h35 with h | h <;> simp [h]
      · have h7 : 7 ≤ p := by
          have h2le := hpp.two_le
          obtain ⟨j, hj⟩ := hodd
          push Not at h35
          have h4 : p ≠ 4 := by omega
          have h6 : p ≠ 6 := by omega
          omega
        apply Finset.mem_union_right
        simp only [img, Finset.mem_image, Finset.mem_range]
        obtain ⟨j, hj⟩ := hodd
        refine ⟨(p - 7) / 2, by omega, by omega⟩
  have hdisj : Disjoint ({2, 3, 5} : Finset ℕ) img := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [img, Finset.mem_image] at hb
    obtain ⟨k, _, rfl⟩ := hb
    simp at ha
  have hinj : Set.InjOn (fun k => 2 * k + 7) (range K : Set ℕ) := by
    intro a _ b _ h
    simp only at h
    omega
  calc ∑ p ∈ s, f p ≤ ∑ p ∈ {2, 3, 5} ∪ img, f p :=
        sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hf0 p
    _ = ∑ p ∈ ({2, 3, 5} : Finset ℕ), f p + ∑ p ∈ img, f p := sum_union hdisj
    _ = (log 2 / 4 + log 3 / 9 + log 5 / 25) +
          ∑ k ∈ range K, log ((2 * k + 7 : ℕ) : ℝ) / ((2 * k + 7 : ℕ) : ℝ) ^ 2 := by
        rw [sum_image hinj]
        simp only [hf]
        norm_num
        ring
    _ ≤ (log 2 / 4 + log 3 / 9 + log 5 / 25) + (log 5 + 1) / 10 := by
        linarith [sum_odd_tail_le K]
    _ = sumLogDivSqBound := by unfold sumLogDivSqBound; ring

abbrev sum_log_div_sq_lt_two_thirds {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    ∑ p ∈ s, log (p : ℝ) / (p : ℝ) ^ 2 < 2 / 3 :=
  (sum_log_div_sq_le hs).trans_lt sumLogDivSqBound_lt

abbrev summable_log_div_sq :
    Summable fun p : Nat.Primes => log ((p : ℕ) : ℝ) / ((p : ℕ) : ℝ) ^ 2 := by
  refine summable_of_sum_le (c := sumLogDivSqBound)
    (fun p => div_nonneg (log_natCast_nonneg _) (sq_nonneg _)) fun u => ?_
  have h := sum_log_div_sq_le (s := u.map (Function.Embedding.subtype _))
    (by intro p hp; obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp; exact q.2)
  exact (Finset.sum_map u (Function.Embedding.subtype _)
    fun p : ℕ => log (p : ℝ) / (p : ℝ) ^ 2).symm.trans_le h

abbrev tsum_log_div_sq_lt_two_thirds :
    ∑' p : Nat.Primes, log ((p : ℕ) : ℝ) / ((p : ℕ) : ℝ) ^ 2 < 2 / 3 := by
  refine lt_of_le_of_lt ?_ sumLogDivSqBound_lt
  refine tsum_le_of_sum_le' ?_ fun u => ?_
  · unfold sumLogDivSqBound
    have h2 := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    have h3 := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)
    have h5 := Real.log_nonneg (show (1 : ℝ) ≤ 5 by norm_num)
    positivity
  · have h := sum_log_div_sq_le (s := u.map (Function.Embedding.subtype _))
      (by intro p hp; obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp; exact q.2)
    exact (Finset.sum_map u (Function.Embedding.subtype _)
    fun p : ℕ => log (p : ℝ) / (p : ℝ) ^ 2).symm.trans_le h

end A004432Det.Primes

end

/- ELEM/Divisibility/Main.lean -/
section

open Finset Real

namespace A004432Det.Divisibility

abbrev norm_pos_of_ne_zero {c : ℕ} (hc : 1 ≤ c) {z : OK c} (hz : z ≠ 0) :
    0 < QuadraticAlgebra.norm z := by
  rw [QuadraticAlgebra.norm_def]
  have hc' : (1 : ℤ) ≤ c := by exact_mod_cast hc
  rcases eq_or_ne z.im 0 with him | him
  · have hre : z.re ≠ 0 := by
      intro hre
      exact hz (QuadraticAlgebra.ext hre him)
    rw [him]
    simp only [mul_zero, sub_zero, add_zero]
    exact mul_self_pos.mpr hre
  · have h1 : 0 < z.im * z.im := mul_self_pos.mpr him
    have hcpos : (0 : ℤ) < c := by omega
    nlinarith only [mul_pos hcpos h1, sq_nonneg z.re]

variable (q R : ℕ)

abbrev divisibility_of_subset (hq : AnalyticSetting q) (hq4 : q ^ 4 < R)
    (f : Row R → Col q R) (hf : minor q R f ≠ 0) (P : Finset ℕ) (hPR : P ⊆ Nat.primesLE R)
    (hPi : ∀ p ∈ P, IsInert (cq q) p) :
    (∑ p ∈ P, Real.log p / p) - (∑ p ∈ P, Real.log p / p) / (2 * Sof R) - 79 / 18 ≤
      Real.log (Delta q R f) / ((R : ℝ) ^ 2 * Sof R) := by
  classical
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primesLE (hPR hp)

  have hR : 144 ≤ R := by
    have h1 : 32768 ≤ q := hq.large
    have : 144 ≤ q ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h1 4)
    omega
  have hS0 : 0 < Sof R := by unfold Sof; omega
  have hS13 : R ≤ 13 * Sof R := by unfold Sof; omega
  set S := Sof R with hSdef
  set H : ℕ → ℕ := fun p => ∑ i : Row R, hgt p (Sof R) i.1 i.2 with hH

  set N := QuadraticAlgebra.norm (minor q R f) with hN
  have hc : 1 ≤ cq q := by unfold cq; have := hq.large; omega
  have hNpos : 0 < N := norm_pos_of_ne_zero hc hf
  have hdvd : ∏ p ∈ P, (p : ℤ) ^ (2 * H p) ∣ N := by
    refine Finset.prod_dvd_of_coprime ?_ fun p hp => pow_two_mul_dvd_norm_minor q R (hPp p hp)
      (hPi p hp) f
    intro p hp p' hp' hne
    exact (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (hPp p hp) (hPp p' hp')).mpr hne)).pow
  have hle : ∏ p ∈ P, (p : ℤ) ^ (2 * H p) ≤ N := Int.le_of_dvd hNpos hdvd
  have hpow : ∀ p ∈ P, (0 : ℝ) < (p : ℝ) ^ (2 * H p) := fun p hp =>
    pow_pos (by exact_mod_cast (hPp p hp).pos) _
  have hlog : ∑ p ∈ P, 2 * (H p : ℝ) * Real.log p ≤ Real.log (Delta q R f) := by
    have e : ∑ p ∈ P, 2 * (H p : ℝ) * Real.log p = Real.log (∏ p ∈ P, (p : ℝ) ^ (2 * H p)) := by
      rw [Real.log_prod (fun p hp => (hpow p hp).ne')]
      refine sum_congr rfl fun p _ => ?_
      rw [Real.log_pow]
      push_cast
      ring
    rw [e, Delta]
    refine Real.log_le_log (prod_pos hpow) ?_
    rw [← hN]
    exact_mod_cast hle

  have hR0 : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS0
  have hterm : ∀ p ∈ P,
      (S : ℝ) * R ^ 2 * (Real.log p / p) - S * R * Real.log p - (R : ℝ) ^ 3 / 3 * (Real.log p / p ^ 2)
        - (R : ℝ) ^ 2 / 2 * (Real.log p / p) ≤ 2 * (H p : ℝ) * Real.log p := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hPp p hp).pos
    have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (hPp p hp).one_lt.le)
    have h13 := two_mul_sum_hgt_ge p R S (hPp p hp).pos
    have hHc : (H p : ℝ) = ∑ i : Fin R × Fin S, (hgt p S i.1 i.2 : ℝ) := by
      rw [hH]
      push_cast
      rfl
    rw [← hHc] at h13
    have e : (S : ℝ) * R ^ 2 * (Real.log p / p) - S * R * Real.log p -
        (R : ℝ) ^ 3 / 3 * (Real.log p / p ^ 2) - (R : ℝ) ^ 2 / 2 * (Real.log p / p) =
        ((S : ℝ) * R * (R - p) / p - (R : ℝ) ^ 3 / (3 * p ^ 2) - (R : ℝ) ^ 2 / (2 * p)) *
          Real.log p := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right h13 hlogp
  have hsum := sum_le_sum hterm
  rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    ← mul_sum] at hsum

  have hθ : ∑ p ∈ P, Real.log p < 3 / 2 * R :=
    A004432Det.Primes.sum_log_lt_three_halves_mul hPR (by omega)
  have hB : ∑ p ∈ P, Real.log p / (p : ℝ) ^ 2 < 2 / 3 :=
    A004432Det.Primes.sum_log_div_sq_lt_two_thirds hPp
  have hI : 0 ≤ ∑ p ∈ P, Real.log p / p := sum_nonneg fun p hp =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast (hPp p hp).one_lt.le)) (Nat.cast_nonneg _)
  set I := ∑ p ∈ P, Real.log p / p
  set θ := ∑ p ∈ P, Real.log p
  set B := ∑ p ∈ P, Real.log p / (p : ℝ) ^ 2
  have t1 : (S : ℝ) * R * θ ≤ S * R * (3 / 2 * R) :=
    mul_le_mul_of_nonneg_left hθ.le (by positivity)
  have t2 : (R : ℝ) ^ 3 / 3 * B ≤ (R : ℝ) ^ 3 / 3 * (2 / 3) :=
    mul_le_mul_of_nonneg_left hB.le (by positivity)
  have t3 : (R : ℝ) ^ 3 ≤ (R : ℝ) ^ 2 * (13 * S) := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hS13) (by positivity)
  rw [le_div_iff₀ (by positivity)]
  have e : (I - I / (2 * S) - 79 / 18) * ((R : ℝ) ^ 2 * S) =
      S * R ^ 2 * I - (R : ℝ) ^ 2 / 2 * I - 79 / 18 * R ^ 2 * S := by
    field_simp
  rw [e]
  nlinarith

end A004432Det.Divisibility

namespace A004432Det

abbrev divisibilityBound : DivisibilityBound := by
  classical
  intro q R hq _ _ hq4 _ f hf
  unfold Iinert
  exact Divisibility.divisibility_of_subset q R hq hq4 f hf _ (filter_subset _ _)
    fun p hp => (mem_filter.mp hp).2

end A004432Det

end

/- ELEM/Primes/Mertens.lean -/
section

namespace A004432Det.Primes

open Nat hiding log
open Real Finset

abbrev log_factorial_eq_sum (m : ℕ) :
    log ((m ! : ℕ) : ℝ) = ∑ p ∈ primesLE m, ((m !).factorization p : ℝ) * log (p : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization]
  refine Finsupp.sum_of_support_subset _ ?_ _ (fun p _ => by simp)
  intro p hp
  rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
  exact mem_primesLE.mpr ⟨(Nat.Prime.dvd_factorial hp.1).mp hp.2.1, hp.1⟩

abbrev factorization_factorial_mul_le {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (p - 1) * (m !).factorization p ≤ m := by
  have := Fact.mk hp
  rw [Nat.factorization_def _ hp, sub_one_mul_padicValNat_factorial]
  exact Nat.sub_le _ _

abbrev div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (m : ℕ) :
    m / p ≤ (m !).factorization p := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hb : Nat.log p m < m + 1 := Nat.lt_succ_of_lt (Nat.log_lt_self p hm.ne')
  rw [Nat.factorization_factorial hp hb]
  have h1 : 1 ∈ Ico 1 (m + 1) := by simp; omega
  have := Finset.single_le_sum (f := fun i => m / p ^ i) (fun _ _ => Nat.zero_le _) h1
  simpa using this

abbrev factorization_factorial_mul_log_le {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ((m !).factorization p : ℝ) * log (p : ℝ) ≤
      m * (log (p : ℝ) / p) + 2 * m * (log (p : ℝ) / (p : ℝ) ^ 2) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hl : 0 ≤ log (p : ℝ) := log_natCast_nonneg p
  have hv : ((p : ℝ) - 1) * ((m !).factorization p : ℝ) ≤ m := by
    have := (Nat.cast_le (α := ℝ)).mpr (factorization_factorial_mul_le hp m)
    rwa [Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one] at this

  have hdiv : ((m !).factorization p : ℝ) ≤ m / ((p : ℝ) - 1) := by
    rw [le_div_iff₀ hp1]; linarith
  have hfrac : (m : ℝ) / ((p : ℝ) - 1) ≤ m / p + 2 * m / (p : ℝ) ^ 2 := by
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    have hp0 : (0 : ℝ) < p := by linarith
    rw [div_add_div _ _ hp0.ne' (by positivity), div_le_div_iff₀ hp1 (by positivity)]
    nlinarith [mul_nonneg hm (sub_nonneg.mpr hp2), mul_nonneg (mul_nonneg hm hp0.le)
      (sub_nonneg.mpr hp2)]
  calc ((m !).factorization p : ℝ) * log (p : ℝ) ≤ (m / p + 2 * m / (p : ℝ) ^ 2) * log p :=
        mul_le_mul_of_nonneg_right (hdiv.trans hfrac) hl
    _ = m * (log (p : ℝ) / p) + 2 * m * (log (p : ℝ) / (p : ℝ) ^ 2) := by ring

abbrev mul_log_div_sub_le {p : ℕ} (hp : p.Prime) (m : ℕ) :
    m * (log (p : ℝ) / p) - log (p : ℝ) ≤ ((m !).factorization p : ℝ) * log (p : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hl : 0 ≤ log (p : ℝ) := log_natCast_nonneg p
  have hfl : (m : ℝ) / p - 1 ≤ ((m / p : ℕ) : ℝ) := by
    rw [← Nat.floor_div_eq_div (K := ℝ)]
    exact (Nat.sub_one_lt_floor _).le
  have hv : (m : ℝ) / p - 1 ≤ ((m !).factorization p : ℝ) :=
    hfl.trans (by exact_mod_cast div_le_factorization_factorial hp m)
  calc m * (log (p : ℝ) / p) - log (p : ℝ) = ((m : ℝ) / p - 1) * log p := by ring
    _ ≤ ((m !).factorization p : ℝ) * log (p : ℝ) := mul_le_mul_of_nonneg_right hv hl

abbrev mul_log_sub_le_log_factorial (m : ℕ) :
    (m : ℝ) * log m - m ≤ log ((m ! : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hf0 : (0 : ℝ) < (m ! : ℕ) := by exact_mod_cast m.factorial_pos
  have h := Real.pow_div_factorial_le_exp (m : ℝ) hm0.le m
  have h' := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div (by positivity) hf0.ne', Real.log_pow] at h'
  linarith

abbrev log_factorial_le_mul_log (m : ℕ) : log ((m ! : ℕ) : ℝ) ≤ m * log m := by
  have hf0 : (0 : ℝ) < (m ! : ℕ) := by exact_mod_cast m.factorial_pos
  have h : ((m ! : ℕ) : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  have := Real.log_le_log hf0 h
  rwa [Real.log_pow] at this

abbrev log_sub_lt_sum_log_div {m : ℕ} (hm : 1 ≤ m) :
    log (m : ℝ) - 7 / 3 < ∑ p ∈ primesLE m, log (p : ℝ) / p := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hB := sum_log_div_sq_lt_two_thirds (s := primesLE m) fun p hp => prime_of_mem_primesLE hp
  have hsum : log ((m ! : ℕ) : ℝ) ≤
      m * ∑ p ∈ primesLE m, log (p : ℝ) / p +
        2 * m * ∑ p ∈ primesLE m, log (p : ℝ) / (p : ℝ) ^ 2 := by
    rw [log_factorial_eq_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun p hp =>
      factorization_factorial_mul_log_le (prime_of_mem_primesLE hp) m
  have hlow := mul_log_sub_le_log_factorial m

  have : (m : ℝ) * (log m - 7 / 3) < m * ∑ p ∈ primesLE m, log (p : ℝ) / p := by
    nlinarith
  exact lt_of_mul_lt_mul_left this hm0.le

abbrev sum_log_div_lt_log_add {m : ℕ} (hm : 1 ≤ m) :
    ∑ p ∈ primesLE m, log (p : ℝ) / p < log (m : ℝ) + 3 / 2 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hθ := sum_log_lt_three_halves_mul (s := primesLE m) (n := m) (subset_refl _) hm
  have hsum : m * ∑ p ∈ primesLE m, log (p : ℝ) / p - ∑ p ∈ primesLE m, log (p : ℝ) ≤
      log ((m ! : ℕ) : ℝ) := by
    rw [log_factorial_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun p hp => mul_log_div_sub_le (prime_of_mem_primesLE hp) m
  have hup := log_factorial_le_mul_log m
  have : (m : ℝ) * ∑ p ∈ primesLE m, log (p : ℝ) / p < m * (log m + 3 / 2) := by
    nlinarith
  exact lt_of_mul_lt_mul_left this hm0.le

abbrev sum_Ioc_eq_sub {m n : ℕ} (hmn : m ≤ n) :
    ∑ p ∈ (Ioc m n).filter Nat.Prime, log (p : ℝ) / p =
      ∑ p ∈ primesLE n, log (p : ℝ) / p - ∑ p ∈ primesLE m, log (p : ℝ) / p := by
  rw [eq_sub_iff_add_eq, ← Finset.sum_filter_add_sum_filter_not (primesLE n) (fun p => m < p)]
  congr 2
  · ext p
    by_cases hp : p.Prime <;> simp only [mem_filter, mem_Ioc, mem_primesLE, hp, and_true,
      and_false, false_and]
    omega
  · ext p
    by_cases hp : p.Prime <;> simp only [mem_filter, mem_primesLE, not_lt, hp, and_true,
      and_false, false_and]
    omega

abbrev log_sub_log_sub_lt_sum_Ioc {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    log (n : ℝ) - log (m : ℝ) - 23 / 6 < ∑ p ∈ (Ioc m n).filter Nat.Prime, log (p : ℝ) / p := by
  rw [sum_Ioc_eq_sub hmn]
  linarith [log_sub_lt_sum_log_div (hm.trans hmn), sum_log_div_lt_log_add hm]

abbrev sum_log_div_lt_log_add_of_subset {s : Finset ℕ} {n : ℕ} (hs : s ⊆ primesLE n)
    (hn : 1 ≤ n) : ∑ p ∈ s, log (p : ℝ) / p < log (n : ℝ) + 3 / 2 :=
  (sum_le_sum_of_subset_of_nonneg hs fun p _ _ =>
    div_nonneg (log_natCast_nonneg p) p.cast_nonneg).trans_lt (sum_log_div_lt_log_add hn)

end A004432Det.Primes

end

/- ELEM/Primes/LemmaTwo.lean -/
section

namespace A004432Det.Primes

abbrev lemmaTwoTheta : A004432Det.LemmaTwoTheta := fun _ hx =>
  theta_lt_three_halves_mul (by linarith)

abbrev lemmaTwoA : A004432Det.LemmaTwoA := fun _ hm =>
  ⟨log_sub_lt_sum_log_div (by omega), sum_log_div_lt_log_add (by omega)⟩

abbrev lemmaTwoB : A004432Det.LemmaTwoB :=
  ⟨summable_log_div_sq, tsum_log_div_sq_lt_two_thirds⟩

end A004432Det.Primes

end

namespace A004432Det

/-- The determinant upper bound on the total inert weight uses only a
large multiple of four and one inert auxiliary prime. -/
abbrev inert_weight_bound {n R : ℕ} (hn : 8192 ≤ n) (hR : R.Prime)
    (hi : IsInert n R) (hlo : (4*n)^4 < R) (hhi : R ≤ (4*n)^5) :
    Iinert (4*n) R-Iinert (4*n) R/(2*(Sof R:ℝ))-79/18 ≤
      9/16*Real.log R+25/96*Real.log (4*n:ℕ)+25/24*Real.log 2+6*Real.log R/R := by
  have hq : AnalyticSetting (4*n) := ⟨by omega, dvd_mul_right _ _⟩
  have he : IsInert (cq (4*n)) R := by simpa [cq] using hi
  obtain ⟨f,hf⟩ := nonvanishing _ _ hq hR he hlo hhi
  exact (divisibilityBound _ _ hq hR he hlo hhi f hf).trans (Size.sizeBound _ _ hq hR he hlo hhi f hf)

end A004432Det

namespace A004432DetComparison

open Real

private abbrev density_mul {m s t : ℝ} (hs : 0 < s)
    (h : 64 * m * t ≤ s) : m / s * t ≤ 1 / 64 := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hs]
  linarith

/-- Split-prime weight between the fourth and fifth powers of the conductor. -/
abbrev split_weight_four_five {m s t a : ℝ} (hm : 0 ≤ m) (hs : 0 < s)
    (ht : 0 ≤ t) (ha : s ≤ a) (h : 64 * m * t ≤ s) :
    2*m*(4*t/a) + (5*m/s)*(4*t + ((5*t)^2 - (4*t)^2)/2) ≤
      1 + 20/64 + (45/128)*t := by
  have ha0 := hs.trans_le ha
  have hfirst : 2*m*(4*t/a) ≤ 1 := by
    rw [show 2*m*(4*t/a) = (8*m*t)/a by ring, div_le_one ha0]
    nlinarith only [h, ha, mul_nonneg hm ht]
  have hK := density_mul hs h
  have hK₂ := mul_le_mul_of_nonneg_right hK ht
  calc
    _ = 2*m*(4*t/a)+(20*(m/s*t)+(45/2)*(m/s*t*t)) := by ring
    _ ≤ 1+(20*(1/64)+(45/2)*((1/64)*t)) := add_le_add hfirst
      (add_le_add (mul_le_mul_of_nonneg_left hK (by norm_num))
        (mul_le_mul_of_nonneg_left hK₂ (by norm_num)))
    _ = _ := by ring

/-- Split-prime weight from half the square root of the radicand up to the
auxiliary prime. Here `l` is the logarithm of the lower endpoint. -/
abbrev split_weight_critical {m s t y l : ℝ} (hm : 0 ≤ m) (hs : 0 < s)
    (hy₀ : 0 ≤ y) (hy : y ≤ 5*t) (hl : l ≤ t/2) (h : 64*m*t ≤ s) :
    2*m*(l/(s/2)) + (5*m/s)*(l + (y^2 - l^2)/2) ≤ (25/128)*y + 9/128 := by
  have hK := density_mul hs h
  have hK₀ := div_nonneg hm hs.le
  have hKl := mul_le_mul_of_nonneg_left hl hK₀
  have hKy := mul_le_mul_of_nonneg_left hy hK₀
  have hKyy := mul_le_mul_of_nonneg_right hKy hy₀
  have hKty := mul_le_mul_of_nonneg_right hK hy₀
  have hKll := mul_nonneg hK₀ (sq_nonneg l)
  have hL : m/s*l ≤ 1/128 := calc
    _ ≤ m/s*(t/2) := hKl
    _ = (m/s*t)/2 := by ring
    _ ≤ (1/64)/2 := div_le_div_of_nonneg_right hK (by norm_num)
    _ = _ := by norm_num
  have hY : m/s*y*y ≤ (5/64)*y := calc
    _ ≤ m/s*(5*t)*y := hKyy
    _ = 5*(m/s*t*y) := by ring
    _ ≤ 5*((1/64)*y) := mul_le_mul_of_nonneg_left hKty (by norm_num)
    _ = _ := by ring
  rw [show 2*m*(l/(s/2)) = 4*(m/s)*l by field_simp [hs.ne'] <;> ring]
  calc
    _ = 9*(m/s*l)+(5/2)*(m/s*y*y)-(5/2)*(m/s*l^2) := by ring
    _ ≤ 9*(m/s*l)+(5/2)*(m/s*y*y) := sub_le_self _ (mul_nonneg (by norm_num) hKll)
    _ ≤ 9*(1/128)+(5/2)*((5/64)*y) :=
      add_le_add (mul_le_mul_of_nonneg_left hL (by norm_num))
        (mul_le_mul_of_nonneg_left hY (by norm_num))
    _ = _ := by ring

/-- The two finite-height error terms in the determinant bound cost at most one. -/
abbrev determinant_errors {R S I : ℝ} (hR : 1024 ≤ R) (hS : R ≤ 16*S)
    (hI : I ≤ Real.log R + 3/2) :
    I/(2*S) + 6*Real.log R/R ≤ 1 := by
  have hR₀ : 0 < R := by linarith
  have hS₀ : 0 < 2*S := by linarith
  have hlog : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have hs₀ := Real.sqrt_pos.mpr hR₀
  have hsq := Real.sq_sqrt hR₀.le
  have hs : 32 ≤ Real.sqrt R := Real.le_sqrt_of_sq_le (by norm_num; exact hR)
  have hy : Real.log R ≤ 2*Real.sqrt R := by
    have hlog' := Real.log_le_sub_one_of_pos hs₀
    rw [Real.log_sqrt hR₀.le] at hlog'
    linarith
  have hfrac : I/(2*S) ≤ (8*(Real.log R + 3/2))/R := by
    rw [div_le_div_iff₀ hS₀ hR₀]
    have hr := mul_le_mul_of_nonneg_right hI hR₀.le
    have hr' := mul_le_mul_of_nonneg_left hS (by linarith : 0 ≤ Real.log R + 3/2)
    nlinarith only [hr, hr']
  calc
    I/(2*S) + 6*Real.log R/R ≤ (8*(Real.log R + 3/2))/R + 6*Real.log R/R :=
      add_le_add_left hfrac _
    _ ≤ 1 := by
      rw [← add_div, div_le_one hR₀]
      have hr := mul_le_mul_of_nonneg_right hs hs₀.le
      nlinarith only [hy, hs, hsq, hr]

/-- At the finite sieve boundary the logarithm of `4n` already exceeds 22. -/
abbrev conductor_log {n : ℕ} (hn : 2^30 ≤ n) : 22 ≤ Real.log (4*(n:ℝ)) := by
  have hq : (2:ℝ)^32 ≤ 4*(n:ℝ) := by exact_mod_cast (show 2^32 ≤ 4*n by omega)
  have h := Real.log_le_log (by positivity) hq
  rw [Real.log_pow] at h
  norm_num at h
  linarith [Real.log_two_gt_d9]

abbrev auxiliary_mass_gap {t S A B : ℝ} (ht : 22 ≤ t) (hA : 5*t-7/3 < A)
    (hB : B < 4*t+3/2) (hS : S ≤ 1+20/64+(45/128)*t) : S < A-B := by
  linarith

end A004432DetComparison

namespace A004432PrimeMass

open Classical Finset Real

def Inert (n p : ℕ) : Prop := ∀ r : ZMod p, r^2 ≠ -(n : ZMod p) + 0*r

def Split (n p : ℕ) : Prop :=
  p.Prime ∧ 2 < p ∧ ∃ r : ZMod p, r ≠ 0 ∧ r^2+(n : ZMod p)=0

noncomputable def weight (p : ℕ) : ℝ := log (p:ℝ)/p

noncomputable def total (R : ℕ) : ℝ := ∑ p ∈ Nat.primesLE R, weight p

open Classical in
noncomputable def inertMass (n R : ℕ) : ℝ :=
  ∑ p ∈ (Nat.primesLE R).filter (Inert n), weight p

open Classical in
noncomputable def splitIndicator (n p : ℕ) : ℝ := if Split n p then 1 else 0

noncomputable def splitInterval (n L R : ℕ) : ℝ :=
  ∑ p ∈ Ioc L R, weight p * splitIndicator n p

private abbrev weight_nonneg (p : ℕ) : 0 ≤ weight p :=
  div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg p)

abbrev split_or_dvd {p n : ℕ} (hp : p.Prime) (hodd : 2 < p) (hi : ¬Inert n p) :
    Split n p ∨ p ∣ n := by
  classical
  unfold Inert at hi
  push Not at hi
  obtain ⟨r,hr⟩ := hi
  have hr' : r^2 = -(n : ZMod p) := by simpa using hr
  by_cases hz : r=0
  · right
    apply (ZMod.natCast_eq_zero_iff n p).mp
    simpa [hz] using hr'.symm
  · exact Or.inl ⟨hp,hodd,r,hz,eq_neg_iff_add_eq_zero.mp hr'⟩

private abbrev factor_log_le {n : ℕ} (hn : 0 < n) :
    (∑ p ∈ n.primeFactors, log (p:ℝ)) ≤ log n := by
  have hpos : 0 < ∏ p ∈ n.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.mem_primeFactors.mp hp).1.pos
  have hle := Nat.le_of_dvd hn n.prod_primeFactors_dvd
  have hlog := Real.log_le_log (show 0 < ((∏ p ∈ n.primeFactors, p : ℕ):ℝ) by
    exact_mod_cast hpos) (show ((∏ p ∈ n.primeFactors, p : ℕ):ℝ) ≤ n by
    exact_mod_cast hle)
  rw [Nat.cast_prod, Real.log_prod] at hlog
  · exact hlog
  · intro p hp
    exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero

open Classical in
private noncomputable def exceptional (n R : ℕ) : Finset ℕ :=
  (Nat.primesLE R).filter fun p => ¬Inert n p ∧ ¬Split n p

/-- The two small primes cost at most one. Every remaining exceptional
prime divides the radicand and its weight is at most one fourth of its logarithm. -/
abbrev exceptional_weight {n : ℕ} (hn : 0 < n) (R : ℕ) :
    (∑ p ∈ exceptional n R, weight p) ≤ log n/4+1 := by
  classical
  let E := exceptional n R
  let H := E.filter (fun p => 3 < p)
  let L := E.filter (fun p => ¬3 < p)
  have hex {p} (hp : p ∈ E) : p ∈ Nat.primesLE R ∧ ¬Inert n p ∧ ¬Split n p :=
    Finset.mem_filter.mp hp
  have hsub : H ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hE,hp3⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpR,hi,hs⟩ := hex hE
    have hprime := Nat.prime_of_mem_primesLE hpR
    exact Nat.mem_primeFactors.mpr
      ⟨hprime,(split_or_dvd hprime (by omega) hi).resolve_left hs,hn.ne'⟩
  have hH : (∑ p ∈ H, weight p) ≤ log n/4 := by
    calc
      _ ≤ ∑ p ∈ H, log (p:ℝ)/4 := by
        apply Finset.sum_le_sum
        intro p hp
        have hp4 : 4 ≤ p := (Finset.mem_filter.mp hp).2
        exact div_le_div_of_nonneg_left (log_natCast_nonneg p) (by norm_num) (by exact_mod_cast hp4)
      _ = (∑ p ∈ H, log (p:ℝ))/4 := (Finset.sum_div _ _ _).symm
      _ ≤ (∑ p ∈ n.primeFactors, log (p:ℝ))/4 := by
        exact div_le_div_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => log_natCast_nonneg p)
          (by norm_num)
      _ ≤ log n/4 := div_le_div_of_nonneg_right (factor_log_le hn) (by norm_num)
  have hlow : L ⊆ ({2,3} : Finset ℕ) := by
    intro p hp
    obtain ⟨hpE,hp3⟩ := Finset.mem_filter.mp hp
    have hp2 := (Nat.prime_of_mem_primesLE (hex hpE).1).two_le
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  have hL := Finset.sum_le_sum_of_subset_of_nonneg hlow fun p _ _ => weight_nonneg p
  have hsmall : (∑ p ∈ ({2,3}:Finset ℕ), weight p) ≤ 1 := by
    norm_num [weight] <;> linarith [Real.log_two_lt_d9,Real.log_three_lt_d9]
  have heq : (∑ p ∈ H, weight p)+(∑ p ∈ L, weight p)=∑ p ∈ E, weight p :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  change (∑ p ∈ E, weight p) ≤ _
  rw [←heq]
  exact add_le_add hH (hL.trans hsmall)

abbrev split_interval_filter (n L R : ℕ) :
    splitInterval n L R = ∑ p ∈ (Ioc L R).filter (Split n), weight p := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases h : Split n p <;> simp [splitIndicator,h]

/-- Once the split primes below the cutoff have been excluded, the
determinant's inert sum and the interval estimate cover every unramified prime. -/

abbrev total_le {n L R : ℕ} (hn : 0 < n) :
    total R ≤ inertMass n R + splitInterval n L R + (log n/4+1) + total L := by
  classical
  let P := Nat.primesLE R
  have hsplit : (∑ p ∈ P.filter (Split n), weight p) ≤ total L + splitInterval n L R := by
    rw [split_interval_filter]
    rw [← sum_filter_add_sum_filter_not (P.filter (Split n)) (fun p => p≤L) weight]
    apply add_le_add
    · apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => weight_nonneg p)
      intro p hp
      obtain ⟨hp,hL⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨hL,(Finset.mem_filter.mp hp).2.1⟩
    · apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => weight_nonneg p)
      intro p hp
      obtain ⟨hp,hL⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp,hs⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,(Nat.mem_primesLE.mp hp).1⟩,hs⟩
  have hcover : (∑ p ∈ P, weight p) ≤ (∑ p ∈ P.filter (Inert n), weight p) +
      (∑ p ∈ P.filter (Split n), weight p) + (∑ p ∈ exceptional n R, weight p) := by
    change _ ≤ _+_+(∑ p ∈ P.filter (fun p => ¬Inert n p ∧ ¬Split n p), weight p)
    simp only [Finset.sum_filter,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    by_cases hi : Inert n p <;> by_cases hs : Split n p <;>
      simp [hi,hs,weight_nonneg]

  have E := exceptional_weight hn R
  change _ ≤ (∑ p ∈ P.filter (Inert n), weight p) + _ + _ + _
  change (∑ p ∈ P, weight p) ≤ _
  linarith only [hcover,hsplit,E]

abbrev inert_le_total (n R : ℕ) : inertMass n R ≤ total R := by
  classical
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun p _ _ => weight_nonneg p

abbrev interval_total_eq {L R : ℕ} (hle : L ≤ R) :
    (∑ p ∈ (Ioc L R).filter Nat.Prime, weight p)=total R-total L := by
  classical
  let P := Nat.primesLE R
  have hhi : P.filter (fun p => L<p)=(Ioc L R).filter Nat.Prime := by
    ext p
    simp only [P,Finset.mem_filter,Nat.mem_primesLE,Finset.mem_Ioc]
    exact ⟨fun h => ⟨⟨h.2,h.1.1⟩,h.1.2⟩,fun h => ⟨⟨h.1.2,h.2⟩,h.1.1⟩⟩
  have hlo : P.filter (fun p => ¬L<p)=Nat.primesLE L := by
    ext p
    simp only [P,Finset.mem_filter,Nat.mem_primesLE,not_lt]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans hle,h.2⟩,h.1⟩⟩
  have he := Finset.sum_filter_add_sum_filter_not P (fun p => L<p) weight
  rw [hhi,hlo] at he
  exact eq_sub_iff_add_eq.mpr he

/-- A prime past the radicand cannot ramify. If this entire interval had
no inert prime, its full prime weight would equal its split weight. -/
abbrev full_interval_of_no_inert {n L R : ℕ} (hn : 0 < n) (hnL : n ≤ L) (hL : 2 ≤ L)
    (h : ¬∃ p, p.Prime ∧ Inert n p ∧ L < p ∧ p ≤ R) :
    (∑ p ∈ (Ioc L R).filter Nat.Prime, weight p)=splitInterval n L R := by
  classical
  rw [split_interval_filter]
  have heq : (Ioc L R).filter Nat.Prime=(Ioc L R).filter (Split n) := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_Ioc]
    constructor
    · rintro ⟨hp,hprime⟩
      have hi : ¬Inert n p := fun he => h ⟨p,hprime,he,hp.1,hp.2⟩
      have hnd : ¬p ∣ n := fun hd => (lt_of_le_of_lt hnL hp.1).not_ge (Nat.le_of_dvd hn hd)
      exact ⟨hp,(split_or_dvd hprime (hL.trans_lt hp.1) hi).resolve_right hnd⟩
    · exact fun hp => ⟨hp.1,hp.2.1⟩
  rw [heq]

end A004432PrimeMass

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a004432.R1.H1.R1.H4.lean (via LTS Wiki)
-- The lift, Abel summation, Frobenius determinant and prime mass estimates
-- come from that file, which incorporates proofs/oeis-a004432.lean.
-- The comparison below is modified to allow every small splitting prime.
namespace A004432PrimeMass

open Finset Real A004432DetComparison

abbrev large_gap {t y S W A I E₁ E₂ : ℝ}
    (ht : 60 ≤ t) (hy : 4*t ≤ y) (hS : S ≤ (25/256)*y+9/256)
    (hW : W ≤ 3*t/4+5/2) (hA : y-7/3 < A) (he : A = I+S+W)
    (hd : I-E₁-79/18 ≤ (9/16)*y+(25/96)*t+(25/24)*Real.log 2+E₂)
    (herr : E₁+E₂ ≤ 1) : False := by
  linarith [Real.log_two_lt_d9]

/-- The counting estimate and the determinant bound exclude a bad radicand
once its root multiplicity satisfies the displayed inequality. -/
abbrev exclude_of_multiplicity {n : ℕ} {m : ℝ} (hn : 2^30 ≤ n) (hfour : ¬4 ∣ n)
    (hm : 0 ≤ m) (hdensity : 128*m*log (4*(n:ℝ)) ≤ Real.sqrt n)
    (hbig : 60 ≤ log (4*(n:ℝ)))
    (hcount : ∀ {a b : ℝ}, exp 1 ≤ a → a ≤ b →
      splitInterval n ⌊a⌋₊ ⌊b⌋₊ ≤ 2*m*(log a/a)+(5*m/Real.sqrt n)*
        (log a+(log b^2-log a^2)/2))
    (hprimes : ∀ k : ℕ, 2 ≤ k → log k-7/3 < total k ∧ total k < log k+3/2)
    (hdet : ∀ R : ℕ, R.Prime → Inert n R → (4*n)^4 < R → R ≤ (4*n)^5 →
      inertMass n R-inertMass n R/(2*((R/12:ℕ):ℝ))-79/18 ≤
        9/16*log R+25/96*log (4*n:ℕ)+25/24*log 2+6*log R/R) : False := by
  let q := 4*n
  let s := Real.sqrt (n:ℝ)
  let t := log (q:ℝ)
  have hn0 : 0 < n := by omega
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn0
  have hs0 : 0 < s := Real.sqrt_pos.mpr hnR
  have hnq : n ≤ q := by dsimp [q]; omega
  have hq4 : q ≤ q^4 := Nat.le_pow (by decide)
  have hq45 : q^4 ≤ q^5 := Nat.pow_le_pow_right (hn0.trans_le hnq) (by decide)
  have hnqR : (n:ℝ) ≤ q := by exact_mod_cast hnq
  have h6 : (6:ℝ) ≤ s := Real.le_sqrt_of_sq_le (by
    exact_mod_cast (show 6^2 ≤ n by omega))
  have hsN : s ≤ n := Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast hn0))
  have hlowR : s ≤ ((q^4:ℕ):ℝ) := hsN.trans (by exact_mod_cast hnq.trans hq4)
  have he : exp 1 ≤ s/2 := by linarith [Real.exp_one_lt_three]
  have he' : exp 1 ≤ ((q^4:ℕ):ℝ) := by linarith
  have ht : 22 ≤ t := by simpa [t,q] using conductor_log hn
  have hd' : 64*(2*m)*t ≤ s := by
    rw [show 64*(2*m)=128*m by ring]
    simpa [t,q,s] using hdensity
  have ht' : 60 ≤ t := by simpa [t,q] using hbig
  have hd : 64*m*t ≤ s := by nlinarith [mul_nonneg hm (show 0≤t by linarith)]
  have hlogpow (j : ℕ) : log ((q^j:ℕ):ℝ)=(j:ℝ)*t := by
    rw [Nat.cast_pow,Real.log_pow]
  have h45R : ((q^4:ℕ):ℝ) ≤ ((q^5:ℕ):ℝ) := by exact_mod_cast hq45
  have hS' := hcount he' h45R
  rw [Nat.floor_natCast,Nat.floor_natCast,hlogpow,hlogpow] at hS'
  norm_num only [Nat.cast_ofNat] at hS'
  have hS := hS'.trans (split_weight_four_five hm hs0 (by linarith : 0 ≤ t) hlowR hd)
  have h2q : 2 ≤ q^4 := by omega
  have hA := (hprimes (q^5) (h2q.trans hq45)).1
  have hB := (hprimes (q^4) h2q).2
  rw [hlogpow] at hA hB
  norm_num only [Nat.cast_ofNat] at hA hB
  have hgap := auxiliary_mass_gap ht hA hB hS
  obtain ⟨R,hRp,hRi,hRlo,hRhi⟩ :
      ∃ R, R.Prime ∧ Inert n R ∧ q^4<R ∧ R≤q^5 := by
    by_contra h
    have hfull := full_interval_of_no_inert hn0 (hnq.trans hq4) h2q h
    exact (ne_of_lt hgap) (hfull.symm.trans (interval_total_eq hq45))
  let y := log (R:ℝ)
  let I := inertMass n R
  let L := ⌊s/2⌋₊
  let S := splitInterval n L R
  have hRlow : 1024 ≤ R := by omega
  have hR0 : 0 < (R:ℝ) := by exact_mod_cast hRp.pos
  have hlow' : ((q^4:ℕ):ℝ) ≤ R := by exact_mod_cast hRlo.le
  have hRloglo := Real.log_le_log (show 0<((q^4:ℕ):ℝ) by
    exact_mod_cast hn0.trans_le (hnq.trans hq4)) hlow'
  have hRloghi := Real.log_le_log hR0 (show (R:ℝ) ≤ ((q^5:ℕ):ℝ) by
    exact_mod_cast hRhi)
  rw [hlogpow] at hRloglo hRloghi
  have hylo : 4*t ≤ y := by simpa only [Nat.cast_ofNat] using hRloglo
  have hyhi : y ≤ 5*t := by simpa only [Nat.cast_ofNat] using hRloghi
  have hhalf : log (s/2) ≤ t/2 := by
    calc
      _ ≤ log s := Real.log_le_log (by positivity) (by linarith)
      _ = log (n:ℝ)/2 := Real.log_sqrt hnR.le
      _ ≤ t/2 := div_le_div_of_nonneg_right (Real.log_le_log hnR hnqR) (by norm_num)
  have hScrit := hcount he (show s/2 ≤ (R:ℝ) by linarith)
  rw [Nat.floor_natCast] at hScrit
  have htwice := split_weight_critical (show 0≤2*m by positivity) hs0 (by linarith : 0 ≤ y) hyhi hhalf hd'
  have hScrit' : S ≤ 25/256*y+9/256 := by
    change splitInterval n ⌊s/2⌋₊ R ≤ _
    unfold y
    unfold y at htwice
    refine hScrit.trans ?_
    have e : 2*(2*m*(log (s/2)/(s/2)) + (5*m/s)*(log (s/2)+
        ((log (R:ℝ))^2-(log (s/2))^2)/2)) ≤ 25/128*log (R:ℝ)+9/128 := by
      convert htwice using 1
      ring
    change 2*m*(log (s/2)/(s/2))+(5*m/s)*(log (s/2)+((log (R:ℝ))^2-(log (s/2))^2)/2) ≤ _
    linarith only [e]
  have hpR := hprimes R (by omega)
  have htotal : total R ≤ I+S+(log n/4+1)+total L := total_le hn0
  have hlogn : log (n:ℝ) ≤ t := Real.log_le_log hnR hnqR
  have hL : 2 ≤ L := Nat.le_floor (by norm_num;linarith)
  have hsmall : total L ≤ t/2+3/2 := by
    have hN : (0:ℝ)<L := by exact_mod_cast (by omega : 0<L)
    exact (hprimes L hL).2.le.trans (add_le_add_left
      ((Real.log_le_log hN (Nat.floor_le (by positivity : 0 ≤ s/2))).trans hhalf) _)
  have hW : total R-(I+S) ≤ 3*t/4+5/2 := by linarith
  have hwidth : (R:ℝ) ≤ 16*((R/12:ℕ):ℝ) := by
    exact_mod_cast (show R ≤ 16*(R/12) by omega)
  have herr := determinant_errors (show (1024:ℝ) ≤ R by exact_mod_cast hRlow)
    hwidth ((inert_le_total n R).trans hpR.2.le)
  exact large_gap (t:=t) (y:=y) (I:=I) (S:=S) (A:=total R)
    (W:=total R-(I+S)) (E₁:=I/(2*((R/12:ℕ):ℝ))) (E₂:=6*y/R)
    ht' hylo hScrit' hW hpR.1 (by ring) (hdet R hRp hRi hRlo hRhi) herr

end A004432PrimeMass

namespace A004432PrimeMass
open Real

theorem substantial {n : ℕ} {m : ℝ} (hn : 2^30 ≤ n) (hfour : ¬4 ∣ n)
    (hm : 0 ≤ m) (hbig : 60 ≤ log (4*(n:ℝ)))
    (hcount : ∀ {a b : ℝ}, exp 1 ≤ a → a ≤ b →
      splitInterval n ⌊a⌋₊ ⌊b⌋₊ ≤ 2*m*(log a/a)+(5*m/Real.sqrt n)*
        (log a+(log b^2-log a^2)/2)) : Real.sqrt n < 128*m*log (4*(n:ℝ)) := by
  by_contra! hd
  refine exclude_of_multiplicity hn hfour hm hd hbig hcount A004432Det.Primes.lemmaTwoA ?_
  intro R hp hi hlow hhigh
  have hmass : A004432Det.Iinert (4*n) R = inertMass n R := by
    change inertMass ((4*n)/4) R = inertMass n R
    rw [show (4*n)/4=n by omega]
  have bound := A004432Det.inert_weight_bound (by omega : 8192 ≤ n) hp hi hlow hhigh
  rwa [hmass] at bound

end A004432PrimeMass

end

section
namespace PowerEight

namespace Fan.Bound

def closeTest (a b e h : ℤ) : Bool :=
  decide (a+e ≤ 2*h) ||
  (decide (a-2*b ≤ 3*h) && (decide (2*e-b ≤ 3*h) ||
      (decide (a-e ≤ 2*h) && decide (-h ≤ b)))) ||
  (decide (-2*h ≤ a+e) && decide (2*a+e ≤ 3*h) && decide (-3*h ≤ 2*a-b) &&
      decide (-3*h ≤ b+2*e) && decide (a ≤ h))

def loose (v : Vec) (h : ℤ) :=
  if v.x < v.y then closeTest v.y v.x |v.z| h else closeTest v.x v.y |v.z| h

def pulse (v : Vec) (i : ℕ) :=
  let a := v.x*3
  let b := v.y*3
  let c := v.z*3
  let t := 2*(v.x-v.y+v.z)
  if i=0 then Vec.mk (a-t) (b+t) (t-c) else
  if i=1 then Vec.mk (c-t) (t-a) (b+t) else
  Vec.mk (-(b+t)) (t-c) (t-a)

def pathsAt : ℕ → Vec → ℤ → ℕ
 | 0, v, h => if loose v h then 1 else 0
 | k+1, v, h =>
     if loose v h then pathsAt k (pulse v 0) (3*h) + pathsAt k (pulse v 1) (3*h)
       + pathsAt k (pulse v 2) (3*h) else 0

def face (i : ℕ) (a b : ℤ) :=
  let c : ℤ := if i%2=0 then 256 else -256
  if i<2 then Vec.mk c a b else if i<4 then Vec.mk a c b else Vec.mk a b c

def quad (i : ℕ) (a b : ℤ) (r : ℤ) :=
  decide (pathsAt 6 (face i a b) (2*r+2) ≤ 21)

def survey (i : ℕ) : ℕ → ℤ → ℤ → Bool
 | 0,a,b => quad i a b 2
 | n+1,a,b =>
    let r : ℤ := 2^(n+1)
    quad i a b (r+r) ||
      (survey i n (a-r) (b-r) && survey i n (a-r) (b+r) &&
       survey i n (a+r) (b-r) && survey i n (a+r) (b+r))

end Fan.Bound

namespace Fan.Bound

def forward (i : Fin 3) (v w : Vec) := act (tr3 i.val) v=sm 3 w

lemma three_cancel {u v : Vec} (h : sm 3 u=sm 3 v) : u=v := by
  cases u;cases v;simp only [sm,Vec.mk.injEq] at *;omega

lemma forward.back {i : Fin 3} {v w : Vec} (h : forward i v w) :
    act (transpose (tr3 i.val)) w=sm 3 v := by
  apply three_cancel
  unfold forward at h
  rw [← act_sm,← h,← act_comp]
  have q : comp (transpose (tr3 i.val)) (tr3 i.val)=diag 9 := by fin_cases i <;> decide
  rw [q]
  simp only [act,diag,dot,sm];congr 1 <;> ring

lemma isometry {i : Fin 3} {v w : Vec} (h : forward i v w) : N w=N v := by
  have q : N (act (tr3 i.val) v)=9*N v := by
    fin_cases i <;> norm_num [N,dot,act,tr3] <;> ring
  unfold forward at h
  rw [h] at q
  simp only [N,sm,dot] at *
  linarith only [q]

lemma forward.sub {i : Fin 3} {u v w z : Vec}
    (h : forward i u v) (g : forward i w z) : forward i (sub u w) (sub v z) := by
  unfold forward at *
  rw [act_sub,h,g]
  simp only [Fan.sub,sm,mul_sub]

lemma left_kernel (i : Fin 3) {v : Vec} (h : Dvd 3 (act (transpose (tr3 i.val)) v)) :
    (v.x-v.y-v.z)%3=0 := by
  have h1 := h.1
  fin_cases i <;> norm_num [transpose,tr3,act,dot] at h1 <;> omega

lemma right_kernel (i : Fin 3) {v : Vec} (h : Dvd 3 (act (tr3 i.val) v)) :
    (v.x-v.y+v.z)%3=0 := by
  have h1 := h.1
  fin_cases i <;> norm_num [tr3,act,dot] at h1 <;> omega

lemma mul_witness {p : ℤ} {v : Vec} (h : Dvd p v) : ∃ w, v=sm p w := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩ := h
  exact ⟨⟨x,y,z⟩,by cases v;simp only [sm,Vec.mk.injEq];exact ⟨hx,hy,hz⟩⟩

lemma lift_three {p : ℤ} (hp : p≠0) (R : Mat) {v w : Vec} (h : Dvd p w)
    (e : act R (sm p v)=sm 3 w) : Dvd 3 (act R v) := by
  obtain ⟨z,rfl⟩ := mul_witness h
  rw [act_sm,show sm 3 (sm p z)=sm p (sm 3 z) by simp only [sm];congr 1 <;> ring] at e
  simp only [sm,Vec.mk.injEq,mul_right_inj' hp] at e
  exact ⟨⟨z.x,e.1⟩,⟨z.y,e.2.1⟩,⟨z.z,e.2.2⟩⟩

lemma same_lift {v u x y : Vec} {m t p : ℤ} (ht : t%3≠0)
    (f : Fr m t v) (g : Fr m t u) (hp : p≠0)
    (hu : Dvd p (sub v u)) (hx : Dvd p x) (hy : Dvd p y)
    {i j : Fin 3} (a : forward i x (sub v u)) (b : forward j (sub v u) y) :
    Dvd (3*p) (sub v u) := by
  obtain ⟨z,hz⟩ := mul_witness hu
  have h := a.back
  unfold forward at b
  rw [hz] at h b
  have r := left_kernel i (lift_three hp _ hx h)
  have s := right_kernel j (lift_three hp _ hy b)
  have he : dot (add v u) z=0 := by
    apply mul_left_cancel₀ hp
    rw [mul_zero,← dot_right,← hz]
    simp only [add,sub,dot]
    linear_combination f.norm - g.norm
  have hx : ((v.x+u.x)*z.x)%3=(t%3+t%3)*z.x%3 := by
    rw [Int.mul_emod,Int.add_emod,f.a3,g.a3,← Int.mul_emod]
  have hy : ((v.y+u.y)*z.y)%3=(t%3+t%3)*z.y%3 := by
    rw [Int.mul_emod,Int.add_emod,f.b3,g.b3,← Int.mul_emod]
  have hez : ((v.z+u.z)*z.z)%3=0 := by
    rw [Int.mul_emod,Int.add_emod,f.e3,g.e3];simp
  simp only [dot,add] at he
  have d : 3∣z.x ∧ 3∣z.y ∧ 3∣z.z := by
    rcases (show t%3=1 ∨ t%3=2 by omega) with q|q <;> rw [q] at hx hy <;> omega
  rw [hz,mul_comm]
  exact ⟨mul_dvd_mul (dvd_refl _) d.1,mul_dvd_mul (dvd_refl _) d.2.1,
    mul_dvd_mul (dvd_refl _) d.2.2⟩

end Fan.Bound

namespace Fan.Bound

def weak (a b e : ℤ) :=
  a+e≤0 ∨
  (a-2*b≤0 ∧ (2*e-b≤0 ∨ (a-e≤0 ∧ 0≤b))) ∨
  (0≤a+e ∧ 2*a+e≤0 ∧ 0≤2*a-b ∧ 0≤b+2*e ∧ a≤0)

lemma weak_bad {v : Vec} (h : Bad v) :
    weak (max v.x v.y) (min v.x v.y) |v.z| := by
  obtain ⟨i,g⟩ := region_bad h
  have a := abs_choice v.z
  fin_cases i <;> norm_num [regions,cons_iff,in_nil,dot] at g <;> unfold weak <;> omega

lemma weak_close {a b e x y z h : ℤ} (g : weak a b e)
    (ax : -h ≤ a-x ∧ a-x ≤ h) (by' : -h ≤ b-y ∧ b-y ≤ h)
    (ez : -h ≤ e-z ∧ e-z ≤ h) : closeTest x y z h = true := by
  simp only [closeTest,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  unfold weak at g
  omega

lemma loose_close {v w : Vec} {h : ℤ} (hw : Bad w)
    (x : -h ≤ w.x-v.x ∧ w.x-v.x ≤ h) (y : -h ≤ w.y-v.y ∧ w.y-v.y ≤ h)
    (z : -h ≤ w.z-v.z ∧ w.z-v.z ≤ h) : loose v h = true := by
  have a := abs_choice v.z
  have b := abs_choice w.z
  have c := abs_nonneg v.z
  have d := abs_nonneg w.z
  unfold loose
  split <;> apply weak_close (weak_bad hw) <;> omega

lemma testScale {k : ℤ} (hk : 0 < k) (a b e h : ℤ) :
    closeTest (k*a) (k*b) (k*e) (k*h)=true ↔ closeTest a b e h=true := by
  simp only [closeTest,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  simp only [mul_left_comm (2:ℤ) k,mul_left_comm (3:ℤ) k,← mul_add,← mul_sub,
    ← mul_neg,neg_mul, mul_le_mul_iff_right₀ hk]

lemma loose_scale {k : ℤ} (hk : 0 < k) (v : Vec) (h : ℤ) :
    loose (sm k v) (k*h)=true ↔ loose v h=true := by
  simp only [loose,sm,abs_mul,abs_of_pos hk,mul_lt_mul_iff_right₀ hk]
  split <;> exact testScale hk _ _ _ _

lemma coord {x y z l : ℤ} (hl : 0≤l) (h : x*x+y*y+z*z≤l^2) :
    -l≤x ∧ x≤l := by
  constructor <;> nlinarith [sq_nonneg y,sq_nonneg z]

lemma loose_of_near {v w : Vec} {h p A : ℤ} (hp : 0<p) (ha : 0<A) (hh : 0≤h)
    (hw : Bad w) (hc : N (sub (sm p w) (sm A v))≤(A*h)^2) : loose v h = true := by
  let u := sub (sm p w) (sm A v)
  have he : u.x*u.x+u.y*u.y+u.z*u.z ≤ (A*h)^2 := hc
  have L := mul_nonneg ha.le hh
  apply (loose_scale ha v h).mp
  apply loose_close (hw.scale hp)
  · exact coord L he
  · exact coord L (show u.y*u.y+u.x*u.x+u.z*u.z≤(A*h)^2 by linarith only [he])
  · exact coord L (show u.z*u.z+u.x*u.x+u.y*u.y≤(A*h)^2 by linarith only [he])

end Fan.Bound

namespace Fan.Bound

structure Flow (m t : ℤ) where
  f : Vec → Vec
  d : Vec → Fin 3
  full : ∀ v, Fr m t v → Fr m t (f v) ∧ forward (d v) v (f v)

variable {m t : ℤ}

noncomputable def generate (m t : ℤ) (ht : t%3≠0) : Flow m t := by
  classical
  have all (v : Vec) : ∃ (i : Fin 3) (w : Vec), Fr m t v → Fr m t w ∧ forward i v w := by
    by_cases h : Fr m t v
    · obtain ⟨i,w,g⟩ := step ht h
      exact ⟨i,w,fun _ => g⟩
    · exact ⟨0,v,fun p => (h p).elim⟩
  choose d f g using all
  exact ⟨f,d,g⟩

namespace Flow

variable (F : Flow m t)

def Agree : ℕ → Vec → Vec → Prop
| 0,_,_ => True
| n+1,v,w => F.d v=F.d w ∧ Agree n (F.f v) (F.f w)

lemma cut {k : ℕ} {v w : Vec} (h : F.Agree (k+1) v w) : F.Agree k v w := by
  induction k generalizing v w with
  | zero => trivial
  | succ k ih => exact ⟨h.1,ih h.2⟩

lemma take {k j : ℕ} {v w : Vec} (h : F.Agree j v w) (e : k≤j) : F.Agree k v w := by
  induction e with
  | refl => exact h
  | step _ ih => exact ih (F.cut h)

lemma iter_ok (k : ℕ) {v : Vec} (h : Fr m t v) : Fr m t ((F.f^[k]) v) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply'];exact (F.full _ ih).1

lemma diff {v w : Vec} (fv : Fr m t v) (fw : Fr m t w) (d : F.d v=F.d w) :
    forward (F.d v) (sub v w) (sub (F.f v) (F.f w)) := by
  have h := (F.full _ fw).2
  rw [← d] at h
  exact (F.full _ fv).2.sub h

lemma iter_head {v w : Vec} (k : ℕ) (h : F.Agree (k+1) v w) :
    F.d ((F.f^[k]) v)=F.d ((F.f^[k]) w) := by
  induction k generalizing v w with
  | zero => exact h.1
  | succ k ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
    exact ih h.2

lemma centre (ht : t%3≠0) (r : ℕ) {v w : Vec} (fv : Fr m t v) (fw : Fr m t w)
    (h : F.Agree (2*r) v w) :
    Dvd (3^(r+1)) (sub ((F.f^[r]) v) ((F.f^[r]) w)) := by
  induction r generalizing v w with
  | zero =>
    obtain ⟨_,ha,hb,hc⟩ := fv
    obtain ⟨_,hd,he,hf⟩ := fw
    simp only [Dvd,sub,Function.iterate_zero_apply];omega
  | succ r ih =>
    rw [show 2*(r+1)=2*r+1+1 by omega] at h
    have hi := (F.full _ fv).1
    have hj := (F.full _ fw).1
    have X := ih fv fw (F.cut (F.cut h))
    have Y := ih hi hj (F.cut h.2)
    have Z := ih (F.full _ hi).1 (F.full _ hj).1 h.2.2
    have dx := F.iter_head r (F.take h (by omega))
    have dy := F.iter_head (r+1) (F.take h (by omega))
    rw [← Function.iterate_succ_apply,← Function.iterate_succ_apply] at Y
    rw [← Function.iterate_succ_apply,← Function.iterate_succ_apply,
      ← Function.iterate_succ_apply,← Function.iterate_succ_apply] at Z
    rw [pow_succ']
    apply same_lift ht (F.iter_ok _ fv) (F.iter_ok _ fw)
      (pow_ne_zero _ (by decide)) Y X Z
    · rw [Function.iterate_succ_apply' _ r v,Function.iterate_succ_apply' _ r w]
      exact F.diff (F.iter_ok r fv) (F.iter_ok r fw) dx
    · rw [Function.iterate_succ_apply' _ (r+1) v,Function.iterate_succ_apply' _ (r+1) w]
      exact F.diff (F.iter_ok (r+1) fv) (F.iter_ok (r+1) fw) dy

end Flow
end Fan.Bound

namespace Fan.Bound

variable {m t : ℤ}

lemma tiny_diff {p a b : ℤ} (ha : a^2≤ m) (hb : b^2≤ m) (hd : p∣a-b)
    (h : 4*m<p^2) : a=b := by
  by_contra bad
  obtain ⟨x,hx⟩ := hd
  have x0 : x≠0 := by intro g;rw [g,mul_zero] at hx;omega
  have hu : 1≤x^2 := by have := sq_pos_of_ne_zero x0;omega
  have hh : (a-b)^2<p^2 := by nlinarith [sq_nonneg (a+b)]
  rw [hx,mul_pow] at hh
  nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg p)]

lemma Fr.get_bounds {v : Vec} (h : Fan.Fr m t v) :
    v.x^2≤ m ∧ v.y^2≤ m ∧ v.z^2≤ m := by
  have e := h.norm
  refine ⟨?_,?_,?_⟩ <;> nlinarith [sq_nonneg v.x,sq_nonneg v.y,sq_nonneg v.z]

namespace Flow

variable (F : Flow m t)

lemma recover (r : ℕ) {v w : Vec} (fv : Fr m t v) (fw : Fr m t w)
    (h : F.Agree r v w) (e : (F.f^[r]) v=(F.f^[r]) w) : v=w := by
  induction r generalizing v w with
  | zero => exact e
  | succ r ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply] at e
    have hv := F.full _ fv
    have hw := F.full _ fw
    have g := ih hv.1 hw.1 h.2 e
    apply three_cancel
    rw [← hv.2.back,← hw.2.back,g,h.1]

theorem distinguish (ht : t%3≠0) (r : ℕ) {v w : Vec} (fv : Fr m t v) (fw : Fr m t w)
    (h : F.Agree (2*r) v w) (big : 4*m<((3:ℤ)^(r+1))^2) : v=w := by
  obtain ⟨a,b,c⟩ := F.centre ht r fv fw h
  obtain ⟨x,y,z⟩ := Fr.get_bounds (F.iter_ok r fv)
  obtain ⟨i,j,k⟩ := Fr.get_bounds (F.iter_ok r fw)
  apply F.recover r fv fw (F.take h (by omega))
  have e := tiny_diff x i a big
  have f := tiny_diff y j b big
  have g := tiny_diff z k c big
  have ext (u v : Vec) (hx : u.x=v.x) (hy : u.y=v.y) (hz : u.z=v.z) : u=v := by
    cases u;cases v;rw [Vec.mk.injEq];exact ⟨hx,hy,hz⟩
  exact ext _ _ e f g

end Flow
end Fan.Bound

namespace Fan.Bound

def guardN (x y e h c : ℕ) :=
  Nat.ble (x+e) (c+2*h) ||
    (Nat.ble (x+c) (2*y+3*h) &&
      (Nat.ble (2*e+c) (y+3*h) || (Nat.ble x (e+c+2*h) && Nat.ble c (y+h)))) ||
    (Nat.ble c (x+e+2*h) && Nat.ble (2*x+e) (2*c+3*h) &&
      Nat.ble (c+y) (2*x+3*h) && Nat.ble c (y+2*e+3*h) && Nat.ble x (c+h))

def gateN (x y z h c : ℕ) :=
  let e := (z-c)+(c-z)
  if Nat.ble y x then guardN x y e h c else guardN y x e h c

def fast : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,x,y,z,h,c => if gateN x y z h c then 1 else 0
  | k+1,x,y,z,h,c =>
    if gateN x y z h c then
      let a := x+2*y+4*c-2*z
      let b := 2*x+y+2*z
      let d := 2*x+6*c-2*y-z
      fast k a b d (3*h) (5*c) + fast k (10*c-d) (10*c-a) b (3*h) (5*c) +
        fast k (10*c-b) d (10*c-a) (3*h) (5*c)
    else 0

def testN (i a b r : ℕ) :=
  let c := if i%2=0 then 512 else 0
  let h := 2*r+2
  let l := if i<2 then fast 6 c a b h 256 else
           if i<4 then fast 6 a c b h 256 else fast 6 a b c h 256
  Nat.ble l 21

def walkN (i mark : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,a,b,r => testN i a b r
  | n+1,j,a,b,r =>
    if mark.testBit j then
      let e := r/2
      walkN i mark n (4*j+1) (a-e) (b-e) e && walkN i mark n (4*j+2) (a-e) (b+e) e &&
      walkN i mark n (4*j+3) (a+e) (b-e) e && walkN i mark n (4*j+4) (a+e) (b+e) e
    else testN i a b r

end Fan.Bound

namespace Fan.Bound

lemma guardN_ok {x y e h c : ℕ} {a b z : ℤ} (ax : a=x-(c:ℤ)) (by' : b=y-(c:ℤ))
    (ze : z=e) : guardN x y e h c=closeTest a b z h := by
  apply Bool.eq_iff_iff.mpr
  simp only [guardN,closeTest,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Nat.ble_eq]
  omega

lemma gateN_ok {v : Vec} {x y z h c : ℕ} (hx : v.x=x-(c:ℤ)) (hy : v.y=y-(c:ℤ))
    (hz : v.z=z-(c:ℤ)) : gateN x y z h c=loose v h := by
  have e := abs_choice v.z
  have f := abs_nonneg v.z
  simp only [gateN,loose,Nat.ble_eq]
  split_ifs <;> first | omega | apply guardN_ok <;> omega

lemma fast_ok (k : ℕ) {v : Vec} {x y z h c : ℕ}
    (hx : v.x=x-(c:ℤ)) (hy : v.y=y-(c:ℤ)) (hz : v.z=z-(c:ℤ))
    (ax : x≤2*c) (ay : y≤2*c) (az : z≤2*c) :
    fast k x y z h c=pathsAt k v h := by
  induction k generalizing v x y z h c with
  | zero => rw [fast,pathsAt,gateN_ok hx hy hz]
  | succ k ih =>
    rw [fast,pathsAt,gateN_ok hx hy hz]
    rw [show 3*(h:ℤ)=((3*h:ℕ):ℤ) by omega]
    split
    · dsimp only
      congr 1
      · congr 1 <;> apply ih <;> norm_num [pulse] <;> omega
      · apply ih <;> norm_num [pulse] <;> omega
    · rfl

lemma testN_ok (i a b r : ℕ) (ha : a≤512) (hb : b≤512) :
    testN i a b r=true ↔ pathsAt 6 (face i (a-256) (b-256)) (2*r+2)≤21 := by
  have he : (2*(r:ℤ)+2)=↑(2*r+2:ℕ) := by omega
  simp only [testN,face,Nat.ble_eq,he]
  split_ifs <;> first | omega | (apply iff_of_eq; congr 1; apply fast_ok <;> dsimp <;> omega)

end Fan.Bound

namespace Fan.Bound

def Cluster (m t : ℤ) (S : Finset Vec) :=
  (∀ v ∈ S, Fr m t v) ∧ ∀ v ∈ S, ∀ w ∈ S, 3*256^2*N (sub v w) ≤ m

def Near (S : Finset Vec) (p A : ℤ) (v : Vec) (h : ℤ) :=
  ∀ w ∈ S, N (sub (sm p w) (sm A v)) ≤ (A*h)^2

variable {m t : ℤ} {S : Finset Vec}

lemma pulse_act (v : Vec) (i : Fin 3) : pulse v i.val=act (tr3 i.val) v := by
  fin_cases i <;> norm_num [pulse,act,tr3,dot,Vec.mk.injEq] <;> omega

lemma next_near {v w u : Vec} {p A h : ℤ} {i : Fin 3}
    (f : forward i w u) (g : N (sub (sm p w) (sm A v))≤(A*h)^2) :
    N (sub (sm (3*p) u) (sm A (pulse v i.val))) ≤ (A*(3*h))^2 := by
  let z := sub (sm p w) (sm A v)
  have nz : N (act (tr3 i.val) z)=9*N z := by
    fin_cases i <;> norm_num [tr3,N,act,dot] <;> ring
  refine le_of_eq_of_le ?_ (show 9*N z≤(A*(3*h))^2 by unfold z;linarith only [g])
  rw [← nz,pulse_act]
  unfold z
  unfold forward at f
  rw [act_sub,act_sm,act_sm,f]
  simp only [sm,mul_comm (3:ℤ) p,mul_assoc]

namespace Flow

variable (F : Flow m t)

def Sep (k : ℕ) (S : Finset Vec) :=
  ∀ v ∈ S, ∀ w ∈ S, F.Agree k v w → v=w

def part (i : Fin 3) (S : Finset Vec) := (S.filter (fun v => F.d v = i)).image F.f

lemma member (i : Fin 3) {u : Vec} (h : u ∈ F.part i S) :
    ∃ w ∈ S, F.d w=i ∧ F.f w=u := by
  obtain ⟨w,hw,e⟩ := Finset.mem_image.mp h
  exact ⟨w,(Finset.mem_filter.mp hw).1,(Finset.mem_filter.mp hw).2,e⟩

lemma card_part (c : Cluster m t S) (i : Fin 3) :
    (F.part i S).card=(S.filter (fun v => F.d v=i)).card := by
  apply Finset.card_image_of_injOn
  intro v hv w hw h
  obtain ⟨hv,dv⟩ := Finset.mem_filter.mp hv
  obtain ⟨hw,dw⟩ := Finset.mem_filter.mp hw
  apply three_cancel
  rw [← (F.full _ (c.1 _ hv)).2.back,← (F.full _ (c.1 _ hw)).2.back,dv,dw,h]

lemma split_card (c : Cluster m t S) :
    S.card ≤ (F.part 0 S).card+(F.part 1 S).card+(F.part 2 S).card := by
  let J := fun i => S.filter (fun v => F.d v=i)
  have he : S ⊆ (J 0 ∪ J 1) ∪ J 2 := by
    intro x hx
    simp only [J,Finset.mem_union,Finset.mem_filter,hx,true_and]
    generalize F.d x=d
    fin_cases d <;> decide
  rw [F.card_part c,F.card_part c,F.card_part c]
  exact (Finset.card_le_card he).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))

lemma subcluster (i : Fin 3) (c : Cluster m t S) : Cluster m t (F.part i S) := by
  constructor
  · intro u hu
    obtain ⟨v,hv,_,rfl⟩ := F.member i hu
    exact (F.full _ (c.1 _ hv)).1
  intro u hu z hz
  obtain ⟨v,hv,dv,rfl⟩ := F.member i hu
  obtain ⟨w,hw,dw,rfl⟩ := F.member i hz
  rw [isometry (F.diff (c.1 _ hv) (c.1 _ hw) (dv.trans dw.symm))]
  exact c.2 _ hv _ hw

lemma subnear (i : Fin 3) (c : Cluster m t S) {p A h : ℤ} {v : Vec} (g : Near S p A v h) :
    Near (F.part i S) (3*p) A (pulse v i.val) (3*h) := by
  intro u hu
  obtain ⟨w,hw,rfl,rfl⟩ := F.member i hu
  exact next_near (F.full _ (c.1 _ hw)).2 (g _ hw)

lemma subsep (i : Fin 3) {k : ℕ} (g : F.Sep (k+1) S) : F.Sep k (F.part i S) := by
  intro u hu z hz h
  obtain ⟨v,hv,dv,rfl⟩ := F.member i hu
  obtain ⟨w,hw,dw,rfl⟩ := F.member i hz
  exact congrArg F.f (g _ hv _ hw ⟨dv.trans dw.symm,h⟩)

end Flow
end Fan.Bound

namespace Fan.Bound.Flow
variable {m t : ℤ} (F : Flow m t)

def Caps (j B : ℕ) := ∀ S : Finset Vec, Cluster m t S → F.Sep j S → S.card ≤ B

theorem in_ball (no : AllBad m t) {j B : ℕ} (base : F.Caps j B)
    (k : ℕ) {S : Finset Vec} {p A h : ℤ} {v : Vec}
    (c : Cluster m t S) (s : F.Sep (k+j) S) (hp : 0<p) (ha : 0<A) (hh : 0≤h)
    (g : Near S p A v h) : S.card ≤ pathsAt k v h * B := by
  induction k generalizing S p h v with
  | zero =>
    rcases S.eq_empty_or_nonempty with e|⟨u,hu⟩
    · simp [e]
    rw [pathsAt,if_pos (loose_of_near hp ha hh (no _ (c.1 _ hu)) (g _ hu)),one_mul]
    rw [zero_add] at s
    exact base _ c s
  | succ k ih =>
    rcases S.eq_empty_or_nonempty with e|⟨u,hu⟩
    · simp [e]
    rw [pathsAt,if_pos (loose_of_near hp ha hh (no _ (c.1 _ hu)) (g _ hu)),add_mul,add_mul]
    rw [Nat.succ_add] at s
    have upper (i : Fin 3) : (F.part i S).card ≤ pathsAt k (pulse v i.val) (3*h)*B :=
      ih (F.subcluster i c) (F.subsep i s) (by omega) (by omega) (F.subnear i c g)
    exact (F.split_card c).trans (Nat.add_le_add (Nat.add_le_add (upper 0) (upper 1)) (upper 2))

end Fan.Bound.Flow

namespace Fan.Bound

def InBand (A u : ℤ) (a r : ℕ) := |u-A*((a:ℤ)-256)|≤A*r

lemma bisect {A u : ℤ} {a e : ℕ} (ha : 2*e≤a) (g : InBand A u a (2*e)) :
    InBand A u (a-e) e ∨ InBand A u (a+e) e := by
  simp only [InBand,abs_le,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
    Nat.cast_sub (show e≤a by omega)] at *
  by_cases h : u≤A*((a:ℤ)-256)
  · left; constructor <;> linarith
  · right; constructor <;> linarith

lemma follow_box (i mark n j a b r : ℕ) (x y A : ℤ)
    (er : r=2^(n+1)) (la : r≤a) (lb : r≤b) (ha : a+r≤512) (hb : b+r≤512)
    (hx : InBand A x a r) (hy : InBand A y b r) (ok : walkN i mark n j a b r=true) :
    ∃ a b r : ℕ, InBand A x a r ∧ InBand A y b r ∧
      pathsAt 6 (face i (a-256) (b-256)) (2*r+2)≤21 := by
  induction n generalizing j a b r with
  | zero =>
    exact ⟨a,b,r,hx,hy,(testN_ok i a b r (by omega) (by omega)).mp ok⟩
  | succ n ih =>
    rw [walkN] at ok
    split at ok
    · let e := 2^(n+1)
      have he : r=2*e := er.trans (pow_succ' _ _)
      have hd : r/2=e := by omega
      simp only [Bool.and_eq_true,hd] at ok
      obtain ⟨⟨⟨p,q⟩,s⟩,t⟩ := ok
      rw [he] at hx hy
      rcases bisect (by omega) hx with g|g <;>
        rcases bisect (by omega) hy with h|h
      · exact ih _ _ _ e rfl (by omega) (by omega) (by omega) (by omega) g h p
      · exact ih _ _ _ e rfl (by omega) (by omega) (by omega) (by omega) g h q
      · exact ih _ _ _ e rfl (by omega) (by omega) (by omega) (by omega) g h s
      · exact ih _ _ _ e rfl (by omega) (by omega) (by omega) (by omega) g h t
    · exact ⟨a,b,r,hx,hy,(testN_ok i a b r (by omega) (by omega)).mp ok⟩

def Survey := ∀ i : Fin 6, ∃ mark : ℕ, walkN i.val mark 7 0 256 256 256=true

def panel (i : ℕ) (A x y : ℤ) :=
  let c : ℤ := if i%2=0 then A else -A
  if i<2 then Vec.mk c x y else if i<4 then Vec.mk x c y else Vec.mk x y c

lemma rim (v : Vec) {m t : ℤ} (ht : t%3≠0) (fv : Fr m t v) :
    ∃ (i : Fin 6) (A x y : ℤ), 0<A ∧ m≤3*A^2 ∧ |x|≤A ∧ |y|≤A ∧
      v=panel i.val A x y := by
  let A := max (max |v.x| |v.y|) |v.z|
  have ax := abs_choice v.x
  have ay := abs_choice v.y
  have az := abs_choice v.z
  have bx := abs_nonneg v.x
  have by' := abs_nonneg v.y
  have bz := abs_nonneg v.z
  have hx : |v.x|≤A := by unfold A;omega
  have hy : |v.y|≤A := by unfold A;omega
  have hz : |v.z|≤A := by unfold A;omega
  have ha : 0<A := by have := fv.a3;omega
  have hsq : m≤3*A^2 := by
    rw [abs_le] at hx hy hz
    nlinarith [fv.norm]
  have e : v.x=A ∨ v.x= -A ∨ v.y=A ∨ v.y= -A ∨ v.z=A ∨ v.z= -A := by
    unfold A;omega
  rcases e with e|e|e|e|e|e
  · exact ⟨0,A,v.y,v.z,ha,hsq,hy,hz,by change v=⟨A,v.y,v.z⟩;rw [← e]⟩
  · exact ⟨1,A,v.y,v.z,ha,hsq,hy,hz,by change v=⟨-A,v.y,v.z⟩;rw [← e]⟩
  · exact ⟨2,A,v.x,v.z,ha,hsq,hx,hz,by change v=⟨v.x,A,v.z⟩;rw [← e]⟩
  · exact ⟨3,A,v.x,v.z,ha,hsq,hx,hz,by change v=⟨v.x,-A,v.z⟩;rw [← e]⟩
  · exact ⟨4,A,v.x,v.y,ha,hsq,hx,hy,by change v=⟨v.x,v.y,A⟩;rw [← e]⟩
  · exact ⟨5,A,v.x,v.y,ha,hsq,hx,hy,by change v=⟨v.x,v.y,-A⟩;rw [← e]⟩

end Fan.Bound

namespace Fan.Bound

def Box (x y : Vec) (h : ℤ) :=
  |x.x-y.x| ≤ h ∧ |x.y-y.y| ≤ h ∧ |x.z-y.z| ≤ h

lemma box_of_band (i : Fin 6) {a b r : ℕ} {A x y : ℤ} (ha : 0<A)
    (hx : InBand A (256*x) a r) (hy : InBand A (256*y) b r) :
    Box (sm 256 (panel i.val A x y)) (sm A (face i.val (a-256) (b-256))) (A*r) := by
  have h : 0≤A*r := mul_nonneg ha.le (by omega)
  unfold InBand at hx hy
  have g : 256*A=A*256 := mul_comm _ _
  fin_cases i <;> norm_num [Box,sm,panel,face,g] <;> omega

lemma box_cluster {m A : ℤ} {v w : Vec} (ha : 0<A) (hm : m≤3*A^2)
    (d : 3*256^2*N (sub w v) ≤ m) : Box (sm 256 w) (sm 256 v) A := by
  simp only [Box,sm,abs_le]
  simp only [N,dot,sub] at d
  have g : (256*w.x-256*v.x)*(256*w.x-256*v.x)+(256*w.y-256*v.y)*(256*w.y-256*v.y)+
      (256*w.z-256*v.z)*(256*w.z-256*v.z) ≤ A^2 := by linarith only [hm,d]
  exact ⟨coord ha.le g,coord (y:=256*w.x-256*v.x) (z:=256*w.z-256*v.z) ha.le (by linarith only [g]),
    coord (y:=256*w.x-256*v.x) (z:=256*w.y-256*v.y) ha.le (by linarith only [g])⟩

lemma join_box {w v z : Vec} {A r : ℤ} (b : Box w v A) (c : Box v z (A*r)) :
    N (sub w z) ≤ (A*(2*r+2))^2 := by
  simp only [Box,abs_le] at b c
  have aux {x : ℤ} (g : -(A+A*r) ≤ x ∧ x≤A+A*r) :
      x*x ≤ (A+A*r)^2 := by nlinarith
  have hx := aux (x:=w.x-z.x) (by omega)
  have hy := aux (x:=w.y-z.y) (by omega)
  have hz := aux (x:=w.z-z.z) (by omega)
  simp only [N,dot,sub]
  linarith only [hx,hy,hz,sq_nonneg (A+A*r)]

theorem cap (surveyed : Survey) {m t : ℤ} (ht : t%3≠0) (no : AllBad m t)
    (F : Flow m t) (l : ℕ) : F.Caps (6*l) (21^l) := by
  induction l with
  | zero =>
    intro S _ s
    rw [pow_zero,Finset.card_le_one]
    exact fun v hv w hw => s v hv w hw (by rw [mul_zero];trivial)
  | succ l ih =>
    intro S c s
    rcases S.eq_empty_or_nonempty with h|⟨v,hv⟩
    · simp [h]
    obtain ⟨i,A,x,y,ha,hm,hx,hy,e⟩ := rim _ ht (c.1 _ hv)
    obtain ⟨mark,ok⟩ := surveyed i
    have init {z : ℤ} (ez : |z|≤A) : InBand A (256*z) 256 256 := by
      norm_num [InBand,abs_mul];omega
    obtain ⟨a,b,r,p,q,g⟩ := follow_box i.val mark 7 0 256 256 256 _ _ A rfl
      (by decide) (by decide) (by decide) (by decide) (init hx) (init hy) ok
    let z := face i.val (a-256) (b-256)
    have h : Near S 256 A z (2*r+2) := by
      intro w hw
      apply join_box (box_cluster ha hm (c.2 _ hw _ hv))
      rw [e];exact box_of_band i ha p q
    rw [Nat.mul_succ,Nat.add_comm] at s
    rw [pow_succ']
    exact (F.in_ball no ih 6 c s (by decide) ha (by omega) h).trans
      (Nat.mul_le_mul_right _ g)

end Fan.Bound

namespace Fan.Bound

lemma partition (f : Vec → ℤ) {Q : ℤ} {B : ℕ} (k : ℕ)
    (S : Finset Vec) (a : ℤ) (h : ∀ v ∈ S, |f v-a|≤2^k*Q)
    (base : ∀ T : Finset Vec, T ⊆ S → (∀ v ∈ T, ∀ w ∈ T, |f v-f w|≤2*Q) → T.card≤B) :
    S.card ≤ 2^k*B := by
  induction k generalizing S a with
  | zero =>
    simp only [pow_zero,one_mul,abs_le] at h ⊢
    refine base S (Finset.Subset.refl S) ?_
    intro v hv w hw
    have := h v hv
    have := h w hw
    rw [abs_le];omega
  | succ k ih =>
    let L := S.filter (fun v => f v≤a)
    let R := S.filter (fun v => a<f v)
    have e : S ⊆ L ∪ R := by
      intro v hv
      simp only [L,R,Finset.mem_union,Finset.mem_filter,hv,true_and]
      omega
    have bl : L ⊆ S := Finset.filter_subset _ _
    have br : R ⊆ S := Finset.filter_subset _ _
    simp only [pow_succ',mul_assoc,abs_le] at h
    have l : L.card ≤ 2^k*B := by
      apply ih L (a-2^k*Q) _ (fun T b => base T (b.trans bl))
      intro v hv
      have := h v (bl hv)
      have := (Finset.mem_filter.mp hv).2
      rw [abs_le];omega
    have r : R.card ≤ 2^k*B := by
      apply ih R (a+2^k*Q) _ (fun T b => base T (b.trans br))
      intro v hv
      have := h v (br hv)
      have := (Finset.mem_filter.mp hv).2
      rw [abs_le];omega
    rw [pow_succ',mul_assoc,two_mul]
    exact (Finset.card_le_card e).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add l r))

lemma small_sq {x y Q : ℤ} (h : |2048*x-2048*y|≤2*Q) :
    1024^2*(x-y)^2 ≤ Q^2 := by
  rw [abs_le] at h
  nlinarith

theorem upper (surveyed : Survey) {m t : ℤ} (ht : t%3≠0) (no : AllBad m t)
    (l : ℕ) (big : 4*m<((3:ℤ)^(3*l+1))^2)
    (S : Finset Vec) (all : ∀ v ∈ S, Fr m t v) :
    S.card ≤ 2^33*21^l := by
  rcases S.eq_empty_or_nonempty with e|hne
  · simp [e]
  let size (v : Vec) := max (max |v.x| |v.y|) |v.z|
  obtain ⟨u,hu,H⟩ := Finset.exists_max_image S size hne
  let Q := size u
  obtain ⟨a,b,c⟩ := Fr.get_bounds (all _ hu)
  have hq : Q^2≤ m := by
    unfold Q size
    simp only [max_def]
    split_ifs <;> rw [sq_abs] <;> assumption
  have bounds (v : Vec) (hv : v ∈ S) :
      |2048*v.x-0|≤2^11*Q ∧ |2048*v.y-0|≤2^11*Q ∧ |2048*v.z-0|≤2^11*Q := by
    have h : size v≤Q := H v hv
    unfold size at h
    norm_num [abs_mul]; omega
  rw [show 33=11+(11+11) by decide,pow_add,pow_add,mul_assoc,mul_assoc]
  apply partition (fun v => 2048*v.x) 11 S 0 (fun v hv => (bounds _ hv).1)
  intro T hT gT
  apply partition (fun v => 2048*v.y) 11 T 0 (fun v hv => (bounds _ (hT hv)).2.1)
  intro U hU gU
  apply partition (fun v => 2048*v.z) 11 U 0 (fun v hv => (bounds _ (hT (hU hv))).2.2)
  intro V hV gV
  have f : ∀ v ∈ V, Fr m t v := fun v hv => all _ (hT (hU (hV hv)))
  let F := generate m t ht
  apply cap surveyed ht no F l V
  · refine ⟨f,?_⟩
    intro v hv w hw
    have x := small_sq (gT v (hU (hV hv)) w (hU (hV hw)))
    have y := small_sq (gU v (hV hv) w (hV hw))
    have z := small_sq (gV v hv w hw)
    simp only [N,dot,sub]
    linarith only [x,y,z,hq,sq_nonneg Q]
  · intro v hv w hw g
    rw [show 6*l=2*(3*l) by omega] at g
    exact F.distinguish ht _ (f _ hv) (f _ hw) g big

end Fan.Bound

namespace Fan.Ham

structure Q where
  r : ℤ
  x : ℤ
  y : ℤ
  z : ℤ

def mul (a b : Q) : Q :=
  ⟨a.r*b.r-a.x*b.x-a.y*b.y-a.z*b.z,
   a.r*b.x+a.x*b.r+a.y*b.z-a.z*b.y,
   a.r*b.y+a.y*b.r+a.z*b.x-a.x*b.z,
   a.r*b.z+a.z*b.r+a.x*b.y-a.y*b.x⟩

def bar (a : Q) : Q := ⟨a.r,-a.x,-a.y,-a.z⟩
def mag (a : Q) := a.r^2+a.x^2+a.y^2+a.z^2
def pureQ (v : Vec) : Q := ⟨0,v.x,v.y,v.z⟩
def spin (a : Q) (v w : Vec) := mul a (pureQ v) = mul (pureQ w) a
def line (v : Vec) (x y : ℤ) : Q := ⟨x,y*v.x,y*v.y,y*v.z⟩
def sizeQ (n : ℤ) (q : Q) : Q := ⟨n*q.r,n*q.x,n*q.y,n*q.z⟩

lemma assoc (a b c : Q) : mul (mul a b) c=mul a (mul b c) := by
  simp only [mul];congr 1 <;> ring

lemma rev (a b : Q) : bar (mul a b)=mul (bar b) (bar a) := by
  simp only [mul,bar];congr 1 <;> ring

lemma back {a : Q} {v w : Vec} (h : spin a v w) : spin (bar a) w v := by
  simp only [spin,mul,bar,pureQ,Q.mk.injEq] at *
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

lemma together {a b : Q} {v w z : Vec} (h : spin a v w) (g : spin b z v) :
    spin (mul a b) z w := by
  unfold spin at *
  rw [assoc,g,← assoc, h,assoc]

lemma factor (a b : Q) : mag (mul (bar a) b)=mag a*mag b := by
  simp only [mag,mul,bar];ring

lemma relative (a b c : Q) :
    mul (bar (mul (bar a) b)) (mul (bar a) c) = sizeQ (mag a) (mul (bar b) c) := by
  simp only [mul,bar,sizeQ,mag];congr 1 <;> ring

lemma centre {n : ℤ} {v : Vec} (hv : N v=n) (hp : 0<n) (hs : Squarefree n)
    {q : Q} (g : spin q v v) : ∃ x y : ℤ, q=line v x y := by
  let a := q.x*v.x+q.y*v.y+q.z*v.z
  simp only [spin,mul,pureQ,Q.mk.injEq] at g
  have xy : q.x*v.y=q.y*v.x := by linarith
  have yz : q.y*v.z=q.z*v.y := by linarith
  have zx : q.z*v.x=q.x*v.z := by linarith
  simp only [N,dot] at hv
  have ex : a*v.x=n*q.x := by unfold a;rw [← hv];linear_combination -v.y*xy+v.z*zx
  have ey : a*v.y=n*q.y := by unfold a;rw [← hv];linear_combination v.x*xy-v.z*yz
  have ez : a*v.z=n*q.z := by unfold a;rw [← hv];linear_combination -v.x*zx+v.y*yz
  have hd : n∣a^2 :=
    ⟨q.x^2+q.y^2+q.z^2,by
      calc
        a^2 = q.x*(a*v.x)+q.y*(a*v.y)+q.z*(a*v.z) := by unfold a;ring
        _ = _ := by rw [ex,ey,ez];ring⟩
  obtain ⟨y,hy⟩ := (hs.dvd_pow_iff_dvd (by decide : 2≠0)).mp hd
  rw [hy,mul_assoc] at ex ey ez
  refine ⟨q.r,y,?_⟩
  change Q.mk q.r q.x q.y q.z=_
  simp only [line,Q.mk.injEq]
  exact ⟨trivial,(mul_left_cancel₀ hp.ne' ex).symm,(mul_left_cancel₀ hp.ne' ey).symm,
    (mul_left_cancel₀ hp.ne' ez).symm⟩

end Fan.Ham

namespace Fan.Ham

lemma mag_line {v : Vec} {n : ℤ} (hv : N v=n) (a b : ℤ) :
    mag (line v a b)=a^2+n*b^2 := by
  rw [← hv]
  simp only [mag,line,N,dot];ring

lemma line_inj {v : Vec} (hv : 0<N v) {x y z w : ℤ} (h : line v x y=line v z w) :
    y=w := by
  have eq : y*N v=w*N v := by
    simp only [line,Q.mk.injEq] at h
    simp only [N,dot,mul_add,← mul_assoc,h.2.1,h.2.2.1,h.2.2.2]
  exact mul_right_cancel₀ hv.ne' eq

lemma line_det (v : Vec) (p q r s : ℤ) :
    mul (bar (line v p q)) (line v r s)=line v (p*r+N v*q*s) (p*s-q*r) := by
  simp only [mul,line,bar,N,dot];congr 1 <;> ring

lemma det {v : Vec} (hv : 0<N v) {a b c : Q} {p q r s t u : ℤ}
    (hb : mul (bar a) b=line v p q) (hc : mul (bar a) c=line v r s)
    (he : mul (bar b) c=line v t u) :
    p*s-q*r=mag a*u := by
  have e := relative a b c
  rw [hb,hc,he,line_det] at e
  apply line_inj hv (x:=p*r+N v*q*s) (z:=mag a*t)
  rw [e]
  simp only [line,sizeQ,mul_assoc]

lemma prime_gap {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q)
    {a : ℤ} (e : a^2=(p:ℤ)*q) : False := by
  have h : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have ha : (p:ℤ)∣a := h.dvd_of_dvd_pow (show (p:ℤ)∣a^2 by rw [e];exact dvd_mul_right _ _)
  obtain ⟨k,hk⟩ := ha
  have hq' : (p:ℤ)∣q := by
    refine ⟨k^2,mul_left_cancel₀ h.ne_zero ?_⟩
    rw [← e,hk];ring
  exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (by exact_mod_cast hq'))

end Fan.Ham
namespace Fan.Bound
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
def marks0 : ℕ := 0x480000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a000001000020000aff4001f400000000000000000000000000000000000001fffffffe00000001ff99f
theorem visited0 : walkN 0 marks0 7 0 256 256 256 = true := by decide +kernel
def marks1 : ℕ := 0x440000000000000000001100000000000000000000000000000000000000000000000000000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c000800b40000000000000000000000000000000000000000025be0051bf9c021c0000000161f4000000003e00000000011000000000000000000000000000000e0000000000400000067fffffd001f801fffe41ffbe01f808000e0061fffffffef7fff
theorem visited1 : walkN 1 marks1 7 0 256 256 256 = true := by decide +kernel
def marks2 : ℕ := 0x20100000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0141f60000be00000142000400080000000000000000000000000000000001fffffffe00000001ff99f
theorem visited2 : walkN 2 marks2 7 0 256 256 256 = true := by decide +kernel
def marks3 : ℕ := 0x18000000000000000000000000000022000000000000000000000800008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ebe008225fc41a1fdb80000880000000001e400000000000001400a0010000000000000000020120000000000000000000000000000000000000000000000000002000000000160000003ffffff9f01fc01fffe61e79e009a0000060161fffffffef7fff
theorem visited3 : walkN 3 marks3 7 0 256 256 256 = true := by decide +kernel
def marks4 : ℕ := 0xa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000404000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020000000061f6000000001e1000000000f00020c0fe19e5b00000000000000000000000000000000000000000000000000000000000000000000000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008a1fe1e41e19fffe000000000040000000001800000000010010000200000149fffe01401801fffff7bff
theorem visited4 : walkN 4 marks4 7 0 256 256 256 = true := by decide +kernel
def marks5 : ℕ := 0x60000000000000000000000000000000000000000000000000000000000000000000200000000000000000000880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000220000000001f000000000be1a00000000e100e1f42c01f690000000000000000000000000000000000000000001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000407e01f5fe09fffe000000000140000000000800000000010010000000021805fffe01401801fffff7bff
theorem visited5 : walkN 5 marks5 7 0 256 256 256 = true := by decide +kernel
end Fan.Bound

namespace Fan.Bound
theorem surveyed : Survey := by
  intro i
  fin_cases i
  · exact ⟨_,visited0⟩
  · exact ⟨_,visited1⟩
  · exact ⟨_,visited2⟩
  · exact ⟨_,visited3⟩
  · exact ⟨_,visited4⟩
  · exact ⟨_,visited5⟩

end Fan.Bound

namespace Fan.Bound

theorem count (m t : ℤ) (ht : t%3≠0) (no : AllBad m t)
    (l : ℕ) (big : 4*m<((3:ℤ)^(3*l+1))^2)
    (S : Finset Vec) (all : ∀ v ∈ S, Fr m t v) :
    S.card ≤ 2^33*21^l := upper surveyed ht no l big S all

end Fan.Bound

namespace Fan.Ham

def Route (v w : Vec) (p : ℕ) := ∃ a : Q, mag a=p ∧ spin a v w

lemma coordinates {v w : Vec} {n : ℤ} (hv : N v=n) (hp : 0<n) (hs : Squarefree n)
    {S : Finset ℕ} (ne : S.Nonempty) (good : ∀ p ∈ S, p.Prime ∧ Route v w p) :
    ∃ (d : ℤ) (x y : ℕ → ℤ), 0<d ∧ (∀ p ∈ S, (x p)^2+n*(y p)^2=d*p) ∧
      ∀ p ∈ S, ∀ q ∈ S, p≠q → d ≤ |x p*y q-y p*x q| := by
  classical
  have all (p : ℕ) : ∃ a : Q, p ∈ S → mag a=p ∧ spin a v w := by
    by_cases h : p ∈ S
    · obtain ⟨a,g⟩ := (good p h).2
      exact ⟨a,fun _ => g⟩
    · exact ⟨⟨0,0,0,0⟩,fun k => (h k).elim⟩
  choose a H using all
  obtain ⟨i,hi⟩ := ne
  have d0 : 0 < mag (a i) := by
    rw [(H i hi).1];exact_mod_cast (good _ hi).1.pos
  have pairs (p q : ℕ) : ∃ b c : ℤ, p ∈ S → q ∈ S → mul (bar (a p)) (a q)=line v b c := by
    by_cases e : p ∈ S ∧ q ∈ S
    · obtain ⟨b,c,g⟩ := centre hv hp hs (together (back (H p e.1).2) (H q e.2).2)
      exact ⟨b,c,fun _ _ => g⟩
    · exact ⟨0,0,fun f g => (e ⟨f,g⟩).elim⟩
  choose x y he using pairs
  refine ⟨mag (a i),x i,y i,d0,?_,?_⟩
  · intro p h
    rw [← mag_line hv,← he i p hi h,factor,(H p h).1]
  intro p h q k np
  have hvp : 0<N v := hv.symm ▸ hp
  have t := det hvp (he i p hi h) (he i q hi k) (he p q h k)
  have y0 : y p q≠0 := by
    intro e
    apply prime_gap (good _ h).1 (good _ k).1 np (a:=x p q)
    have g := factor (a p) (a q)
    rw [he p q h k,mag_line hv,e,(H p h).1,(H q k).1] at g
    simpa using g
  rw [t,abs_mul,abs_of_pos d0]
  exact le_mul_of_one_le_right d0.le (by have := abs_pos.mpr y0;omega)

end Fan.Ham

namespace Fan.Ham

lemma plane {F : Type*} [Field F] (x y z k : F)
    (h : x^2+y^2≠0) (g : k^2+(x^2+y^2+z^2)=0) :
    ∃ A B, A^2+B^2+1=0 ∧ -B*x+A*y+z=0 := by
  refine ⟨(-y*z+k*x)/(x^2+y^2),(x*z+k*y)/(x^2+y^2),?_,?_⟩
  · field_simp
    linear_combination (x^2+y^2)*g
  · field_simp
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a004432.R1.H1.R1.H4.lean (via LTS Wiki)
-- Specialize the three polynomial identities of turn_factor to the null plane.
lemma rotate_zero {F : Type*} [Field F] (x y z A B r s t u : F)
    (hab : A^2+B^2+1=0) (h : -B*x+A*y+z=0)
    (hr : r=A*s+B*t) (hu : u=B*s-A*t) :
    (r^2+s^2-t^2-u^2)*x + 2*(s*t+r*u)*y + 2*(s*u-r*t)*z=0 ∧
    2*(s*t-r*u)*x + (r^2+t^2-s^2-u^2)*y + 2*(t*u+r*s)*z=0 ∧
    2*(s*u+r*t)*x + 2*(t*u-r*s)*y + (r^2+u^2-s^2-t^2)*z=0 := by
  rw [hr,hu]
  refine ⟨?_,?_,?_⟩
  · linear_combination ((s^2-t^2)*x+2*s*t*y)*hab+2*(B*(s^2-t^2)-2*A*s*t)*h
  · linear_combination (2*s*t*x-(s^2-t^2)*y)*hab+2*(A*(s^2-t^2)+2*B*s*t)*h
  · linear_combination ((s^2+t^2)*z)*hab-2*(s^2+t^2)*h

def turn (r s t u : ℤ) (v : Vec) : Vec :=
  ⟨(r^2+s^2-t^2-u^2)*v.x+2*(s*t+r*u)*v.y+2*(s*u-r*t)*v.z,
   2*(s*t-r*u)*v.x+(r^2+t^2-s^2-u^2)*v.y+2*(t*u+r*s)*v.z,
   2*(s*u+r*t)*v.x+2*(t*u-r*s)*v.y+(r^2+u^2-s^2-t^2)*v.z⟩

lemma turn_div {p : ℕ} [Fact p.Prime] {A B : ZMod p} (v : Vec) (r s t u : ℤ)
    (hab : A^2+B^2+1=0) (h : -B*v.x+A*v.y+v.z=0)
    (hr : (r:ZMod p)=A*s+B*t) (hu : (u:ZMod p)=B*s-A*t) : Dvd p (turn r s t u v) := by
  have e := rotate_zero _ _ _ _ _ _ _ _ _ hab h hr hu
  simp only [Dvd,turn,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact e

lemma turns {p : ℕ} (hp : 0<p) (r s t u : ℤ)
    (hq : r^2+s^2+t^2+u^2=(p:ℤ)) {v : Vec} (e : Dvd p (turn r s t u v)) :
    ∃ w, N w=N v ∧ Route v w p := by
  obtain ⟨w,hw⟩ := Bound.mul_witness e
  have p0 : (p:ℤ)≠0 := by omega
  let a := bar ⟨r,s,t,u⟩
  refine ⟨w,?_,a,?_,?_⟩
  · have eq : N (turn r s t u v)=(r^2+s^2+t^2+u^2)^2*N v := by
      simp only [turn,N,dot];ring
    rw [hw,hq] at eq
    apply mul_left_cancel₀ (pow_ne_zero 2 p0)
    rw [← eq];simp only [N,dot,sm];ring
  · simpa only [a,mag,bar,neg_sq] using hq
  have eq : sizeQ (r^2+s^2+t^2+u^2) (mul a (pureQ v)) =
      mul (pureQ (turn r s t u v)) a := by
    simp only [a,sizeQ,bar,mul,pureQ,turn];congr 1 <;> ring
  rw [hw,hq] at eq
  have e : sizeQ p (mul a (pureQ v))=sizeQ p (mul (pureQ w) a) := by
    rw [eq];simp only [sizeQ,mul,pureQ,sm];congr 1 <;> ring
  simp only [sizeQ,Q.mk.injEq,mul_right_inj' p0] at e
  simp only [spin,mul,Q.mk.injEq]
  exact e

end Fan.Ham

namespace Fan.Ham

def cyc (v : Vec) : Vec := ⟨v.y,v.z,v.x⟩

lemma cyc_mag (v : Vec) : N (cyc v)=N v := by simp only [N,dot,cyc];ring

lemma cyc_route {v w : Vec} {p : ℕ} (h : Route v w p) :
    Route (cyc v) (cyc w) p := by
  obtain ⟨q,g,k⟩ := h
  refine ⟨⟨q.r,q.y,q.z,q.x⟩,?_,?_⟩
  · simp only [mag] at *;linarith
  · simp only [spin,mul,pureQ,cyc,Q.mk.injEq] at k ⊢
    refine ⟨?_,?_,?_,?_⟩ <;> linarith

def Lift := ∀ (p : ℕ), 0<p → ∀ A B : ℤ,
    (A : ZMod p)^2+(B : ZMod p)^2+1=0 →
    ∃ r s t u : ℤ, r^2+s^2+t^2+u^2 = (p:ℤ) ∧
      (r : ZMod p)=(A : ZMod p)*s+(B : ZMod p)*t ∧
      (u : ZMod p)=(B : ZMod p)*s-(A : ZMod p)*t

lemma split_source (L : Lift) {p : ℕ} (hp : p.Prime) (ho : 2<p)
    (k : ZMod p) (hk : k≠0) {v : Vec} (g : k^2+(N v:ZMod p)=0) :
    ∃ w, N w=N v ∧ Route v w p := by
  let _ : Fact p.Prime := ⟨hp⟩
  have aux (u : Vec) (e : N u=N v) (h : (u.x:ZMod p)^2+(u.y:ZMod p)^2≠0) :
      ∃ w, N w=N v ∧ Route u w p := by
    have eu : k^2+((u.x:ZMod p)^2+(u.y:ZMod p)^2+(u.z:ZMod p)^2)=0 := by
      rw [← e] at g
      simpa [N,dot,sq] using g
    obtain ⟨A,B,a,b⟩ := plane _ _ _ _ h eu
    have cast (z : ZMod p) : ((z.val:ℤ):ZMod p)=z := by simp
    obtain ⟨r,s,t,f,n,m,o⟩ := L p hp.pos A.val B.val (by rw [cast,cast];exact a)
    rw [cast,cast] at m o
    rw [← e]
    exact turns hp.pos r s t f n (turn_div u r s t f a b m o)
  by_cases a : (v.x:ZMod p)^2+(v.y:ZMod p)^2≠0
  · exact aux v rfl a
  by_cases b : (v.y:ZMod p)^2+(v.z:ZMod p)^2≠0
  · obtain ⟨w,e,h⟩ := aux (cyc v) (cyc_mag _) b
    exact ⟨cyc (cyc w),by rw [cyc_mag,cyc_mag,e],cyc_route (cyc_route h)⟩
  have c : (v.z:ZMod p)^2+(v.x:ZMod p)^2≠0 := by
    intro f
    have two : (2:ZMod p)≠0 := by
      have h := ZMod.natCast_eq_zero_iff 2 p
      exact_mod_cast mt h.mp (Nat.not_dvd_of_pos_of_lt (by decide) ho)
    have j : k^2+((v.x:ZMod p)^2+(v.y:ZMod p)^2+(v.z:ZMod p)^2)=0 := by
      simpa [N,dot,sq] using g
    apply (mul_ne_zero two (pow_ne_zero 2 hk))
    push Not at a b
    linear_combination 2*j-a-b-f
  obtain ⟨w,e,h⟩ := aux (cyc (cyc v)) (by rw [cyc_mag,cyc_mag]) c
  exact ⟨cyc w,by rw [cyc_mag,e],cyc_route h⟩

end Fan.Ham
end PowerEight
namespace PowerEight

namespace Fan.Ham

open Real

lemma count_line {S : Finset ℕ} (f : ℕ → ℝ) (B : ℝ)
    (h : ∀ i ∈ S, |f i|≤B) (sep : ∀ i ∈ S, ∀ j ∈ S, i≠j → 1≤|f i-f j|)
    (hb : 0≤B) : (S.card:ℝ) ≤ 1+2*B := by
  let code := fun i => ⌊f i+B⌋₊
  have nonneg (i : ℕ) (hi : i ∈ S) : 0≤f i+B := by
    linarith [(abs_le.mp (h i hi)).1]
  have c : S.card ≤ (Finset.range (⌊2*B⌋₊+1)).card := by
    apply Finset.card_le_card_of_injOn code
    · intro i hi
      apply Finset.mem_range.mpr
      exact Nat.lt_succ_of_le (Nat.floor_mono (by linarith [(abs_le.mp (h i hi)).2]))
    · intro i hi j hj e
      by_contra n
      have u := sep i hi j hj n
      have a := Nat.floor_le (nonneg i hi)
      have b := Nat.floor_le (nonneg j hj)
      have x := Nat.lt_floor_add_one (f i+B)
      have y := Nat.lt_floor_add_one (f j+B)
      unfold code at e
      rw [e] at a x
      apply (not_lt_of_ge u)
      rw [abs_lt];constructor <;> linarith
  rw [Finset.card_range] at c
  have e : (S.card:ℝ) ≤ (⌊2*B⌋₊:ℝ)+1 := by exact_mod_cast c
  linarith [Nat.floor_le (show 0≤2*B by positivity)]

lemma map_chart {S : Finset ℕ} (a b : ℕ → ℝ) {d R T : ℝ}
    (hd : 0<d) (hr : 0<R) (ht : 0<T)
    (size : ∀ i ∈ S, 0<a i^2+b i^2 ∧ a i^2+b i^2≤d*T ∧ |b i|≤|a i|)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i≠j → R*d≤|a i*b j-b i*a j|) :
    (S.card:ℝ) ≤ 1+2*(T/R) := by
  let f := fun i => b i/a i
  have nz (i : ℕ) (hi : i ∈ S) : a i≠0 := by
    intro eq
    obtain ⟨x,_,y⟩ := size _ hi
    rw [eq,abs_zero] at y
    have e := abs_nonpos_iff.mp y
    rw [eq,e] at x
    norm_num at x
  refine count_line (fun i => T/R*f i) (T/R) ?_ ?_ (by positivity)
  · intro i hi
    have h : |f i|≤1 := by
      rw [show f i=b i/a i by rfl,abs_div]
      exact (div_le_one (abs_pos.mpr (nz _ hi))).mpr (size _ hi).2.2
    rw [abs_mul,abs_of_pos (div_pos ht hr)]
    exact mul_le_of_le_one_right (by positivity) h
  intro i hi j hj n
  have h := sep i hi j hj n
  have e : a i*b j-b i*a j=(a i*a j)*(f j-f i) := by
    unfold f
    have p := nz _ hi
    have q := nz _ hj
    field_simp
  have g : |a i*a j|≤d*T := by
    have I := (size i hi).2.1
    have J := (size j hj).2.1
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (a i+a j),sq_nonneg (a i-a j),
      sq_nonneg (b i),sq_nonneg (b j)]
  rw [e,abs_mul,abs_sub_comm (f j)] at h
  have lower := h.trans (mul_le_mul_of_nonneg_right g (abs_nonneg _))
  rw [← mul_sub,abs_mul,abs_of_pos (div_pos ht hr),div_mul_eq_mul_div,le_div_iff₀ hr,one_mul]
  apply le_of_mul_le_mul_left _ hd
  linarith only [lower]

end Fan.Ham

namespace Fan.Ham

open Real

lemma packed {S : Finset ℕ} (a b : ℕ → ℝ) {d R T : ℝ}
    (hd : 0<d) (hr : 0<R) (ht : 0<T)
    (size : ∀ i ∈ S, 0<a i^2+b i^2 ∧ a i^2+b i^2≤d*T)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i≠j → R*d≤|a i*b j-b i*a j|) :
    (S.card:ℝ) ≤ 2+4*T/R := by
  let L := S.filter (fun i => |b i|≤|a i|)
  let U := S.filter (fun i => ¬|b i|≤|a i|)
  have ll : L ⊆ S := Finset.filter_subset _ _
  have uu : U ⊆ S := Finset.filter_subset _ _
  have e : (S.card:ℝ)=L.card+(U.card:ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s:=S) (fun i => |b i|≤|a i|)).symm
  have l : (L.card:ℝ)≤1+2*(T/R) := by
    refine map_chart a b hd hr ht ?_ (fun i hi j hj => sep i (ll hi) j (ll hj))
    intro i hi
    obtain ⟨x,y⟩ := size i (ll hi)
    exact ⟨x,y,(Finset.mem_filter.mp hi).2⟩
  have u : (U.card:ℝ)≤1+2*(T/R) := by
    refine map_chart b a hd hr ht ?_ ?_
    · intro i hi
      obtain ⟨x,y⟩ := size i (uu hi)
      rw [add_comm]
      exact ⟨x,y,(not_le.mp (Finset.mem_filter.mp hi).2).le⟩
    · intro i hi j hj n
      rw [abs_sub_comm]
      exact sep i (uu hi) j (uu hj) n
  rw [e,show 2+4*T/R=1+2*(T/R)+(1+2*(T/R)) by ring]
  exact add_le_add l u

theorem multiplicity {v w : Vec} {n : ℤ} (hv : N v=n) (hp : 0<n) (hs : Squarefree n)
    {T : ℝ} (ht : 0<T) {S : Finset ℕ}
    (good : ∀ p ∈ S, p.Prime ∧ Route v w p) (ub : ∀ p ∈ S, (p:ℝ)≤T) :
    (S.card:ℝ) ≤ 2+4*T/√(n:ℝ) := by
  rcases S.eq_empty_or_nonempty with e|ne
  · rw [e,Finset.card_empty,Nat.cast_zero];positivity
  obtain ⟨d,x,y,hd,size,sep⟩ := coordinates hv hp hs ne good
  have hn : 0<(n:ℝ) := by exact_mod_cast hp
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd
  have hr := Real.sqrt_pos.mpr hn
  apply packed (fun i => (x i:ℝ)) (fun i => √(n:ℝ)*(y i:ℝ)) hd' hr ht
  · intro i hi
    rw [mul_pow,Real.sq_sqrt hn.le]
    have g : (x i:ℝ)^2+(n:ℝ)*(y i:ℝ)^2=(d:ℝ)*i := by exact_mod_cast size i hi
    rw [g]
    exact ⟨mul_pos hd' (by exact_mod_cast (good i hi).1.pos),
      mul_le_mul_of_nonneg_left (ub i hi) hd'.le⟩
  intro i hi j hj n'
  have e : (d:ℝ)≤|(x i:ℝ)*y j-y i*x j| := by exact_mod_cast sep i hi j hj n'
  rw [show (x i:ℝ)*(√(n:ℝ)*y j)-√(n:ℝ)*y i*x j =
      √(n:ℝ)*((x i:ℝ)*y j-y i*x j) by ring,abs_mul,abs_of_pos hr]
  exact mul_le_mul_of_nonneg_left e hr.le

end Fan.Ham

namespace Fan.Ham

open Real

lemma weight_fibres {α β : Type*} [DecidableEq β] (f : α → β) (S : Finset α)
    {B : ℝ} (h : ∀ w ∈ S.image f, ((S.filter (fun v => f v=w)).card:ℝ)≤B) :
    (S.card:ℝ) ≤ (S.image f).card*B := by
  rw [Finset.card_eq_sum_card_image f S,Nat.cast_sum]
  exact (Finset.sum_le_sum h).trans (by rw [Finset.sum_const,nsmul_eq_mul])

theorem cover_routes {v : Vec} {n : ℤ} (hv : N v=n) (hp : 0<n) (hs : Squarefree n)
    {T B : ℝ} (ht : 0<T)
    (cap : ∀ W : Finset Vec, (∀ w ∈ W, N w=n) → (W.card:ℝ)≤B)
    (S : Finset ℕ) (good : ∀ p ∈ S, p.Prime ∧ ∃ w, N w=n ∧ Route v w p)
    (ub : ∀ p ∈ S, (p:ℝ)≤T) : (S.card:ℝ) ≤ B*(2+4*T/√(n:ℝ)) := by
  classical
  have H (p : ℕ) : ∃ w, p ∈ S → N w=n ∧ Route v w p := by
    by_cases h : p ∈ S
    · obtain ⟨w,e⟩ := (good p h).2
      exact ⟨w,fun _ => e⟩
    · exact ⟨v,fun k => (h k).elim⟩
  choose f g using H
  have bound : ((S.image f).card:ℝ)≤B := by
    apply cap
    intro w hw
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hw
    exact (g p hp).1
  apply le_trans _ (mul_le_mul_of_nonneg_right bound (show 0≤2+4*T/√(n:ℝ) by positivity))
  apply weight_fibres
  intro w _
  apply multiplicity (w:=w) hv hp hs ht
  · intro p h
    obtain ⟨e,rfl⟩ := Finset.mem_filter.mp h
    exact ⟨(good p e).1,(g p e).2⟩
  · exact fun p h => ub p (Finset.mem_filter.mp h).1

end Fan.Ham

namespace Fan.Ham

def signs (p : Bool) (x : ℤ) := if p then x else -x

lemma choose_sign {t x : ℤ} (ht : t%3≠0) (hx : x%3≠0) :
    ∃ p : Bool, signs p x%3=t%3 := by
  by_cases h : x%3=t%3
  · exact ⟨true,h⟩
  · exact ⟨false,by change (-x)%3=t%3;omega⟩

def unfoldVec (w : Vec) (j : Fin 3 × Bool × Bool) :=
  let a := signs j.2.1 w.x
  let b := signs j.2.2 w.y
  let c := w.z
  if j.1=0 then Vec.mk a b c else if j.1=1 then Vec.mk c a b else Vec.mk b c a

lemma transform {t m : ℤ} (ht : t%3≠0) (hm : m%3=2) {v : Vec} (hv : N v=m) :
    ∃ w, Fr m t w ∧ ∃ j, unfoldVec w j=v := by
  obtain ⟨x,y,z⟩ := v
  have g : x^2+y^2+z^2=m := by simpa only [N,dot,sq] using hv
  have aux {i j k : ℤ} (hi : i%3≠0) (hj : j%3≠0) (hk : k%3=0)
      (he : i^2+j^2+k^2=m) :
      ∃ p q : Bool, Fr m t ⟨signs p i,signs q j,k⟩ := by
    obtain ⟨p,hp⟩ := choose_sign ht hi
    obtain ⟨q,hq⟩ := choose_sign ht hj
    refine ⟨p,q,?_,hp,hq,hk⟩
    cases p <;> cases q <;> simpa [signs] using he
  have h : (x%3≠0 ∧ y%3≠0 ∧ z%3=0) ∨
      (y%3≠0 ∧ z%3≠0 ∧ x%3=0) ∨ (z%3≠0 ∧ x%3≠0 ∧ y%3=0) := by
    have := sq_three x
    have := sq_three y
    have := sq_three z
    omega
  rcases h with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · obtain ⟨p,q,h⟩ := aux a b c g
    exact ⟨_,h,⟨0,p,q⟩,by cases p <;> cases q <;> simp [unfoldVec,signs]⟩
  · obtain ⟨p,q,h⟩ := aux a b c (by linarith only [g])
    exact ⟨_,h,⟨1,p,q⟩,by cases p <;> cases q <;> simp [unfoldVec,signs]⟩
  · obtain ⟨p,q,h⟩ := aux a b c (by linarith only [g])
    exact ⟨_,h,⟨2,p,q⟩,by cases p <;> cases q <;> simp [unfoldVec,signs]⟩

theorem sphere_cap {t m n k : ℤ} (ht : t%3≠0) (hm : m%3=2)
    (hscale : m=k^2*n) (hk : k≠0)
    {B : ℕ} (cap : ∀ X : Finset Vec, (∀ v ∈ X, Fr m t v) → X.card≤B)
    (S : Finset Vec) (h : ∀ v ∈ S, N v=n) : S.card≤12*B := by
  let T := S.image (sm k)
  have e : T.card=S.card := by
    apply Finset.card_image_of_injOn
    intro v _ w _ hw
    cases v;cases w;simp only [sm,Vec.mk.injEq,mul_right_inj' hk] at hw ⊢
    exact hw
  have H (v : Vec) : ∃ w, v ∈ T → Fr m t w ∧ ∃ j, unfoldVec w j=v := by
    by_cases z : v ∈ T
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp z
      have hn : N (sm k u)=m := by
        rw [hscale,← h u hu]
        simp only [N,dot,sm];ring
      obtain ⟨w,a⟩ := transform ht hm hn
      exact ⟨w,fun _ => a⟩
    · exact ⟨v,fun hu => (z hu).elim⟩
  choose f l using H
  have ub : (T.image f).card≤B := by
    apply cap
    intro w hw
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hw
    exact (l u hu).1
  rw [← e,Finset.card_eq_sum_card_image f T]
  calc
    _ ≤ ∑ _ ∈ T.image f, 12 := by
      apply Finset.sum_le_sum
      intro w _
      have sub : T.filter (fun v => f v=w) ⊆ Finset.univ.image (unfoldVec w) := by
        intro v hv
        obtain ⟨hu,rfl⟩ := Finset.mem_filter.mp hv
        obtain ⟨j,hj⟩ := (l v hu).2
        exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩
      exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by decide))
    _ ≤ 12*B := by rw [Finset.sum_const,smul_eq_mul,mul_comm];exact Nat.mul_le_mul_left _ ub

end Fan.Ham

namespace Fan.Ham
open Real

lemma geometric_gain (l : ℕ) (hl : 165≤l) :
    40*128*12*2^33*11*l*21^l ≤ 27^l := by
  induction l,hl using Nat.le_induction with
  | base => decide +kernel
  | succ l hl ih =>
    have e : 40*128*12*2^33*11*(l+1)*21^l*21 ≤ 40*128*12*2^33*11*l*21^l*27 := by
      rw [mul_right_comm _ (21^l),mul_right_comm _ (21^l)]
      exact Nat.mul_le_mul_right _ (by omega)
    rw [pow_succ 21,pow_succ 27,← mul_assoc]
    exact e.trans (Nat.mul_le_mul_right _ ih)

lemma locate {n : ℕ} (hn : 729^164≤n) :
    ∃ l : ℕ, 165≤l ∧ 729^l≤729*(2*n) ∧ 2*n<729^l := by
  let l := Nat.log 729 (2*n)+1
  have h : 2*n<729^l := Nat.lt_pow_succ_log_self (by decide) _
  have g : 729^l≤729*(2*n) := by
    unfold l;rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  have e : 165≤l := by
    by_contra! b
    have := Nat.pow_le_pow_right (show 0<729 by decide) (show l≤164 by omega)
    omega
  exact ⟨l,e,g,h⟩

lemma log_lo {n : ℕ} (hn : 729^164≤n) : 60≤log (4*(n:ℝ)) := by
  have n0 : 2^120≤4*n := by omega
  have l := Real.log_le_log (show (0:ℝ)<2^120 by positivity)
    (show (2:ℝ)^120≤4*n by exact_mod_cast n0)
  have b := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
  rw [Real.log_inv] at b
  rw [log_pow] at l
  norm_num at l b
  linarith

lemma log_hi {n l : ℕ} (hn : 0<n) (hl : 165≤l) (h : 2*n<729^l) :
    log (4*(n:ℝ)) ≤ 11*l := by
  have a : 4*n ≤ 2^(10*l+1) := by
    rw [pow_succ',pow_mul]
    have := Nat.pow_le_pow_left (show 729≤2^10 by decide) l
    omega
  have e := Real.log_le_log (show (0:ℝ)<4*n by positivity)
    (show (4:ℝ)*n≤2^(10*l+1) by exact_mod_cast a)
  have b := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  rw [log_pow] at e
  push_cast at e
  have g : (165:ℝ)≤l := by exact_mod_cast hl
  nlinarith [mul_le_mul_of_nonneg_left b (by positivity : (0:ℝ)≤10*l+1)]

lemma contradict_root {n l : ℕ} (hn : 0<n) (hl : 165≤l) (h : 2*n<729^l)
    (g : 729^l≤729*(2*n)) :
    128*(12*2^33*(21:ℝ)^l)*log (4*(n:ℝ)) ≤ √(n:ℝ) := by
  have b : (27:ℝ)^l ≤ 40*√(n:ℝ) := by
    have e : ((27:ℝ)^l)^2≤(40*√(n:ℝ))^2 := by
      rw [← pow_mul,mul_comm l 2,pow_mul,mul_pow,Real.sq_sqrt (by positivity)]
      exact_mod_cast (show (27^2)^l≤40^2*n by norm_num;omega)
    exact le_of_sq_le_sq e (by positivity)
  have t : 40*128*12*2^33*11*(l:ℝ)*21^l≤27^l := by exact_mod_cast geometric_gain l hl
  refine (mul_le_mul_of_nonneg_left (log_hi hn hl h)
      (by positivity : (0:ℝ)≤128*(12*2^33*21^l))).trans ?_
  linarith only [b,t]

end Fan.Ham

namespace Fan.Ham
open A004432PrimeMass Finset Real

def Affine := ∀ (v : ℕ → ℝ) (_hv : ∀ p, 0 ≤ v p) {a b A B : ℝ}
    (_ha : exp 1 ≤ a) (_hab : a ≤ b)
    (_hN : ∀ t ∈ Set.Icc a b, ∑ k ∈ Icc 0 ⌊t⌋₊, v k ≤ A+B*t),
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (log (k:ℝ)/k)*v k ≤
      A*(log a/a)+B*(log a+(log b^2-log a^2)/2)

def Substantial := ∀ {n : ℕ} {m : ℝ} (_hn : 2^30 ≤ n) (_hfour : ¬4 ∣ n)
    (_hm : 0 ≤ m) (_hbig : 60 ≤ log (4*(n:ℝ)))
    (_hcount : ∀ {a b : ℝ}, exp 1 ≤ a → a ≤ b →
      splitInterval n ⌊a⌋₊ ⌊b⌋₊ ≤ 2*m*(log a/a)+(5*m/Real.sqrt n)*
        (log a+(log b^2-log a^2)/2)), Real.sqrt n < 128*m*log (4*(n:ℝ))

theorem from_count (ab : Affine) (main : Substantial)
    {n : ℕ} (hn : 729^164≤n) (hfour : ¬4 ∣ n)
    {B : ℝ} (hb : 0≤B)
    (cap : ∀ T : ℝ, 0<T → ∀ S : Finset ℕ, (∀ p ∈ S, Split n p) →
      (∀ p ∈ S, (p:ℝ)≤T) → (S.card:ℝ)≤B*(2+4*T/√(n:ℝ))) :
    √(n:ℝ) < 128*B*log (4*(n:ℝ)) := by
  classical
  apply main (by omega) hfour hb (log_lo hn)
  intro a b ha hab
  have hI (p : ℕ) : 0 ≤ splitIndicator n p := by unfold splitIndicator;split <;> norm_num
  apply ab (splitIndicator n) hI ha hab
  intro T hT
  have ht := (exp_pos 1).trans_le (ha.trans hT.1)
  let S := (Icc 0 ⌊T⌋₊).filter (Split n)
  have e : (∑ k ∈ Icc 0 ⌊T⌋₊, splitIndicator n k)=(S.card:ℝ) := by
    unfold splitIndicator S
    rw [← Finset.sum_filter]
    simp
  rw [e]
  refine (cap T ht S (fun p h => (mem_filter.mp h).2) ?_).trans ?_
  · intro p h
    have g := (mem_Icc.mp (mem_filter.mp h).1).2
    exact le_trans (Nat.cast_le.mpr g) (Nat.floor_le ht.le)
  · have aux : 0≤ B*T/√(n:ℝ) := by positivity
    simp only [div_eq_mul_inv] at aux ⊢
    linarith only [aux]

theorem forced_many (ab : Affine) (main : Substantial) {n : ℕ}
    (hn : 729^164≤n) (hfour : ¬4 ∣ n) (hs : Squarefree (n:ℤ))
    {v : Vec} (hv : N v=n) (gen : ∀ p, Split n p → ∃ w, N w=n ∧ Route v w p)
    {t m k : ℤ} (ht : t%3≠0) (hm : m%3=2)
    (hscale : m=k^2*n) (hk : k=1 ∨ k=2)
    (upper : ∀ l : ℕ, 4*m<((3:ℤ)^(3*l+1))^2 →
      ∀ X : Finset Vec, (∀ u ∈ X, Fr m t u) → X.card≤2^33*21^l) : False := by
  obtain ⟨l,hl,g,h⟩ := locate hn
  have c : 4*m<((3:ℤ)^(3*l+1))^2 := by
    have y : (2:ℤ)*n<729^l := by exact_mod_cast h
    rw [← pow_mul,show (3*l+1)*2=6*l+2 by omega,pow_add,pow_mul]
    rcases hk with rfl|rfl <;> norm_num at hscale ⊢ <;> omega
  apply not_lt_of_ge (contradict_root (by omega) hl h g)
  apply from_count ab main hn hfour (by positivity)
  intro T ht' S hS ub
  refine cover_routes hv (by omega) hs ht' ?_ S (fun p hp => ⟨(hS p hp).1,gen p (hS p hp)⟩) ub
  intro W hW
  have B := sphere_cap ht hm hscale (by omega) (upper l c) W hW
  rw [mul_assoc (12:ℝ)]
  exact_mod_cast B

end Fan.Ham


namespace Fan.Ham

theorem normalize {n : ℕ} (hn : n%16=10) {t : ℤ} (ht : Shift t)
    (large : 729^164 ≤ n) :
    ∃ (r : ℕ) (k : ℤ), (k=1 ∨ k=2) ∧ 6*(n:ℤ)-t^2=k^2*r ∧ (r%8=3 ∨ r%8=6) ∧
      729^164 ≤ r := by
  rcases ht with rfl|rfl|rfl
  · exact ⟨6*n-1,1,.inl rfl,by norm_num;omega,by omega,by omega⟩
  · exact ⟨3*(n/2)-1,2,.inr rfl,by norm_num;omega,by omega,by omega⟩
  · exact ⟨3*(n/2)-4,2,.inr rfl,by norm_num;omega,by omega,by omega⟩

theorem no_square {m k : ℤ} {r : ℕ} (h : m=k^2*r) (f : ¬4∣r)
    (hs : ∀ p : ℕ, p%2=1 → p≠1 → ¬(p:ℤ)^2∣m) : Squarefree (r:ℤ) := by
  intro a e
  rw [← sq] at e
  have g : (a.natAbs:ℤ)^2 ∣ (r:ℤ) := by simpa only [Int.natCast_natAbs,sq_abs] using e
  have ho : a.natAbs%2=1 := by
    by_contra l
    obtain ⟨q,hq⟩ : (2:ℤ)∣a.natAbs := by omega
    obtain ⟨w,hw⟩ := g
    rw [hq] at hw
    have d : (4:ℤ) ∣ r := ⟨q^2*w,by rw [hw];ring⟩
    exact f (by omega)
  by_cases u : a.natAbs=1
  · rcases (show a=1 ∨ a= -1 by omega) with rfl|rfl <;> simp
  · exact (hs _ ho u (by rw [h];exact dvd_mul_of_dvd_right g _)).elim

lemma norm_three (three : Three) (r : ℕ) (hr : r%8=3 ∨ r%8=6) :
    ∃ v, N v=r := by
  have h : ∀ i j : ℕ, r≠4^i*(8*j+7) := by
    rintro (_|i) j e
    · rw [pow_zero,one_mul] at e;omega
    · rw [pow_succ',mul_assoc] at e;omega
  obtain ⟨x,y,z,h⟩ := three r h
  exact ⟨⟨x,y,z⟩,by simp only [N,dot,← sq];exact_mod_cast h⟩

theorem large_norm (ab : Affine) (main : Substantial) (three : Three)
    {n : ℕ} (hn : n%16=10) {t : ℤ} (ht : Shift t)
    (large : 729^164 ≤ n)
    (hs : ∀ p : ℕ, p%2=1 → p≠1 → ¬(p:ℤ)^2∣6*(n:ℤ)-t^2)
    (src : ∀ p : ℕ, p.Prime → 2<p → ∀ a : ZMod p, a≠0 →
      ∀ v : Vec, a^2+(N v:ZMod p)=0 → ∃ w, N w=N v ∧ Route v w p)
    (upper : ∀ l : ℕ, 4*(6*(n:ℤ)-t^2)<((3:ℤ)^(3*l+1))^2 →
      ∀ X : Finset Vec, (∀ u ∈ X, Fr (6*(n:ℤ)-t^2) t u) → X.card≤2^33*21^l) :
    False := by
  obtain ⟨r,k,hk,h,hr,hb⟩ := normalize hn ht large
  have hf : ¬4∣r := by omega
  have sf := no_square h hf hs
  obtain ⟨v,hv⟩ := norm_three three r hr
  have hm : t%3≠0 ∧ (6*(n:ℤ)-t^2)%3=2 := by
    rcases ht with rfl|rfl|rfl <;> norm_num <;> omega
  refine forced_many ab main hb hf sf hv ?_ hm.1 hm.2 h hk upper
  rintro p ⟨hp,ho,a,ha,he⟩
  rw [← hv]
  exact src p hp ho a ha v (by rw [hv];simpa using he)

end Fan.Ham


theorem largeTen {n : ℕ} (hn : n%16=10) {t : ℤ} (ht : Shift t)
    (large : 729^164≤n)
    (hs : ∀ p : ℕ, p%2=1 → p≠1 → ¬(p:ℤ)^2∣6*(n:ℤ)-t^2) :
    Cone n t := by
  by_contra h
  have ht3 : t%3≠0 := by rcases ht with rfl|rfl|rfl <;> decide
  apply Fan.Ham.large_norm A004432Spacing.affine_weight_bound A004432PrimeMass.substantial
    OMAmo302465R1H1Legendre.legendre_three_squares hn ht large hs
  · intro p hp ho a ha v g
    exact Fan.Ham.split_source A004432Congruence.exists_norm_lift hp ho a ha g
  · exact Fan.Bound.count _ _ ht3 (Fan.all_bad hn ht h)

def BoundedTen := ∀ n : ℕ, n%16=10 → n<729^164 → ∀ c : ℕ, Coeff c →
  ¬Wide.Five (6*(n:ℤ)-(required c)^2) →
  ¬Fan.P11.Split (6*(n:ℤ)-(required c)^2) →
  (∀ p : ℕ, p%2=1 → p≠1 → ¬(p:ℤ)^2 ∣ 6*(n:ℤ)-(required c)^2) → Cone n (required c)

theorem partial5 (ho : OddCase) (hh : BoundedTen) : Target ∧ CubeTarget := by
  refine partial3 ho ?_
  intro n hn c hc h5 h11 hsq
  rcases lt_or_ge n (729^164) with h|h
  · exact hh n hn h c hc h5 h11 hsq
  · exact largeTen hn (by unfold required Shift;split_ifs <;> simp) h hsq

end PowerEight
end

section

namespace PowerEight

theorem tallEven {n c : ℕ} (he : n%4=2) (hn : 729^164≤n) (hc : Coeff c) :
    Good n c := by
  have three : Three := OMAmo302465R1H1Legendre.legendre_three_squares
  by_cases h : n%16=10
  · apply (shifted_iff h hc).mpr
    have ht : Shift (required c) := by unfold required Shift;split_ifs <;> simp
    by_contra bad
    apply bad
    refine largeTen h ht hn ?_
    intro p ho hp e
    exact bad (Fan.square_factor three h ht ho hp e)
  · exact Wide.largeEven three he h hc (by unfold Wide.Large;omega)

theorem tallEven_cubes {n : ℕ} {c : ℤ} (he : n%4=2) (hn : 729^164≤n)
    (hc : c ∈ ({1,2,4} : Finset ℤ)) :
    ∃ x y z w : ℕ, y ≤ z ∧ n = x^2 + y^2 + z^2 + w^2 ∧
      ∃ m : ℕ, c * (2 * (x:ℤ) + y - z) = (m:ℤ)^3 := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hc
  obtain ⟨x,y,z,w,le,h,g⟩ := tallEven he hn (c:=c.toNat) (by unfold Coeff;omega)
  rw [Int.toNat_of_nonneg (by omega : 0≤c)] at g
  refine ⟨x,y,z,w,le,h.symm,?_⟩
  rcases g with g|⟨j,e⟩
  · exact ⟨0,by simpa using g⟩
  · refine ⟨2^j,?_⟩
    rw [e];push_cast;rw [← pow_mul,mul_comm,pow_mul];rfl

#print axioms tallEven
#print axioms tallEven_cubes
#print axioms partial5
end PowerEight
end
