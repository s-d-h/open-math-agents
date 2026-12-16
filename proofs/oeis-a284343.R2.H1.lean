import OMAReductions.R_oeis_a284343_R2

-- Credit: @s-d-h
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
namespace PowerEight
lemma sq_four (a:ℤ): a^2%4=a%2:= by
  have eq: a^2%4=(a%4)^2%4:= by rw [sq,sq,Int.mul_emod]
  rw [eq,show a%2=a%4%2 by omega]
  have m:= Int.emod_nonneg a (show (4:ℤ)≠0 by decide)
  have k:= Int.emod_lt_of_pos a (show (0:ℤ)<4 by decide)
  interval_cases a%4 <;> decide
lemma sq_three (a:ℤ): a%3=0 ∧ a^2%3=0 ∨ a%3≠0 ∧ a^2%3=1:= by
  rw [sq,Int.mul_emod a a 3]
  have m:= Int.emod_nonneg a (show (3:ℤ)≠0 by decide)
  have k:= Int.emod_lt_of_pos a (show (0:ℤ)<3 by decide)
  interval_cases a%3 <;> decide
end PowerEight
namespace PowerEight
def Three:= ∀ n:ℕ, (∀ i j:ℕ, n ≠ 4 ^ i * (8 * j + 7)) →
  (∃ x y z:ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n)
namespace Eleven

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/292104
-- Adapted the odd prime diagonal lemma from the proof of A282091.
theorem iPrime {p:ℕ} (hp: p.Prime): Prime (p:ℤ) :=
  Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
def diag (a b c d:ℤ):= a^2+b^2-c^2-d^2
theorem qpick {p:ℕ} (hp: p.Prime) (ho: p ≠ 2) :
    ∃ a b c d:ℤ, a^2+b^2+c^2+d^2 = p ∧ ¬ (p:ℤ) ∣ diag a b c d:= by
  obtain ⟨a,b,c,d,h1⟩:= Nat.sum_four_squares p
  have h0: ∃ a b c d:ℤ, a^2+b^2+c^2+d^2 = p :=
    ⟨a,b,c,d,by exact_mod_cast h1⟩
  obtain ⟨w,x,y,z,h⟩:= h0
  by_contra! he
  have hi: (p:ℤ) ∣ w^2+x^2+y^2+z^2:= by rw [h]
  have e1:= he w x y z h
  have e2:= he w y x z (by linarith only [h])
  have e3:= he w z x y (by linarith only [h])
  unfold diag at e1 e2 e3
  have n2: ¬ (p:ℤ) ∣ 2:= by
    intro e
    have ep: p ∣ 2:= by exact_mod_cast e
    have:= Nat.le_of_dvd (by decide: 0 < 2) ep
    have:= hp.two_le
    omega
  have div (r:ℤ) (hr: (p:ℤ) ∣ 2*(2*r^2)): (p:ℤ)^2 ∣ r^2:= by
    have e:= ((iPrime hp).dvd_or_dvd hr).resolve_left n2
    exact pow_dvd_pow_of_dvd ((iPrime hp).dvd_of_dvd_pow (((iPrime hp).dvd_or_dvd e).resolve_left n2)) 2
  have hw: (p:ℤ)^2 ∣ w^2:= by
    apply div
    rw [show 2*(2*w^2) = (w^2+x^2+y^2+z^2)+(w^2+x^2-y^2-z^2)+(w^2+y^2-x^2-z^2)+(w^2+z^2-x^2-y^2) by ring]
    exact dvd_add (dvd_add (dvd_add hi e1) e2) e3
  have hx: (p:ℤ)^2 ∣ x^2:= by
    apply div
    rw [show 2*(2*x^2) = (w^2+x^2+y^2+z^2)+(w^2+x^2-y^2-z^2)-(w^2+y^2-x^2-z^2)-(w^2+z^2-x^2-y^2) by ring]
    exact dvd_sub (dvd_sub (dvd_add hi e1) e2) e3
  have hy: (p:ℤ)^2 ∣ y^2:= by
    apply div
    rw [show 2*(2*y^2) = (w^2+x^2+y^2+z^2)-(w^2+x^2-y^2-z^2)+(w^2+y^2-x^2-z^2)-(w^2+z^2-x^2-y^2) by ring]
    exact dvd_sub (dvd_add (dvd_sub hi e1) e2) e3
  have hz: (p:ℤ)^2 ∣ z^2:= by
    apply div
    rw [show 2*(2*z^2) = (w^2+x^2+y^2+z^2)-(w^2+x^2-y^2-z^2)-(w^2+y^2-x^2-z^2)+(w^2+z^2-x^2-y^2) by ring]
    exact dvd_add (dvd_sub (dvd_sub hi e1) e2) e3
  have e:= dvd_add (dvd_add (dvd_add hw hx) hy) hz
  rw [h] at e
  have ep: p^2 ∣ p:= by exact_mod_cast e
  have:= Nat.le_of_dvd hp.pos ep
  nlinarith [hp.two_le]
end Eleven
namespace Fan

structure Vec where
  x:ℤ
  y:ℤ
  z:ℤ
  deriving DecidableEq
def dot (r v: Vec):= r.x*v.x+r.y*v.y+r.z*v.z
def sm (s:ℤ) (v: Vec): Vec:= ⟨s*v.x,s*v.y,s*v.z⟩
def add (v w: Vec): Vec:= ⟨v.x+w.x,v.y+w.y,v.z+w.z⟩
def sub (v w: Vec): Vec:= ⟨v.x-w.x,v.y-w.y,v.z-w.z⟩
def neg (v: Vec):= sm (-1) v

structure Mat where
  a: Vec
  b: Vec
  c: Vec
  deriving DecidableEq
def act (R: Mat) (v: Vec): Vec:= ⟨dot R.a v,dot R.b v,dot R.c v⟩
def lin (r: Vec) (R: Mat):= add (add (sm r.x R.a) (sm r.y R.b)) (sm r.z R.c)
def comp (R S: Mat): Mat:= ⟨lin R.a S, lin R.b S, lin R.c S⟩
def N (v: Vec):= dot v v
def Dvd (p:ℤ) (v: Vec):= p ∣ v.x ∧ p ∣ v.y ∧ p ∣ v.z

instance (p:ℤ) (v: Vec): Decidable (Dvd p v):= by unfold Dvd; infer_instance
def Along (p:ℤ) (v z: Vec):= ∃ k:ℤ, Dvd p (sub v (sm k z))
lemma dot_right (r v: Vec) (k:ℤ): dot r (sm k v)=k*dot r v:= by
  unfold dot sm;dsimp;ring
lemma act_sm (R: Mat) (v: Vec) (k:ℤ): act R (sm k v)=sm k (act R v):= by
  simp only [act,dot_right]
  rfl
lemma dvd_act {p:ℤ} {v: Vec} (R: Mat) (h: Dvd p v): Dvd p (act R v):= by
  have aux (r: Vec): p ∣ dot r v :=
    dvd_add (dvd_add (dvd_mul_of_dvd_right h.1 _) (dvd_mul_of_dvd_right h.2.1 _))
      (dvd_mul_of_dvd_right h.2.2 _)
  exact ⟨aux _,aux _,aux _⟩
def quat (a b c d:ℤ): Mat :=
  ⟨⟨a^2+b^2-c^2-d^2,2*(b*c-a*d),2*(b*d+a*c)⟩,
   ⟨2*(b*c+a*d),a^2+c^2-b^2-d^2,2*(c*d-a*b)⟩,
   ⟨2*(b*d-a*c),2*(c*d+a*b),a^2+d^2-b^2-c^2⟩⟩
namespace Bound
lemma mul_witness {p:ℤ} {v: Vec} (h: Dvd p v): ∃ w, v=sm p w:= by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩:= h
  exact ⟨⟨x,y,z⟩,by cases v;simp only [sm,Vec.mk.injEq];exact ⟨hx,hy,hz⟩⟩
end Bound
end Fan
namespace Fan.Lane
def Clean (v: Vec): Prop:= ∀ p:ℕ, p.Prime → ¬Dvd p v
lemma no_large {x:ℤ} {v: Vec} (c: Clean v)
    (hx: x ∣ v.x) (hy: x ∣ v.y) (hz: x ∣ v.z): x^2 ≤ 1:= by
  by_cases g: x.natAbs=1
  · have h: x=1 ∨ x= -1:= by omega
    rcases h with rfl|rfl <;> decide
  obtain ⟨p,hp,h⟩:= Nat.exists_prime_and_dvd g
  have d: (p:ℤ) ∣ x:= by
    rw [← Int.natAbs_dvd_natAbs]
    simpa using h
  exact (c p hp ⟨d.trans hx,d.trans hy,d.trans hz⟩).elim
end Fan.Lane
namespace Fan.Lane
lemma clean_move {p:ℕ} {S R: Mat} (hp: p.Prime)
    (he: ∀ w, act S (act R w)=sm ((p:ℤ)^2) w)
    {v: Vec} (hv: Clean v) (hx: ¬ (p:ℤ) ∣ (act R v).x) :
    Clean (act R v):= by
  intro q hq h
  by_cases hg: q=p
  · subst q;exact hx h.1
  have h1:= dvd_act S h
  rw [he] at h1
  have t: ¬ (q:ℤ) ∣ (p:ℤ)^2:= by
    intro d
    have j: q∣p:= by exact_mod_cast (Eleven.iPrime hq).dvd_of_dvd_pow d
    exact hg ((Nat.prime_dvd_prime_iff_eq hq hp).mp j)
  have g {x:ℤ} (a: (q:ℤ)∣(p:ℤ)^2*x): (q:ℤ)∣x :=
    ((Eleven.iPrime hq).dvd_or_dvd a).resolve_left t
  exact hv q hq ⟨g h1.1,g h1.2.1,g h1.2.2⟩
lemma orient_x {p:ℕ} (hp: p.Prime) {v: Vec} (hv: Clean v) :
    ∃ w, Clean w ∧ N w=N v ∧ ¬(p:ℤ) ∣ w.x:= by
  by_cases h: (p:ℤ) ∣ v.x
  · by_cases g: (p:ℤ) ∣ v.y
    · exact ⟨⟨v.z,v.x,v.y⟩,fun q hq e => hv q hq ⟨e.2.1,e.2.2,e.1⟩,
        by simp only [N,dot];ring,fun i => hv p hp ⟨h,g,i⟩⟩
    exact ⟨⟨v.y,v.z,v.x⟩,fun q hq e => hv q hq ⟨e.2.2,e.1,e.2.1⟩,
      by simp only [N,dot];ring,g⟩
  exact ⟨v,hv,rfl,h⟩
theorem raise_prime {p:ℕ} (hp: p.Prime) (ho: p ≠ 2) {v: Vec} (hv: Clean v) :
    ∃ w, Clean w ∧ N w=(p:ℤ)^2*N v:= by
  obtain ⟨z,hz,hn,hx⟩:= orient_x hp hv
  obtain ⟨a,b,c,d,eq,nd⟩:= Eleven.qpick hp ho
  let R:= quat a b c d
  have he (w: Vec): act (quat a (-b) (-c) (-d)) (act R w)=sm ((p:ℤ)^2) w:= by
    rw [← eq]
    simp only [R,quat,sm,act,dot]
    congr 1 <;> ring
  have mag (w: Vec): N (act R w)=(p:ℤ)^2*N w:= by
    rw [← eq]
    simp only [R,quat,N,dot,act]
    ring
  by_cases h: (p:ℤ) ∣ (act R z).x
  · let u: Vec:= ⟨-z.x,z.y,z.z⟩
    have nu: N u=N z:= by simp [u,N,dot]
    have hu: Clean u:= fun q hq e => hz q hq ⟨by simpa [u] using e.1,e.2⟩
    refine ⟨act R u,clean_move hp he hu ?_,by rw [mag,nu,hn]⟩
    intro g
    have k: (p:ℤ) ∣ 2*(Eleven.diag a b c d*z.x):= by
      rw [show 2*(Eleven.diag a b c d*z.x)=(act R z).x-(act R u).x by
        simp only [act,R,u,dot,quat,Eleven.diag];ring]
      exact dvd_sub h g
    have j:= Eleven.iPrime hp
    have l:= (j.dvd_or_dvd k).resolve_right (fun q => hx ((j.dvd_or_dvd q).resolve_left nd))
    have o:= Nat.le_of_dvd (by decide: 0<2) (show p ∣ 2 by exact_mod_cast l)
    have:= hp.two_le
    omega
  exact ⟨act R z,clean_move hp he hz h,by rw [mag,hn]⟩
end Fan.Lane
namespace Fan.Lane
theorem primitive (three: Three) {n:ℕ} (hn: n%4=1 ∨ n%4=2 ∨ n%8=3) :
    ∃ v, Clean v ∧ N v=(n:ℤ):= by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have leg (i j:ℕ): n ≠ 4^i*(8*j+7):= by
      cases i with
      | zero => simp;omega
      | succ i => rw [pow_succ',mul_assoc]; omega
    obtain ⟨a,b,c,g⟩:= three n leg
    let v: Vec:= ⟨a,b,c⟩
    have h: N v=n:= by simp only [N,dot,v,← sq];exact_mod_cast g
    by_cases cv: Clean v
    · exact ⟨v,cv,h⟩
    unfold Clean at cv
    push Not at cv
    obtain ⟨p,hp,⟨x,e⟩,⟨y,f⟩,⟨z,j⟩⟩:= cv
    have d: (p:ℤ)^2 ∣ n:= by
      refine ⟨x^2+y^2+z^2,?_⟩
      rw [← h]
      simp only [N,dot,e,f,j]
      ring
    obtain ⟨m,eq⟩:= (show p^2 ∣ n by exact_mod_cast d)
    have b0: p≠2:= by rintro rfl;norm_num at eq;omega
    have b1: p%2=1:= hp.eq_two_or_odd.resolve_left b0
    have b2: p^2%4=1:= by
      have u: p^2%4=(p%4)^2%4:= by rw [sq,sq,Nat.mul_mod]
      rw [u]
      have t: p%4=1 ∨ p%4=3:= by omega
      rcases t with t|t <;> rw [t] <;> decide
    have s: n%4=m%4:= by rw [eq,Nat.mul_mod,b2,one_mul,Nat.mod_mod]
    have t: p^2%8=1:= by
      rw [sq,Nat.mul_mod]
      rcases (by omega: p%8=1 ∨ p%8=3 ∨ p%8=5 ∨ p%8=7) with h|h|h|h <;> rw [h] <;> decide
    have e8: n%8=m%8:= by rw [eq,Nat.mul_mod,t,one_mul,Nat.mod_mod]
    have m0: 0 < m:= by omega
    have lt: m<n:= by
      rw [eq]
      exact lt_mul_of_one_lt_left m0 (one_lt_pow₀ hp.one_lt (by decide))
    obtain ⟨w,hw,mw⟩:= ih m lt (by omega)
    obtain ⟨u,hu,nu⟩:= raise_prime hp b0 hw
    exact ⟨u,hu,by rw [nu,mw,eq];push_cast;rfl⟩

end Fan.Lane
namespace Fan.Ham
lemma clean_dvd {n a:ℤ} {v: Vec} (hs: Lane.Clean v) (hp: 0<N v)
    (hx: n∣a*v.x) (hy: n∣a*v.y) (hz: n∣a*v.z): n∣a:= by
  have all {x y:ℤ} (h: n∣a*x) (e: n∣a*y): n∣a*↑(Int.gcd x y):= by
    rw [Int.gcd_eq_gcd_ab,mul_add,← mul_assoc,← mul_assoc]
    exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left e _)
  let d:= Int.gcd v.x v.y
  let g:= Int.gcd (d:ℤ) v.z
  have gd: (g:ℤ) ∣ (d:ℤ):= Int.gcd_dvd_left _ _
  have gx:= gd.trans (Int.gcd_dvd_left v.x v.y)
  have gy:= gd.trans (Int.gcd_dvd_right v.x v.y)
  have gz: (g:ℤ) ∣ v.z:= Int.gcd_dvd_right _ _
  have hh:= Lane.no_large hs gx gy gz
  have h0: (g:ℤ)≠0:= by
    intro e
    rw [e,zero_dvd_iff] at gx gy gz
    simp [N,dot,gx,gy,gz] at hp
  have eq: (g:ℤ)=1:= by nlinarith only [hh,show (1:ℤ)≤g by omega]
  have b: n∣a*↑g:= all (all hx hy) hz
  rwa [eq,mul_one] at b
end Fan.Ham
namespace Fan.Beam
lemma dlin (M: Mat) (a v: Vec): dot (lin a M) v=dot a (act M v):= by
  simp only [dot,act,add,sm,lin];ring
end Fan.Beam
end PowerEight
namespace PowerEight.Fan
lemma act_comp (R S : Mat) (v : Vec) : act (comp R S) v=act R (act S v) := by
  simp only [act,comp,Beam.dlin]
lemma act_sub (R : Mat) (v w : Vec) : act R (sub v w)=sub (act R v) (act R w) := by
  simp only [act,sub,dot]
  congr 1 <;> ring
end PowerEight.Fan
namespace PowerEight.Fan.Lane
def form (v : Vec) : ℤ := 2*v.x^2+3*v.y^2+6*v.z^2

def rot (i : ℕ) : Mat :=
  if i=0 then ⟨⟨3,0,0⟩,⟨0,1,-4⟩,⟨0,2,1⟩⟩ else
  if i=1 then ⟨⟨0,3,-3⟩,⟨2,1,2⟩,⟨1,-1,-2⟩⟩ else
    ⟨⟨0,-3,3⟩,⟨2,-1,-2⟩,⟨1,1,2⟩⟩

def r5 : ℕ → Mat
 | 0 => ⟨⟨5,0,0⟩,⟨0,5,0⟩,⟨0,0,5⟩⟩
 | 1 => ⟨⟨-1,6,0⟩,⟨4,1,0⟩,⟨0,0,-5⟩⟩
 | 2 => ⟨⟨-1,-6,0⟩,⟨4,-1,0⟩,⟨0,0,5⟩⟩
 | 3 => ⟨⟨-4,3,3⟩,⟨2,1,6⟩,⟨1,3,-2⟩⟩
 | 4 => ⟨⟨-4,3,-3⟩,⟨2,1,-6⟩,⟨-1,-3,-2⟩⟩
 | 5 => ⟨⟨-4,-3,3⟩,⟨2,-1,6⟩,⟨-1,3,2⟩⟩
 | _ => ⟨⟨-4,-3,-3⟩,⟨2,-1,-6⟩,⟨1,-3,2⟩⟩

theorem rot_form (i : Fin 3) (v : Vec) : form (act (rot i.val) v)=9*form v := by
  fin_cases i <;> simp [form,rot,act,dot] <;> ring

theorem r5_form (i : Fin 7) (v : Vec) : form (act (r5 i.val) v)=25*form v := by
  fin_cases i <;> simp [form,r5,act,dot] <;> ring
def back3 (i : ℕ) : Mat :=
  if i=0 then ⟨⟨3,0,0⟩,⟨0,1,4⟩,⟨0,-2,1⟩⟩ else
  if i=1 then ⟨⟨0,3,3⟩,⟨2,1,-2⟩,⟨-1,1,-2⟩⟩ else
    ⟨⟨0,3,3⟩,⟨-2,-1,2⟩,⟨1,-1,2⟩⟩

theorem back_rot (i : Fin 3) (v : Vec) :
    act (back3 i.val) (act (rot i.val) v)=sm 9 v := by
  fin_cases i <;> simp [act,dot,sm,rot,back3] <;> split_ands <;> ring

lemma route {v : Vec} (hx : v.x%3≠0) :
    ∃ (i : Fin 3) (w : Vec), act (rot i.val) v=sm 3 w ∧ w.x%3=v.x%3 := by
  let f (x : Vec) : Vec := ⟨x.x/3,x.y/3,x.z/3⟩
  have r : (v.y-v.z)%3=0 ∨ (v.y-v.z)%3=v.x%3 ∨ (-v.y+v.z)%3=v.x%3 := by omega
  rcases r with e|e|e
  · refine ⟨0,f (act (rot 0) v),?_⟩
    simp [act,dot,sm,rot,f];omega
  · refine ⟨1,f (act (rot 1) v),?_⟩
    simp [act,dot,sm,rot,f];omega
  · refine ⟨2,f (act (rot 2) v),?_⟩
    simp [act,dot,sm,rot,f];omega

lemma step_clean {v w : Vec} {i : Fin 3} (hx : w.x%3≠0) (hc : Clean v)
    (h : act (rot i.val) v=sm 3 w) : Clean w := by
  intro p hp hg
  have h3 : ¬(p:ℤ)∣3 := by
    intro d
    have : p=3 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp
      (by exact_mod_cast d)
    subst p
    exact hx (Int.emod_eq_zero_of_dvd hg.1)
  have hd : Dvd (p:ℤ) (sm 3 w) :=
    ⟨dvd_mul_of_dvd_right hg.1 _,dvd_mul_of_dvd_right hg.2.1 _,dvd_mul_of_dvd_right hg.2.2 _⟩
  rw [← h] at hd
  have g := dvd_act (back3 i.val) hd
  rw [back_rot] at g
  have good {x : ℤ} (h : (p:ℤ)∣9*x) : (p:ℤ)∣x :=
    ((Eleven.iPrime hp).dvd_or_dvd h).resolve_left (fun d =>
      h3 ((Eleven.iPrime hp).dvd_of_dvd_pow (show (p:ℤ)∣(3:ℤ)^2 from d)))
  exact hc p hp ⟨good g.1,good g.2.1,good g.2.2⟩
namespace Tilt
def inn (a v : Vec) := 2*a.x*v.x+3*a.y*v.y+6*a.z*v.z
def cr (a b : Vec) : Vec := ⟨a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x⟩
abbrev Plane := Vec × ℤ
def det (a b c : Plane) := dot a.1 (cr b.1 c.1)
def pt (a b c : Plane) :=
  add (add (sm a.2 (cr b.1 c.1)) (sm b.2 (cr c.1 a.1))) (sm c.2 (cr a.1 b.1))
def excess (a : Plane) (v : Vec) (t : ℤ) := dot a.1 v - t*a.2
def near (a b c : Plane) : Bool :=
  let d := det a b c
  decide (0<d) && decide (form (pt a b c) ≤ 14400*d^2)
def test (a b c d : Plane) : Bool :=
  let i := det b c d
  let j := det c a d
  let k := det a b d
  let l := det b a c
  decide (0 < i) && decide (0≤j) && decide (0≤k) && decide (0≤l) &&
    (decide (0 ≤ a.2*i+b.2*j+c.2*k+d.2*l) ||
      (near b c d && near c a d && near a b d && near b a c))
theorem projected {a b c : Plane} {t : ℤ} {v : Vec} (h : 14400*t^2<form v)
    (n : near a b c) :
    t * inn (pt a b c) v < det a b c * form v := by
  simp only [near,Bool.and_eq_true,decide_eq_true_eq] at n
  set d := det a b c
  set u := pt a b c
  have e : form (sub (sm d v) (sm t u)) =
      d^2*form v + t^2*form u - 2*d*t*inn u v := by
    simp only [form,sub,sm,inn];ring
  have z : 0 ≤ form (sub (sm d v) (sm t u)) := by unfold form;positivity
  have x := mul_lt_mul_of_pos_left h (sq_pos_of_pos n.1)
  have y := mul_le_mul_of_nonneg_left n.2 (sq_nonneg t)
  apply lt_of_mul_lt_mul_left _ n.1.le
  linarith only [e,x,y,z]
theorem lap (a b c d : Plane) (v : Vec) (t : ℤ) :
    excess a v t * det b c d + excess b v t * det c a d +
    excess c v t * det a b d + excess d v t * det b a c =
    -t*(a.2*det b c d+b.2*det c a d+c.2*det a b d+d.2*det b a c) := by
  simp only [excess,det,dot,cr];ring
def gap (v : Vec) (t : ℤ) (a b c : Plane) :=
  det a b c * form v - t * inn (pt a b c) v
def pair (v : Vec) (a b : Plane) := inn (cr a.1 b.1) v
lemma switch (v : Vec) (a b : Plane) : pair v b a = -pair v a b := by
  simp only [pair,inn,cr];ring
lemma expand (v : Vec) (t : ℤ) (a b c : Plane) :
    gap v t a b c = excess a v t * pair v b c + excess b v t * pair v c a +
      excess c v t * pair v a b := by
  simp only [gap,det,dot,form,inn,pt,add,sm,cr,excess,pair];ring
lemma cancel (a b c d : Plane) (v : Vec) (t : ℤ) :
    excess a v t*gap v t b c d+excess b v t*gap v t c a d+
    excess c v t*gap v t a b d+excess d v t*gap v t b a c=0 := by
  simp only [expand]
  rw [switch v b d,switch v a d,switch v a c,switch v b c,switch v a b,switch v c d]
  ring
theorem invalid {v : Vec} {t : ℤ} {a b c d : Plane} (ht : 0<t) (h : 14400*t^2<form v)
    (ha : 0<excess a v t) (hb : 0<excess b v t)
    (hc : 0<excess c v t) (hd : 0<excess d v t)
    (u : test a b c d) : False := by
  simp only [test,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at u
  obtain ⟨⟨⟨⟨i,j⟩,k⟩,l⟩,e|⟨⟨⟨e,f⟩,g⟩,r⟩⟩ := u
  · have z := add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos ha i)
        (mul_nonneg hb.le j)) (mul_nonneg hc.le k)) (mul_nonneg hd.le l)
    rw [lap] at z
    exact z.not_ge (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) e)
  · have pos {x y z : Plane} (g : near x y z) : 0<gap v t x y z :=
      sub_pos.mpr (projected h g)
    exact (add_pos (add_pos (add_pos (mul_pos ha (pos e)) (mul_pos hb (pos f)))
      (mul_pos hc (pos g))) (mul_pos hd (pos r))).ne' (cancel a b c d v t)
def S : Mat := ⟨⟨1,0,0⟩,⟨0,-1,0⟩,⟨0,0,-1⟩⟩
def U : Mat := ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,-1⟩⟩
def flip (x : Mat) : Mat := ⟨x.a,neg x.b,neg x.c⟩
def X (d : ℕ) := if d=2 then flip (rot d) else rot d
def Y (i : ℕ) := if i=1 ∨ 4 ≤ i then flip (r5 (i+1)) else r5 (i+1)
def salt (d i : ℕ) := (0x249a80cc22acd804b440a2e >>> (5*(d*6+i))) % 32
def across (d i : ℕ) := salt d i % 4
def down (d i : ℕ) := salt d i / 4
def xm (d : ℕ) := if d=0 then 0 else 3-d
def ym (i : ℕ) := (0x234501 >>> (4*i))%16
def yt (i : ℕ) := (0x452310 >>> (4*i))%16
def row : ℕ → ℕ → ℕ → ℕ
 | 0,_,_ => 0
 | w+1,d,b => down d (b%6)+6*row w (across d (b%6)) (b/6)
def col : ℕ → ℕ → ℕ → ℕ
 | 0,_,_ => 0
 | h+1,i,a => across (a%3) i+3*col h (down (a%3) i) (a/3)
def vy : ℕ → ℕ → Vec → Vec
 | 0,_,r => r
 | j+1,b,r => lin (vy j (b/6) r) (Y (b%6))
def vx (w : ℕ) : ℕ → ℕ → ℕ → ℕ → Vec → Vec
 | 0,j,_,b,r => vy j b r
 | i+1,j,a,b,r => lin (vx w i j (a/3) (row w (a%3) b) r) (X (a%3))
def wall (w a b m e : ℕ) : Plane :=
 let j := e/2%(w+1)
 let i := e/2/(w+1)
 let D : ℤ := 3^i*5^j
 if (m >>> (e/2))%2 = 0 then (vx w i j a b ⟨-2,0,0⟩,-D)
 else (vx w i j a b ⟨2,if e%2=0 then -3 else 3,0⟩,D)
def ruleG (h w a b m k : ℕ) : Bool :=
 let atP := fun x => wall w a b m (x%128)
 let ok := fun z : ℕ => Nat.blt (z%128/2) ((h+1)*(w+1))
 ok k && ok (k>>>7) && ok (k>>>14) && ok (k>>>21) &&
 test (atP k) (atP (k>>>7)) (atP (k>>>14)) (atP (k>>>21))
def diag (p : ℤ) : Mat := ⟨⟨p,0,0⟩,⟨0,p,0⟩,⟨0,0,p⟩⟩
def split5 (n : ℤ) := n%5=1 ∨ n%5=4
instance (n : ℤ) : Decidable (split5 n) := by unfold split5;infer_instance
theorem squares : ∀ d : Fin 3, ∀ i : Fin 6,
    across d i < 3 ∧ down d i < 6 ∧
    comp (Y (down d i)) (X d) = comp (X (across d i)) (Y i) ∧
    ∀ j : Fin 6, i≠j → down d i≠down d j := by decide +kernel

theorem relations : ∀ i : Fin 6, comp (Y i) (Y i) = diag 25 ∧
    ym i < 6 ∧ yt i < 6 ∧
    comp (Y (ym i)) S = comp S (Y i) ∧ comp (Y (yt i)) U = comp U (Y i) ∧
    ∀ j : Fin 6, i≠j → ym i≠ym j ∧ yt i≠yt j := by decide +kernel

theorem horiz : ∀ d : Fin 3, xm d < 3 ∧
    comp (X (xm d)) S = comp S (X d) ∧
    comp (X d) (comp U (X d)) = comp (diag 9) U := by decide +kernel

variable {n t : ℤ} {i j d : ℕ} {v w u : Vec}
def can (i : ℕ) (v : Vec) := i<6 ∧ Dvd 5 (act (Y i) v)
instance (i : ℕ) (v : Vec) : Decidable (can i v) := by unfold can;infer_instance
def double (v : Vec) := ∃ i j : Fin 6, i.val<j.val ∧
  ∀ k : Fin 6, can k.val v ↔ k=i ∨ k=j
instance (v : Vec) : Decidable (double v) := by unfold double;infer_instance
theorem pairTest : ∀ x y z : Fin 5,
    let v : Vec := ⟨x.val,y.val,z.val⟩
    split5 (form v) → double v := by decide +kernel
lemma both (h : split5 (form v)) : double v := by
  let u : Vec := ⟨v.x%5,v.y%5,v.z%5⟩
  have e : form u%5=form v%5 := by simp [form,u,Int.add_emod,Int.mul_emod,sq]
  have f : split5 (form u) := by unfold split5 at *;rwa [e]
  have g := pairTest ⟨(v.x%5).toNat,by omega⟩ ⟨(v.y%5).toNat,by omega⟩
    ⟨(v.z%5).toNat,by omega⟩
  simp only [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (5:ℤ)≠0))] at g
  obtain ⟨a,b,p,q⟩ := g f
  refine ⟨a,b,p,fun k => ?_⟩
  have r (l : Vec) : dot l v%5=dot l u%5 := by simp [dot,u,Int.add_emod,Int.mul_emod]
  rw [← q k]
  change can k.val v ↔ can k.val u
  simp only [can,Dvd,act,Int.dvd_iff_emod_eq_zero,r]
def hv (t : ℤ) (v : Vec) := 3 ∣ v.x+t
structure Spot (n t : ℤ) where
 v : Vec
 nrm : form v=n
 res : hv t v
structure Pin (n t : ℤ) extends Spot n t where
 i : ℕ
 ok : can i v
variable {x y z : Pin n t}
lemma Pin.eq (q : x.v=y.v) (a : x.i=y.i) : x=y := by
  rcases x with ⟨⟨_,_,_⟩,_,_⟩
  rcases y with ⟨⟨_,_,_⟩,_,_⟩
  dsimp at q a
  cases q;cases a;rfl
def H (x : Pin n t) (d : ℕ) (y : Pin n t) :=
  d<3 ∧ act (X d) x.v=sm 3 y.v ∧ y.i=down d x.i
def V (x y : Pin n t) := act (Y x.i) x.v=sm 5 y.v ∧ x.i≠y.i
lemma firstH (f : H x d y) (g : H x j z) (ht : t%3≠0) : d=j ∧ y=z := by
  obtain ⟨a,b,c⟩ := f
  obtain ⟨p,q,r⟩ := g
  have e : d=j := by
    have u := x.res;have v := y.res;have w := z.res
    unfold hv at *
    interval_cases d <;> interval_cases j <;>
      simp [act,X,rot,flip,neg,sm,dot] at b q <;> omega
  subst j
  refine ⟨rfl,Pin.eq ?_ (by rw [c,r])⟩
  have s := b.symm.trans q
  exact (show ∀ a b, sm 3 a=sm 3 b → a=b from
    by rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h;simp only [sm,Vec.mk.injEq] at *;omega) _ _ s
lemma mate (x : Pin n t) (hs : split5 n) :
    ∃ j, can j x.v ∧ x.i≠j ∧ ∀ k, can k x.v → x.i≠k → j=k := by
  obtain ⟨a,b,i,e⟩ := both (v:=x.v) (by rw [x.nrm];exact hs)
  have f (k : ℕ) : can k x.v ↔ k=a.val ∨ k=b.val := by
    by_cases r : k<6
    · simpa only [Fin.ext_iff] using e ⟨k,r⟩
    unfold can;omega
  rcases (f _).mp x.ok with l|l
  · exact ⟨_,(f _).mpr (Or.inr rfl),by omega,fun k h q => by rw [f] at h;omega⟩
  exact ⟨_,(f _).mpr (Or.inl rfl),by omega,fun k h q => by rw [f] at h;omega⟩
lemma sourced (h : can i v) : ∃ w, act (Y i) v=sm 5 w := by
  obtain ⟨_,⟨a,ha⟩,⟨b,hb⟩,c,hc⟩ := h
  exact ⟨⟨a,b,c⟩,by rw [sm,← ha,← hb,← hc]⟩
lemma wants (hi : i<6) (e : act (Y i) v=sm 5 w) : can i v :=
  ⟨hi,by rw [e];exact ⟨dvd_mul_right ..,dvd_mul_right ..,dvd_mul_right ..⟩⟩
lemma dact (p : ℤ) (v : Vec) : act (diag p) v=sm p v := by simp [diag,act,dot,sm]
lemma backwards (hi : i<6) (a : act (Y i) v=sm 5 w) :
    act (Y i) w=sm 5 v := by
  have e := congrArg (fun F => act F v) (relations ⟨i,hi⟩).1
  dsimp only at e
  rw [act_comp,a,act_sm,dact] at e
  generalize act (Y i) w=u at *
  cases u;cases v;simp only [sm,Vec.mk.injEq] at e ⊢;omega
lemma firstV (f : V x y) (g : V x z) (hs : split5 n) : y=z := by
  have a : y.v=z.v := by
    have u := f.1.symm.trans g.1
    exact (show ∀ a b, sm 5 a=sm 5 b → a=b from
      by rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h;simp only [sm,Vec.mk.injEq] at *;omega) _ _ u
  obtain ⟨k,_,_,e⟩ := mate (Pin.mk y.toSpot x.i (wants x.ok.1 (backwards x.ok.1 f.1))) hs
  exact Pin.eq a ((e y.i y.ok f.2).symm.trans (e z.i (by rw [a];exact z.ok) g.2))
lemma advance (x : Pin n t) (hs : split5 n) : ∃ y, V x y := by
  obtain ⟨v,h⟩ := sourced x.ok
  have p := x.ok.1
  have k : form (act (Y x.i) x.v)=25*form x.v := by
    have g := r5_form ⟨x.i+1,Nat.succ_lt_succ p⟩ x.v
    dsimp only at g
    unfold Y
    split
    · rw [← g];simp only [form,flip,act,dot,neg,sm];ring
    exact g
  rw [h,x.nrm] at k
  have l : form v=n := by simp only [form,sm] at k ⊢;linarith
  have s : hv t v := by
    have e := x.res
    generalize x.i=d at h p
    unfold hv at *
    interval_cases d <;> norm_num [Y,r5,flip,act,sm,dot,neg] at h <;> omega
  let a : Pin n t := ⟨⟨v,l,s⟩,x.i,wants p (backwards p h)⟩
  obtain ⟨j,q,u,_⟩ := mate a hs
  exact ⟨⟨a.toSpot,j,q⟩,h,u⟩
lemma box (f : act (X d) v=sm 3 w) (g : act (Y i) v=sm 5 u)
    (p : d<3) (q : i<6) :
    ∃ z, act (Y (down d i)) w=sm 5 z ∧ act (X (across d i)) u=sm 3 z := by
  have e := congrArg (fun A => act A v) (squares ⟨d,p⟩ ⟨i,q⟩).2.2.1
  dsimp only at e
  rw [act_comp,act_comp,f,g,act_sm,act_sm] at e
  generalize act (Y (down d i)) w=a at *
  generalize act (X (across d i)) u=b at *
  refine ⟨⟨a.x/5,a.y/5,a.z/5⟩,?_⟩
  cases a;cases b;simp only [sm,Vec.mk.injEq] at e ⊢;omega
lemma nextH (x : Pin n t) (ht : t%3≠0) : ∃ d y, H x d y := by
  have a := x.res
  unfold hv at a
  obtain ⟨d,w,e,q⟩ := route (v:=x.v) (by omega)
  have l := rot_form d x.v
  rw [e,x.nrm] at l
  have r : form w=n := by simp only [form,sm] at l ⊢;linarith
  obtain ⟨y,g,h,k⟩ : ∃ y, act (X d.val) x.v=sm 3 y ∧ form y=n ∧ hv t y := by
    unfold X
    split
    · refine ⟨act S w,?_,?_,?_⟩
      · rw [show act (flip (rot d.val)) x.v=act S (act (rot d.val) x.v) from
          by simp only [act,S,flip,dot,neg,sm,Vec.mk.injEq];split_ands <;> ring,e,act_sm]
      · simpa [act,S,form,dot] using r
      · simp [act,S,hv,dot];omega
    exact ⟨w,e,r,by unfold hv;omega⟩
  obtain ⟨u,p⟩ := sourced x.ok
  obtain ⟨z,f,_⟩ := box g p d.isLt x.ok.1
  exact ⟨d,⟨⟨y,h,k⟩,down d.val x.i,wants (squares d ⟨_,x.ok.1⟩).2.1 f⟩,d.isLt,g,rfl⟩
lemma meet {a b : Pin n t} (f : H x d y) (l : V x z) (r : V y a)
    (p : H z j b) (hs : split5 n) (ht : t%3≠0) : j=across d x.i ∧ a=b := by
  obtain ⟨v,e,g⟩ := box f.2.1 l.1 f.1 x.ok.1
  have q := r.1
  rw [f.2.2,e] at q
  have eq : v=a.v := by
    exact (show ∀ a b, sm 5 a=sm 5 b → a=b from
      by rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h;simp only [sm,Vec.mk.injEq] at *;omega) _ _ q
  rw [eq] at g
  obtain ⟨u,h⟩ := sourced z.ok
  have k := (squares ⟨d,f.1⟩ ⟨x.i,x.ok.1⟩).1
  obtain ⟨w,q,_⟩ := box g h k z.ok.1
  have n1 : y.i≠down (across d x.i) z.i := by
    rw [f.2.2]
    have r1 := y.ok
    have l1 := x.ok.1
    have l2 := z.ok.1
    have ij := l.2
    generalize x.i=i at l1 ij ⊢
    generalize z.i=m at l2 ij ⊢
    exact (show ∀ d : Fin 3, ∀ i m : Fin 6, i≠m →
       down d i ≠ down (across d i) m from by decide +kernel)
         ⟨d,f.1⟩ ⟨i,l1⟩ ⟨m,l2⟩ (by simpa [Fin.ext_iff] using ij)
  have c := wants (squares ⟨_,k⟩ ⟨_,z.ok.1⟩).2.1 q
  have eq2 : a.i=down (across d x.i) z.i := by
    obtain ⟨k,_,_,z⟩ := mate (Pin.mk a.toSpot y.i
      (wants y.ok.1 (backwards y.ok.1 r.1))) hs
    exact (z _ a.ok r.2).symm.trans (z _ c n1)
  obtain ⟨s,m⟩ := firstH p (show H z (across d x.i) a from ⟨k,g,eq2⟩) ht
  exact ⟨s,m.symm⟩
structure Web (n t : ℤ) where
  ht : t%3≠0
  hs : split5 n
  d : Pin n t → ℕ
  F : Pin n t → Pin n t
  G : Pin n t → Pin n t
  A : Pin n t → Pin n t
  B : Pin n t → Pin n t
  C : Pin n t → Pin n t
  ha : ∀ x, H x (d x) (F x)
  va : ∀ x, V x (G x)
  sa : ∀ x, (A x).v=act S x.v ∧ (A x).i=ym x.i
  sb : ∀ x, (B x).v=act U x.v ∧ (B x).i=yt x.i
  sc : ∀ x, (C x).v=x.v ∧ (C x).i≠x.i
lemma existWeb (ht : t%3≠0) (hs : split5 n) : Nonempty (Web n t) := by
  choose d F a using fun x : Pin n t => nextH x ht
  choose G b using fun x : Pin n t => advance x hs
  have aux (x : Pin n t) (M : Mat) (j : ℕ) (r : j<6)
      (e : comp (Y j) M=comp M (Y x.i))
      (f : form (act M x.v)=form x.v) (h : (act M x.v).x=x.v.x) :
      ∃ y : Pin n t, y.v=act M x.v ∧ y.i=j := by
    have q := congrArg (fun m => act m x.v) e
    obtain ⟨v,l⟩ := sourced x.ok
    rw [act_comp,act_comp,l,act_sm] at q
    exact ⟨⟨⟨_,f.trans x.nrm,by unfold hv;rw [h];exact x.res⟩,_,wants r q⟩,rfl,rfl⟩
  have s (x : Pin n t) : ∃ y : Pin n t, y.v=act S x.v ∧ y.i=ym x.i := by
    obtain ⟨_,l,_,q,_⟩ := relations ⟨x.i,x.ok.1⟩
    exact aux x S _ l q (by simp [form,act,S,dot]) (by simp [act,S,dot])
  have u (x : Pin n t) : ∃ y : Pin n t, y.v=act U x.v ∧ y.i=yt x.i := by
    obtain ⟨_,_,l,_,q,_⟩ := relations ⟨x.i,x.ok.1⟩
    exact aux x U _ l q (by simp [form,act,U,dot]) (by simp [act,U,dot])
  have c (x : Pin n t) : ∃ y : Pin n t, y.v=x.v ∧ y.i≠x.i := by
    obtain ⟨j,k,q,_⟩ := mate x hs
    exact ⟨⟨x.toSpot,j,k⟩,rfl,q.symm⟩
  choose A a₁ a₂ using s
  choose B b₁ b₂ using u
  choose C c₁ c₂ using c
  exact ⟨⟨ht,hs,d,F,G,A,B,C,a,b,fun x => ⟨a₁ x,a₂ x⟩,fun x => ⟨b₁ x,b₂ x⟩,
    fun x => ⟨c₁ x,c₂ x⟩⟩⟩
namespace Web
variable (p : Web n t)
lemma grid (x : Pin n t) :
    p.d (p.G x)=across (p.d x) x.i ∧ p.G (p.F x)=p.F (p.G x) :=
  meet (p.ha x) (p.va x) (p.va (p.F x)) (p.ha (p.G x)) p.hs p.ht
lemma unique (x : Pin n t) (y : Pin n t) (q : y.v=x.v) (e : y.i≠x.i) : y.i=(p.C x).i := by
  obtain ⟨j,_,_,r⟩ := mate x p.hs
  exact (r y.i (by rw [← q];exact y.ok) e.symm).symm.trans
    (r _ (by rw [← (p.sc x).1];exact (p.C x).ok) (p.sc x).2.symm)
lemma turn (x : Pin n t) :
    p.d (p.B (p.F x))=p.d x ∧ p.F (p.B (p.F x))=p.B x := by
  obtain ⟨r,u,e⟩ := p.ha x
  apply firstH (p.ha _) _ p.ht
  refine ⟨r,?_,?_⟩
  · rw [(p.sb _).1,(p.sb _).1]
    have a := congrArg (fun m => act m x.v) (horiz ⟨_,r⟩).2.2
    change act (comp (X (p.d x)) (comp U (X (p.d x)))) x.v=_ at a
    rw [act_comp,act_comp,u,act_sm,act_sm,act_comp,dact] at a
    apply (show ∀ v w, sm 3 v=sm 9 w → v=sm 3 w from by
      rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h;simp only [sm,Vec.mk.injEq] at *;omega)
    exact a
  rw [(p.sb _).2,(p.sb _).2,e]
  exact (show ∀ d : Fin 3, ∀ i : Fin 6, yt i=down d (yt (down d i))
    from by decide +kernel) ⟨_,r⟩ ⟨_,x.ok.1⟩
lemma mirH (x : Pin n t) : p.d (p.A x)=xm (p.d x) ∧ p.F (p.A x)=p.A (p.F x) := by
  obtain ⟨r,u,e⟩ := p.ha x
  obtain ⟨l,c,_⟩ := horiz ⟨_,r⟩
  apply firstH (p.ha _) _ p.ht
  refine ⟨l,?_,?_⟩
  · rw [(p.sa _).1,(p.sa _).1,← act_comp,c,act_comp,u,act_sm]
  rw [(p.sa _).2,(p.sa _).2,e]
  exact (show ∀ d : Fin 3, ∀ i : Fin 6, ym (down d i)=down (xm d) (ym i)
    from by decide +kernel) ⟨_,r⟩ ⟨_,x.ok.1⟩
lemma mirV (x : Pin n t) : p.G (p.A x)=p.A (p.G x) := by
  obtain ⟨a,b⟩ := p.va x
  obtain ⟨_,_,_,r,_,h⟩ := relations ⟨_,x.ok.1⟩
  apply firstV (p.va _) _ p.hs
  rw [V,(p.sa _).1,(p.sa _).1,(p.sa _).2,(p.sa _).2]
  refine ⟨?_,(h ⟨_,(p.G x).ok.1⟩ (fun e => b (congrArg Fin.val e))).1⟩
  rw [← act_comp,r,act_comp,a,act_sm]
lemma turnV (x : Pin n t) : p.G (p.B x)=p.B (p.G x) := by
  obtain ⟨a,b⟩ := p.va x
  obtain ⟨_,_,_,_,r,h⟩ := relations ⟨_,x.ok.1⟩
  apply firstV (p.va _) _ p.hs
  rw [V,(p.sb _).1,(p.sb _).1,(p.sb _).2,(p.sb _).2]
  refine ⟨?_,(h ⟨_,(p.G x).ok.1⟩ (fun e => b (congrArg Fin.val e))).2⟩
  rw [← act_comp,r,act_comp,a,act_sm]
lemma oppH (x : Pin n t) :
    p.d (p.C x)=p.d x ∧ p.F (p.C x)=p.C (p.F x) := by
  obtain ⟨a,b,c⟩ := p.ha x
  have eq := congrArg (act (X (p.d x))) (p.sc x).1
  obtain ⟨z,h⟩ := sourced (p.C x).ok
  obtain ⟨w,r,_⟩ := box (eq.trans b) h a (p.C x).ok.1
  obtain ⟨_,k,_,e⟩ := squares ⟨_,a⟩ ⟨_,(p.C x).ok.1⟩
  let y : Pin n t := ⟨(p.F x).toSpot,_,wants k r⟩
  have l : y.i=(p.C (p.F x)).i := p.unique (p.F x) y rfl
    (by rw [c];exact e ⟨_,x.ok.1⟩ (fun q => (p.sc x).2 (congrArg Fin.val q)))
  exact firstH (p.ha _) ⟨a,by rw [(p.sc (p.F x)).1];exact eq.trans b,l.symm⟩ p.ht
lemma oppLabel (x : Pin n t) : (p.C (p.G x)).i=x.i := by
  let y : Pin n t := ⟨(p.G x).toSpot,x.i,wants x.ok.1 (backwards x.ok.1 (p.va x).1)⟩
  exact (p.unique (p.G x) y rfl (p.va x).2).symm
lemma oppV (x : Pin n t) : p.G (p.C (p.G x))=p.C x := by
  apply firstV (p.va _) _ p.hs
  rw [V,(p.sc _).1,(p.sc _).1,p.oppLabel]
  exact ⟨backwards x.ok.1 (p.va x).1,(p.sc x).2.symm⟩
end Web
section
def digits (b : ℕ) : ℕ → (ℕ → ℕ) → ℕ
 | 0,_ => 0
 | k+1,f => f 0+b*digits b k (fun i => f (i+1))
variable {b k a : ℕ} {f g : ℕ → ℕ}
lemma dcongr (h : ∀ i, i<k → f i=g i) : digits b k f=digits b k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    simp only [digits,h 0 (by omega)]
    rw [ih (f:=fun i => f (i+1)) (g:=fun i => g (i+1)) (fun i l => h _ (by omega))]
lemma headD (h : f 0<b) : digits b (k+1) f%b=f 0 := by
  simp [digits,Nat.mod_eq_of_lt h]
lemma tailD (h : f 0<b) : digits b (k+1) f/b=digits b k (fun i => f (i+1)) := by
  rw [digits,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt h,zero_add]
lemma sizeD (h : ∀ i, f i<b) : digits b k f<b^k := by
  induction k generalizing f with
  | zero => simp [digits]
  | succ k ih =>
    rw [digits,pow_succ']
    have l := ih (f:=fun i => f (i+1)) (fun i => h _)
    have r := Nat.mul_le_mul_left b l
    rw [Nat.mul_succ] at r
    have := h 0
    omega
lemma growD (b k : ℕ) (f : ℕ → ℕ) :
    digits b (k+1) f=digits b k f+b^k*f k := by
  induction k generalizing f with
  | zero => simp [digits]
  | succ k ih =>
    rw [digits,ih,show digits b (k+1) f=f 0+b*digits b k (fun i => f (i+1)) from rfl,pow_succ];ring
lemma endD (h : ∀ i, f i<b) : digits b (k+1) f%b^k=digits b k f := by
  rw [growD,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (sizeD h)]
def dmap (b k : ℕ) (g : ℕ → ℕ) : ℕ → ℕ := fun m =>
  digits b k fun l => g (m/b^l%b)
lemma seekD (h : ∀ i, f i<b) (l : ℕ) (hl : l<k) : digits b k f/b^l%b=f l := by
  induction l generalizing k f with
  | zero =>
    obtain _|k := k
    · omega
    simpa using headD (k:=k) (h 0)
  | succ l ih =>
    obtain _|k := k
    · omega
    rw [pow_succ',← Nat.div_div_eq_div_mul,tailD (h 0)]
    exact ih (fun i => h (i+1)) (by omega)
lemma mapD (h : ∀ i, f i<b) (g : ℕ → ℕ) :
    dmap b k g (digits b k f)=digits b k (fun i => g (f i)) :=
  dcongr fun i a => congrArg g (seekD h i a)
def revD (b k m : ℕ) := digits b k fun l => m/b^(k-1-l)%b
lemma revE (h : ∀ i, f i<b) :
    revD b k (digits b k f)=digits b k (fun i => f (k-1-i)) :=
  dcongr fun i a => seekD h _ (by omega)
end
namespace Web
open Function
variable (p : Web n t)
def a (h : ℕ) (x : Pin n t) := digits 3 h fun i => p.d (p.F^[i] x)
def b (w : ℕ) (x : Pin n t) := digits 6 w fun j => (p.G^[j] x).i
def hue (x : Pin n t) : ℕ := if 2*x.v.x<t then 0 else 1
def strip (w : ℕ) (x : Pin n t) := digits 2 (w+1) fun j => hue (p.G^[j] x)
def hueMap (h w : ℕ) (x : Pin n t) := digits (2^(w+1)) (h+1) fun i => p.strip w (p.F^[i] x)
variable (h w : ℕ)
lemma dl (x : Pin n t) : p.d x<3 := (p.ha x).1
lemma il (x : Pin n t) : x.i<6 := x.ok.1
lemma hl (x : Pin n t) : hue x<2 := by unfold hue;split <;> decide
lemma sl (x : Pin n t) : p.strip w x<2^(w+1) := sizeD fun _ => hl _
lemma a0 (x : Pin n t) : p.a (h+1) x=p.d x+3*p.a h (p.F x) := rfl
lemma b0 (x : Pin n t) : p.b (w+1) x=x.i+6*p.b w (p.G x) := rfl
lemma rowF (x : Pin n t) : row w (p.d x) (p.b w x)=p.b w (p.F x) := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih =>
    rw [row,show p.b (w+1) x%6=x.i from headD x.ok.1,
      show p.b (w+1) x/6=p.b w (p.G x) from tailD x.ok.1,
      ← (p.grid x).1,ih,p.b0 w (p.F x),(p.ha x).2.2,(p.grid x).2]
lemma colG (x : Pin n t) : col h x.i (p.a h x)=p.a h (p.G x) := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih =>
    rw [col,show p.a (h+1) x%3=p.d x from headD (p.dl x),
      show p.a (h+1) x/3=p.a h (p.F x) from tailD (p.dl x),
      ← (p.ha x).2.2,ih,p.a0 h (p.G x),(p.grid x).1,(p.grid x).2]
lemma commute : Function.Commute p.F p.G := fun x => (p.grid x).2.symm
lemma color (x : Pin n t) (e : ℕ) (l : e<(h+1)*(w+1)) :
    (p.hueMap h w x >>> e)%2 = hue (p.G^[e%(w+1)] (p.F^[e/(w+1)] x)) := by
  let i := e/(w+1)
  let j := e%(w+1)
  have r : i < h+1 := (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr l
  have m : j < w+1 := Nat.mod_lt _ (Nat.succ_pos _)
  have s : p.hueMap h w x/(2^(w+1))^i%2^(w+1)=p.strip w (p.F^[i] x) :=
    seekD (f:=fun a => p.strip w (p.F^[a] x)) (fun _ => p.sl w _) i r
  have t1 : e=(w+1)*i+j := (Nat.div_add_mod e (w+1)).symm
  rw [Nat.shiftRight_eq_div_pow]
  change _=hue (p.G^[j] (p.F^[i] x))
  rw [t1,pow_add,pow_mul,← Nat.div_div_eq_div_mul]
  have r1 : p.strip w (p.F^[i] x)/2^j%2=hue (p.G^[j] (p.F^[i] x)) :=
    seekD (f:=fun z => hue (p.G^[z] (p.F^[i] x))) (fun _ => hl _) j m
  rw [← r1,← s]
  have aux (a : ℕ) : a/2^j%2 = a%2^(w+1)/2^j%2 := by
    have u : (2:ℕ)^(w+1)=2^j*2^(w+1-j) := by rw [← pow_add, Nat.add_sub_of_le m.le]
    rw [u,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))]
  exact aux _
lemma linDot (a : Vec) (R : Mat) (v : Vec) : dot (lin a R) v=dot a (act R v) := by
  simp only [lin,dot,act,add,sm];ring
lemma vyDot (x : Pin n t) (l : j≤w) (r : Vec) :
    dot (vy j (p.b w x) r) x.v=5^j*dot r (p.G^[j] x).v := by
  induction j generalizing w x with
  | zero => simp [vy]
  | succ j ih =>
    obtain _|w := w
    · omega
    rw [vy,show p.b (w+1) x%6=x.i from headD x.ok.1,
      show p.b (w+1) x/6=p.b w (p.G x) from tailD x.ok.1,
      linDot,(p.va x).1,dot_right,ih w (p.G x) (by omega),iterate_succ_apply,pow_succ']
    ring
lemma vxDot (x : Pin n t) (l : i≤h) (k : j≤w) (r : Vec) :
    dot (vx w i j (p.a h x) (p.b w x) r) x.v=
      3^i * (5^j*dot r (p.G^[j] (p.F^[i] x)).v) := by
  induction i generalizing h x with
  | zero => simp [vx,p.vyDot w x k]
  | succ i ih =>
    obtain _|h := h
    · omega
    rw [vx,show p.a (h+1) x%3=p.d x from headD (p.dl x),
      show p.a (h+1) x/3=p.a h (p.F x) from tailD (p.dl x),
      linDot,(p.ha x).2.1,dot_right,p.rowF,ih h (p.F x) (by omega),
      iterate_succ_apply p.F,pow_succ']
    ring
def Dark (n t : ℤ) := ∀ v, form v=n → hv t v →
    2*v.x<t ∨ (t+3*v.y<2*v.x ∧ t-3*v.y<2*v.x)
lemma above (bad : Dark n t) (x : Pin n t) (e : ℕ) (l : e/2<(h+1)*(w+1)) :
    0<excess (wall w (p.a h x) (p.b w x) (p.hueMap h w x) e) x.v t := by
  let i := e/2/(w+1)
  let j := e/2%(w+1)
  let y := p.G^[j] (p.F^[i] x)
  have a : i≤h := Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr l)
  have b : j≤w := Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos _))
  have u := p.vxDot h w x a b
  have c := p.color h w x _ l
  change _=hue y at c
  have d := bad _ y.nrm y.res
  have k : (0:ℤ)<3^i*5^j := by positivity
  unfold wall
  rw [c]
  dsimp only
  split
  · rename_i h0
    unfold hue at h0
    split at h0
    · rename_i r
      simp only [excess];rw [u]
      change 0 < 3^i*(5^j*(-2*y.v.x+0*y.v.y+0*y.v.z))-t*(-(3^i*5^j))
      linarith only [mul_lt_mul_of_pos_left r k]
    contradiction
  · rename_i h0
    have f : t+3*y.v.y<2*y.v.x ∧ t-3*y.v.y<2*y.v.x :=
      d.resolve_left fun h => h0 (if_pos h)
    simp only [excess];rw [u]
    change 0 < 3^i*(5^j*(2*y.v.x+(if e%2=0 then -3 else 3)*y.v.y+0*y.v.z))-t*(3^i*5^j)
    split <;> linarith only [mul_lt_mul_of_pos_left f.1 k,mul_lt_mul_of_pos_left f.2 k]
lemma rule (bad : Dark n t) (ht : 0<t) (hn : 14400*t^2<n) (x : Pin n t) (k : ℕ)
    (a : ruleG h w (p.a h x) (p.b w x) (p.hueMap h w x) k) : False := by
  simp only [ruleG,Bool.and_eq_true,Nat.blt_eq] at a
  obtain ⟨⟨⟨⟨u,b⟩,c⟩,d⟩,e⟩ := a
  rw [← x.nrm] at hn
  exact invalid ht hn (p.above h w bad x _ u) (p.above h w bad x _ b)
    (p.above h w bad x _ c) (p.above h w bad x _ d) e
def mapN (b c k : ℕ) (g : ℕ → ℕ) (m : ℕ) :=
  digits c k fun l => g (m/b^l%b)
lemma mapE {b c k : ℕ} {f : ℕ → ℕ} (g : ℕ → ℕ) (h : ∀ i, f i<b) :
    mapN b c k g (digits b k f)=digits c k (fun i => g (f i)) :=
  dcongr fun i a => congrArg g (seekD h i a)
structure Tile where
 a : ℕ
 b : ℕ
 m : ℕ
def patch (x : Pin n t) : Tile := ⟨p.a h x,p.b w x,p.hueMap h w x⟩
def cutF (h w : ℕ) (q : Tile) : Tile :=
  ⟨q.a%3^h,q.b,q.m%(2^(w+1))^(h+1)⟩
def dropF (w : ℕ) (q : Tile) : Tile :=
  ⟨q.a/3,row w (q.a%3) q.b,q.m/2^(w+1)⟩
def cutG (h w : ℕ) (q : Tile) : Tile :=
  ⟨q.a,q.b%6^w,mapN (2^(w+2)) (2^(w+1)) (h+1) (·%2^(w+1)) q.m⟩
def dropG (h w : ℕ) (q : Tile) : Tile :=
  ⟨col h (q.b%6) q.a,q.b/6,mapN (2^(w+2)) (2^(w+1)) (h+1) (·/2) q.m⟩
lemma f0 (x : Pin n t) : cutF h w (p.patch (h+1) w x)=p.patch h w x := by
  unfold cutF patch
  congr 1
  · exact endD (f:=fun i => p.d (p.F^[i] x)) (fun i => p.dl _)
  · exact endD (f:=fun i => p.strip w (p.F^[i] x)) (fun i => p.sl w _)
lemma f1 (x : Pin n t) : dropF w (p.patch (h+1) w x)=p.patch h w (p.F x) := by
  simp only [dropF,patch]
  rw [show p.a (h+1) x%3=p.d x from headD (p.dl x),p.rowF]
  exact congrArg₂ (fun r s => Tile.mk r (p.b w (p.F x)) s)
    (tailD (f:=fun i => p.d (p.F^[i] x)) (p.dl _))
    (tailD (f:=fun i => p.strip w (p.F^[i] x)) (p.sl w _))
lemma g0 (x : Pin n t) : cutG h w (p.patch h (w+1) x)=p.patch h w x := by
  simp only [cutG,patch]
  rw [show p.b (w+1) x%6^w = p.b w x from
    endD (f:=fun i => (p.G^[i] x).i) (fun _ => Pin.ok _ |>.1)]
  congr 1
  unfold hueMap
  rw [mapE _ (fun _ => p.sl (w+1) _)]
  apply dcongr
  intro i _
  exact endD (f:=fun j => hue (p.G^[j] (p.F^[i] x))) (fun _ => hl _)
lemma g1 (x : Pin n t) : dropG h w (p.patch h (w+1) x)=p.patch h w (p.G x) := by
  simp only [dropG,patch]
  rw [show p.b (w+1) x%6=x.i from headD x.ok.1,p.colG,
    show p.b (w+1) x/6=p.b w (p.G x) from tailD x.ok.1]
  congr 1
  unfold hueMap
  rw [mapE _ (fun _ => p.sl (w+1) _)]
  apply dcongr
  intro i _
  rw [p.commute.iterate_left i x]
  exact tailD (f:=fun j => hue (p.G^[j] (p.F^[i] x))) (hl _)
def rows (w : ℕ) : ℕ → ℕ → ℕ → ℕ
 | 0,_,b => b
 | h+1,a,b => rows w h (a/3) (row w (a%3) b)
def cols (h : ℕ) : ℕ → ℕ → ℕ → ℕ
 | 0,_,a => a
 | w+1,b,a => cols h w (b/6) (col h (b%6) a)
def side (h w : ℕ) (q : Tile) : Tile :=
  ⟨dmap 3 h xm q.a,dmap 6 w ym q.b,q.m⟩
def hor (h w : ℕ) (q : Tile) : Tile :=
  ⟨revD 3 h q.a,dmap 6 w yt (rows w h q.a q.b),revD (2^(w+1)) (h+1) q.m⟩
def ver (h w : ℕ) (q : Tile) : Tile :=
  ⟨cols h w q.b q.a,revD 6 w q.b,dmap (2^(w+1)) (h+1) (revD 2 (w+1)) q.m⟩
def fr (x : Pin n t) := p.B (p.F^[h] x)
def gr (x : Pin n t) := p.C (p.G^[w] x)
lemma rowsF (x : Pin n t) : rows w h (p.a h x) (p.b w x)=p.b w (p.F^[h] x) := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih =>
    rw [rows,show p.a (h+1) x/3=p.a h (p.F x) from tailD (p.dl x),
      show p.a (h+1) x%3=p.d x from headD (p.dl x),p.rowF,ih,iterate_succ_apply]
lemma colsG (x : Pin n t) : cols h w (p.b w x) (p.a h x)=p.a h (p.G^[w] x) := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih =>
    rw [cols,show p.b (w+1) x/6=p.b w (p.G x) from tailD x.ok.1,
      show p.b (w+1) x%6=x.i from headD x.ok.1,p.colG,ih,iterate_succ_apply]
lemma saF : Function.Commute p.F p.A := fun x => (p.mirH x).2
lemma saG : Function.Commute p.G p.A := p.mirV
lemma sbG : Function.Commute p.G p.B := p.turnV
lemma scF : Function.Commute p.F p.C := fun x => (p.oppH x).2
lemma sideA (x : Pin n t) : side h w (p.patch h w x)=p.patch h w (p.A x) := by
  simp only [side,patch,a,b,hueMap,strip]
  rw [mapD (fun _ => p.dl _),mapD (fun _ => il _)]
  congr 1
  · exact dcongr fun i _ => by rw [p.saF.iterate_left i x,(p.mirH _).1]
  · exact dcongr fun i _ => by rw [p.saG.iterate_left i x,(p.sa _).2]
  · apply dcongr;intro i _
    rw [p.saF.iterate_left i x]
    apply dcongr;intro j _
    rw [p.saG.iterate_left j]
    simp [hue,(p.sa _).1,S,act,dot]
lemma backIt {α : Type} (f b : α → α) (r : ∀ v, f (b (f v))=b v)
    (x : α) (i h : ℕ) (hi : i≤h) : f^[i] (b (f^[h] x))=b (f^[h-i] x) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iterate_succ_apply' f,ih (by omega),
      show h-i=(h-(i+1))+1 by omega,iterate_succ_apply',r]
lemma horB (x : Pin n t) : hor h w (p.patch h w x)=p.patch h w (p.fr h x) := by
  simp only [hor,patch,fr]
  rw [p.rowsF]
  congr 1
  · unfold a
    rw [revE (fun _ => p.dl _)]
    apply dcongr;intro i l
    rw [backIt p.F p.B (fun x => (p.turn x).2) x i h l.le,
      show h-i=(h-1-i)+1 by omega,iterate_succ_apply' p.F (h-1-i),(p.turn _).1]
  · unfold b
    rw [mapD (fun _ => il _)]
    exact dcongr fun i _ => by rw [p.sbG.iterate_left i,(p.sb _).2]
  · unfold hueMap
    rw [revE (fun _ => p.sl w _)]
    apply dcongr;intro i l
    rw [backIt p.F p.B (fun x => (p.turn x).2) x i h (by omega),Nat.add_sub_cancel]
    apply dcongr;intro j _
    rw [p.sbG.iterate_left j]
    simp [hue,(p.sb _).1,U,act,dot]
lemma verC (x : Pin n t) : ver h w (p.patch h w x)=p.patch h w (p.gr w x) := by
  simp only [ver,patch,gr]
  rw [p.colsG]
  congr 1
  · exact dcongr fun i _ => by rw [p.scF.iterate_left i,(p.oppH _).1]
  · unfold b
    rw [revE (fun _ => il _)]
    apply dcongr;intro j l
    rw [backIt p.G p.C p.oppV x j w l.le,show w-j=(w-1-j)+1 by omega,
      iterate_succ_apply' p.G (w-1-j),p.oppLabel]
  · unfold hueMap
    rw [mapD (fun _ => p.sl w _)]
    apply dcongr;intro i _
    rw [p.scF.iterate_left i,(p.commute.iterate_left i).iterate_right w]
    unfold strip
    rw [revE (fun _ => hl _)]
    apply dcongr;intro j l
    rw [backIt p.G p.C p.oppV _ j w (by omega),Nat.add_sub_cancel]
    simp [hue,(p.sc _).1]
lemma invA (x : Pin n t) : p.A (p.A x)=x := by
  apply Pin.eq
  · rw [(p.sa _).1,(p.sa _).1];simp [act,S,dot]
  rw [(p.sa _).2,(p.sa _).2]
  exact (show ∀ i : Fin 6, ym (ym i)=i from by decide +kernel) ⟨_,x.ok.1⟩
lemma invB (x : Pin n t) : p.B (p.B x)=x := by
  apply Pin.eq
  · rw [(p.sb _).1,(p.sb _).1];simp [act,U,dot]
  rw [(p.sb _).2,(p.sb _).2]
  exact (show ∀ i : Fin 6, yt (yt i)=i from by decide +kernel) ⟨_,x.ok.1⟩
lemma invC (x : Pin n t) : p.C (p.C x)=x := by
  apply Pin.eq
  · rw [(p.sc _).1,(p.sc _).1]
  exact (p.unique (p.C x) x (p.sc x).1.symm (p.sc x).2.symm).symm
lemma ab : Function.Commute p.A p.B := by
  intro x
  apply Pin.eq
  · rw [(p.sa _).1,(p.sb _).1,(p.sb _).1,(p.sa _).1]
    simp [act,S,U,dot]
  rw [(p.sa _).2,(p.sb _).2,(p.sb _).2,(p.sa _).2]
  exact (show ∀ i : Fin 6, ym (yt i)=yt (ym i) from by decide +kernel) ⟨_,x.ok.1⟩
lemma ac : Function.Commute p.A p.C := by
  intro x
  have e : (p.A (p.C x)).v=(p.A x).v := by rw [(p.sa _).1,(p.sc _).1,(p.sa x).1]
  apply Pin.eq (e.trans (p.sc _).1.symm)
  apply p.unique _ _ e
  rw [(p.sa _).2,(p.sa x).2]
  exact ((relations ⟨_,(p.C x).ok.1⟩).2.2.2.2.2 ⟨_,x.ok.1⟩
    (fun q => (p.sc x).2 (congrArg Fin.val q))).1
lemma bc : Function.Commute p.B p.C := by
  intro x
  have e : (p.B (p.C x)).v=(p.B x).v := by rw [(p.sb _).1,(p.sc _).1,(p.sb x).1]
  apply Pin.eq (e.trans (p.sc _).1.symm)
  apply p.unique _ _ e
  rw [(p.sb _).2,(p.sb x).2]
  exact ((relations ⟨_,(p.C x).ok.1⟩).2.2.2.2.2 ⟨_,x.ok.1⟩
    (fun q => (p.sc x).2 (congrArg Fin.val q))).2
lemma invF (x : Pin n t) : p.fr h (p.fr h x)=x := by
  unfold fr
  rw [backIt p.F p.B (fun y => (p.turn y).2) _ _ _ le_rfl,Nat.sub_self]
  exact p.invB x
lemma invG (x : Pin n t) : p.gr w (p.gr w x)=x := by
  unfold gr
  rw [backIt p.G p.C p.oppV _ _ _ le_rfl,Nat.sub_self]
  exact p.invC x
lemma af : Function.Commute p.A (p.fr h) := by
  intro x;unfold fr;rw [p.ab,p.saF.iterate_left]
lemma ag : Function.Commute p.A (p.gr w) := by
  intro x;unfold gr;rw [p.ac,p.saG.iterate_left]
lemma fg : Function.Commute (p.fr h) (p.gr w) := by
  intro x;unfold fr
  unfold gr
  rw [p.scF.iterate_left,(p.commute.iterate_left _).iterate_right,p.bc,p.sbG.iterate_left]
def map8 {α : Type} (a b c : α → α) (i : ℕ) (x : α) : α :=
 let y := if i%2=1 then a x else x
 let z := if i/2%2=1 then b y else y
 if i/4%2=1 then c z else z
def orient := map8 (side h w) (hor h w) (ver h w)
def turnP := map8 p.A (p.fr h) (p.gr w)
lemma orientP (i : ℕ) (x : Pin n t) :
    orient h w i (p.patch h w x)=p.patch h w (p.turnP h w i x) := by
  unfold orient turnP map8
  split_ifs <;> simp only [p.sideA,p.horB,p.verC]
lemma inverse (i : ℕ) (x : Pin n t) : p.turnP h w i (p.turnP h w i x)=x := by
  unfold turnP map8
  split_ifs <;> simp only [p.invA,p.invF,p.invG,p.af h _,p.ag w _,p.fg h w _]
lemma fsurj (x : Pin n t) : ∃ y, p.F y=x :=
  ⟨p.B (p.F (p.B x)),by rw [(p.turn _).2,p.invB]⟩
lemma gsurj (x : Pin n t) : ∃ y, p.G y=x :=
  ⟨p.C (p.G (p.C x)),by rw [p.oppV,p.invC]⟩
def height (q : Tile) := 3^h*q.b+q.a
def lowest (q : Tile) := ∀ i : Fin 8, height h q≤height h (orient h w i q)
lemma minimize (x : Pin n t) : ∃ i : Fin 8, lowest h w (p.patch h w (p.turnP h w i x)) := by
  classical
  obtain ⟨i,_,l⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 8))
    (fun i => height h (p.patch h w (p.turnP h w i x))) Finset.univ_nonempty
  refine ⟨i,?_⟩
  intro j
  rw [p.orientP]
  have eq : p.turnP h w j (p.turnP h w i x)=p.turnP h w (i.val ^^^ j.val) x := by
    fin_cases i <;> fin_cases j <;>
      simp [turnP,map8,p.invA,p.invF,p.invG,p.af h _,p.ag w _,p.fg h w _]
  rw [eq]
  exact l ⟨_,(show ∀ i j : Fin 8, (i.val ^^^ j.val)<8 by decide) i j⟩ (Finset.mem_univ _)
structure Law where
  f : Bool → Tile → ℕ
  g : Bool → Tile → ℕ
def cap (u : Bool → Tile → ℕ) (k : Bool) (q : Tile) := min 128 (u k q)
def score (s : Law) (k : Bool) (q : Tile) :=
  max (max (cap s.f k (cutF h (w+1) q)) (cap s.f (!k) (dropF (w+1) q)))
    (max (cap s.g k (cutG (h+1) w q)) (cap s.g (!k) (dropG (h+1) w q)))
def part (s : Law) (k : Bool) (q : Tile) : ℕ → ℕ
 | 0 => 0
 | j+1 => max (score (h-1) (w-1) s k (orient h w j q)) (part s k q j)
def grade (s : Law) (k : Bool) (q : Tile) := part h w s k q 8
lemma gradeL (s : Law) (k : Bool) (q : Tile) (i : Fin 8) :
    score (h-1) (w-1) s k (orient h w i q) ≤ grade h w s k q := by
  have r : ∀ j l : ℕ, l<j → score (h-1) (w-1) s k (orient h w l q) ≤ part h w s k q j := by
    intro j;induction j with
    | zero => intro;omega
    | succ j ih =>
      intro u g;rw [part]
      by_cases e : u=j
      · subst u;exact le_max_left .. 
      exact le_trans (ih u (by omega)) (le_max_right ..)
  exact r _ _ i.isLt
lemma gradeU (s : Law) (k : Bool) (q : Tile) {l : ℕ} (e : ∀ i : Fin 8,
    score (h-1) (w-1) s k (orient h w i q) ≤ l) : grade h w s k q ≤ l := by
  have r : ∀ j : ℕ, j≤8 → part h w s k q j ≤ l := by
    intro j;induction j with
    | zero => simp [part]
    | succ j ih =>
      intro h;rw [part]
      exact max_le (e ⟨_,h⟩) (ih (by omega))
  exact r 8 le_rfl
lemma flowBound (s : Law) (l : ℕ) (r : ∀ x, score h w s false (p.patch (h+1) (w+1) x) ≤ l)
    (x : Pin n t) : score h w s true (p.patch (h+1) (w+1) x) ≤ l := by
  simp only [score,p.f0,p.f1,p.g0,p.g1,max_le_iff,Bool.not_true,Bool.not_false] at r ⊢
  obtain ⟨y,f⟩ := p.fsurj x
  obtain ⟨z,g⟩ := p.gsurj x
  have a := (r y).1.2
  have b := (r z).2.2
  rw [f] at a
  rw [g] at b
  exact ⟨⟨a,(r (p.F x)).1.1⟩,b,(r (p.G x)).2.1⟩
def Covers (check : Tile → Prop) :=
  ∀ x, lowest h w (p.patch h w x) → check (p.patch h w x)
def forward (s : Law) (check : Tile → Prop) (q : Tile) :=
  grade h w s false q < grade h w s true q ∨ (grade h w s false q=0 ∧ check q)
lemma pass (s : Law) (check : Tile → Prop) (u : p.Covers (h+1) (w+1)
    (forward (h+1) (w+1) s check)) : p.Covers (h+1) (w+1) check := by
  let q := p.patch (h+1) (w+1)
  let f (x : Pin n t) := score h w s false (q x)
  have back {v : ℕ} (r : ∀ x, f x ≤ v) (x : Pin n t) :
      grade (h+1) (w+1) s true (q x) ≤ v := by
    apply gradeU
    intro i
    unfold q
    rw [p.orientP]
    exact p.flowBound h w s v r _
  intro x e
  have finite : (Set.range f).Finite := by
    exact (Set.finite_Iic 128).subset (by rintro _ ⟨z,rfl⟩; simp [f,score,cap])
  obtain ⟨b,bm,high⟩ := Finset.exists_max_image finite.toFinset id
    (by exact ⟨f x,finite.mem_toFinset.mpr (Set.mem_range_self x)⟩)
  obtain ⟨y,rfl⟩ := finite.mem_toFinset.mp bm
  have top (z : Pin n t) : f z ≤ f y := high _ (finite.mem_toFinset.mpr (Set.mem_range_self z))
  obtain ⟨i,li⟩ := p.minimize (h+1) (w+1) y
  let z := p.turnP (h+1) (w+1) i y
  have a := gradeL (h+1) (w+1) s false (q z) i
  dsimp only [q,z] at a
  rw [p.orientP,p.inverse] at a
  have k : f y=0 := by
    rcases u z li with l|⟨l,_⟩
    · exact ((l.trans_le (back top z)).not_ge a).elim
    exact Nat.eq_zero_of_le_zero (a.trans l.le)
  rcases u x e with l|⟨_,b⟩
  · exact (Nat.not_lt_zero _ ((l.trans_le (back top x)).trans_eq k)).elim
  exact b
def memo {α : Type} (x : ℕ) (g : ℕ → α) : α := (x+1).casesOn (g 0) g
@[simp] lemma memo_eq {α : Type} (x : ℕ) (g : ℕ → α) : memo x g=g x := rfl
def vr (b h a : ℕ) := memo a (revD b h)
def rn (w d b : ℕ) := memo d fun i => memo b (row w i)
def cn (h i a : ℕ) := memo i fun j => memo a (col h j)
def bs (k : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,b => b
  | h+1,a,b => memo (a/3) fun r => memo (rn k (a%3) b) (bs k h r)
def ax (k : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,a => a
  | w+1,b,a => memo (b/6) fun j => memo (cn k (b%6) a) (ax k w j)
def xs (k a : ℕ) := memo a (dmap 3 k xm)
def ys (k b : ℕ) := memo b (dmap 6 k ym)
def ys' (k b : ℕ) := memo b (dmap 6 k yt)
def key (h a b : ℕ) := 3^h*b+a
def tag (i a b : ℕ) := 8*key h a b+i
def pc (h w i a b : ℕ) :=
  min (tag h i a b) (tag h (i+1) (xs h a) (ys w b))
def pr (h w a b : ℕ) :=
  let g := ys' w (bs w h a b)
  let u := ax h w b a
  min (min (pc h w 0 a b) (pc h w 2 (vr 3 h a) g))
      (min (pc h w 4 u (vr 6 w b)) (pc h w 6 (vr 3 h u) (vr 6 w g)))
def flipM (h w i m : ℕ) :=
  let r := if i/2%2=1 then vr (2^(w+1)) (h+1) m else m
  if i/4%2=1 then dmap (2^(w+1)) (h+1) (vr 2 (w+1)) r else r
lemma bsR (a b : ℕ) : bs w h a b=rows w h a b := by
  induction h generalizing a b with
  | zero => rfl
  | succ h ih => rw [bs,rows,memo_eq,memo_eq];exact ih _ _
lemma axR (a b : ℕ) : ax h w b a=cols h w b a := by
  induction w generalizing a b with
  | zero => rfl
  | succ w ih => rw [ax,cols,memo_eq,memo_eq];exact ih _ _
def value (q : Tile) (i : ℕ) :=
  let r := orient h w i q
  tag h i r.a r.b
lemma minView (x : Pin n t) :
    let q := p.patch h w x
    let u := value h w q
    pr h w q.a q.b=min (min (min (u 0) (u 1)) (min (u 2) (u 3)))
                         (min (min (u 4) (u 5)) (min (u 6) (u 7))) := by
  dsimp only [value,pr,pc]
  simp only [p.orientP,turnP,map8]
  norm_num
  simp only [← p.af h _,← p.ag w _]
  have e := p.fg h w x
  have r : (p.patch h w (p.gr w (p.fr h x))).a=
      vr 3 h (ax h w (p.b w x) (p.a h x)) := by
    rw [← e,← p.horB,← p.verC,axR]
    rfl
  simp only [← p.sideA,side]
  rw [r]
  simp only [← p.horB,← p.verC,hor,ver,bsR,axR]
  rfl
lemma minF {α : Type} [LinearOrder α] (g : ℕ → α) (m : α)
    (e : m=min (min (min (g 0) (g 1)) (min (g 2) (g 3)))
                  (min (min (g 4) (g 5)) (min (g 6) (g 7)))) :
    (∃ i : Fin 8, m=g i) ∧ ∀ i : Fin 8, m≤g i := by
  subst m
  constructor
  · let l := fun (z : α) => ∃ i : Fin 8,z=g i
    have aux {a b : α} (ha : l a) (hb : l b) : l (min a b) := by
      rcases min_choice a b with h|h <;> rw [h] <;> assumption
    change l _
    refine aux (aux (aux ⟨0,rfl⟩ ⟨1,rfl⟩) (aux ⟨2,rfl⟩ ⟨3,rfl⟩))
      (aux (aux ⟨4,rfl⟩ ⟨5,rfl⟩) (aux ⟨6,rfl⟩ ⟨7,rfl⟩))
  intro i;fin_cases i <;> norm_num [min_le_iff]
lemma minGet (x : Pin n t) :
    let q := p.patch h w x
    ∃ i : Fin 8, pr h w q.a q.b=8*height h (orient h w i q)+i.val ∧
      lowest h w (orient h w i q) ∧ (lowest h w q → pr h w q.a q.b/8=height h q) := by
  let q := p.patch h w x
  obtain ⟨⟨i,r⟩,l⟩ := minF _ _ (p.minView h w x)
  change pr h w q.a q.b=8*height h (orient h w i q)+i.val at r
  change ∀ j : Fin 8, pr h w q.a q.b≤8*height h (orient h w j q)+j.val at l
  refine ⟨i,r,?_,?_⟩
  · intro j
    have eq : p.turnP h w j (p.turnP h w i x)=p.turnP h w (i.val ^^^ j.val) x := by
      fin_cases i <;> fin_cases j <;>
        simp [turnP,map8,p.invA,p.invF,p.invG,p.af h _,p.ag w _,p.fg h w _]
    let k : Fin 8 := ⟨_,(show ∀ i j : Fin 8, (i.val ^^^ j.val)<8 by decide) i j⟩
    have g : orient h w j (orient h w i q)=orient h w k q := by
      unfold q;rw [p.orientP,p.orientP,eq,p.orientP]
    change height h (orient h w i q)≤height h (orient h w j (orient h w i q))
    rw [g]
    have := l k
    omega
  intro v
  have d : pr h w q.a q.b≤8*height h q+0 := l 0
  have : height h q≤height h (orient h w i q) := v i
  change pr h w q.a q.b/8=height h q
  omega
lemma orientM (i : ℕ) (q : Tile) :
    (orient h w i q).m=flipM h w i q.m := by
  unfold orient map8 flipM
  split_ifs <;> rfl
abbrev Data := ℕ → List ℕ
def live (D : Data) (q : Tile) : Prop := q.m ∈ D (height h q)
def pull (D : Data) (a b : ℕ) : List ℕ :=
  memo a fun a => memo b fun b => memo (pr h w a b) fun z =>
    (D (z/8)).map (flipM h w (z%8))
lemma pullP (D : Data) (u : p.Covers h w (live h D)) (x : Pin n t) :
    let q := p.patch h w x
    q.m ∈ pull h w D q.a q.b := by
  let q := p.patch h w x
  obtain ⟨i,r,s,_⟩ := p.minGet h w x
  have k : live h D (orient h w i q) := by
    rw [p.orientP] at s
    unfold q
    rw [p.orientP]
    exact u _ s
  dsimp only [pull,memo_eq]
  rw [r,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt i.isLt,Nat.mul_add_div (by decide : 0<8),
    Nat.div_eq_of_lt i.isLt,Nat.add_zero]
  refine List.mem_map.mpr ⟨_,k,?_⟩
  rw [← orientM,p.orientP,p.orientP,p.inverse]
abbrev Cloud0 := ℕ → ℕ → List ℕ
def InP (L : Cloud0) (q : Tile) := q.m∈L q.a q.b
def Within (L : Cloud0) := ∀ x, InP L (p.patch h w x)
lemma takeP (D : Data) (u : p.Covers h w (live h D)) : p.Within h w (pull h w D) :=
  p.pullP h w D u
def seed (_a _b : ℕ) := List.range 16
lemma seedP : p.Within 1 1 seed := by
 intro x
 apply List.mem_range.mpr
 exact sizeD (f:=fun i => p.strip 1 (p.F^[i] x)) (k:=2) (fun _ => p.sl _ _)
def zipF (h w : ℕ) (L : Cloud0) (a b : ℕ) :=
  let U := L (a%3^h) b
  let V := L (a/3) (rn w (a%3) b)
  let c := 2^(w+1)
  U.flatMap fun m => V.filterMap fun r =>
    if m/c=r%c^h then some (m%c+c*r) else none
lemma zipFP (L : Cloud0) (u : p.Within h w L) : p.Within (h+1) w (zipF h w L) := by
  intro x
  let q := p.patch (h+1) w x
  have a : InP L (cutF h w q) := by unfold q;rw [p.f0];apply u
  have b : InP L (dropF w q) := by unfold q;rw [p.f1];apply u
  apply List.mem_flatMap.mpr
  refine ⟨_,a,List.mem_filterMap.mpr ⟨_,b,?_⟩⟩
  simp only [cutF,dropF]
  simp only [pow_succ',Nat.mod_mul_right_div_self,Nat.mod_mul_right_mod,if_true,Nat.mod_add_div]
  rfl
def checkG (h w : ℕ) (R U : Cloud0) (a b : ℕ) :=
  U a b |>.filter fun m =>
    (R a (b%6^w)).contains (cutG h w ⟨a,b,m⟩).m &&
    (R (cn h (b%6) a) (b/6)).contains (dropG h w ⟨a,b,m⟩).m
lemma checkGP (R U : Cloud0) (v : p.Within h w R) (u : p.Within h (w+1) U) :
    p.Within h (w+1) (checkG h w R U) := by
  intro x
  let q := p.patch h (w+1) x
  have a : InP R (cutG h w q) := by unfold q;rw [p.g0];apply v
  have b : InP R (dropG h w q) := by unfold q;rw [p.g1];apply v
  exact List.mem_filter.mpr ⟨u x,Bool.and_eq_true _ _ |>.mpr
    ⟨List.contains_iff_mem.mpr a,List.contains_iff_mem.mpr b⟩⟩
def glue (h w m r : ℕ) := digits (2^(w+2)) (h+1) fun i =>
  m/(2^(w+1))^i%2+2*(r/(2^(w+1))^i%2^(w+1))
lemma glueP (x : Pin n t) :
    glue h w (p.hueMap h w x) (p.hueMap h w (p.G x))=p.hueMap h (w+1) x := by
  apply dcongr;intro i l
  have z (x : Pin n t) :
      p.hueMap h w x/(2^(w+1))^i%2^(w+1)=p.strip w (p.F^[i] x) :=
    seekD (f:=fun j => p.strip w (p.F^[j] x)) (fun _ => p.sl w _) _ l
  conv => lhs;arg 1;rw [← Nat.mod_mod_of_dvd _ (dvd_pow_self (2:ℕ) (Nat.succ_ne_zero w))]
  rw [z,z,p.commute.iterate_left i]
  unfold strip
  rw [headD (hl _)]
  rfl
def zipG (h w : ℕ) (L : Cloud0) (a b : ℕ) :=
  let U := L a (b%6^(w+1))
  let V := L (cn h (b%6) a) (b/6)
  U.flatMap fun m => V.filterMap fun r =>
    if (dropG h w ⟨0,0,m⟩).m=(cutG h w ⟨0,0,r⟩).m
    then some (glue h (w+1) m r) else none
lemma zipGP (L : Cloud0) (u : p.Within h (w+1) L) : p.Within h (w+2) (zipG h w L) := by
  intro x
  let q := p.patch h (w+2) x
  have a : InP L (cutG h (w+1) q) := by unfold q;rw [p.g0];apply u
  have b : InP L (dropG h (w+1) q) := by unfold q;rw [p.g1];apply u
  apply List.mem_flatMap.mpr
  refine ⟨_,a,List.mem_filterMap.mpr ⟨_,b,?_⟩⟩
  have j : dropG h w (cutG h (w+1) q)=cutG h w (dropG h (w+1) q) := by
    unfold q;rw [p.g0,p.g1,p.g1,p.g0]
  have jj := congrArg Tile.m j
  rw [if_pos (show (dropG h w ⟨0,0,(cutG h (w+1) q).m⟩).m=
    (cutG h w ⟨0,0,(dropG h (w+1) q).m⟩).m from jj)]
  unfold q
  rw [p.g0,p.g1]
  exact congrArg some (p.glueP h (w+1) x)
def swap (i : ℕ) (f k : Bool) : Bool :=
  if (i/(if f then 2 else 4))%2=1 then !k else k
def ray (u : Bool → Tile → ℕ) (f k : Bool) (q : Tile) (i : ℕ) :=
  cap u (swap i f k) (orient h w i q)
def peak (u : Bool → Tile → ℕ) (f k : Bool) (q : Tile) :=
  let v := ray h w u f k q
  max (max (max (v 0) (v 1)) (max (v 2) (v 3)))
      (max (max (v 4) (v 5)) (max (v 6) (v 7)))
def board (s : Law) (k : Bool) (q : Tile) :=
  max (max (peak h (w+1) s.f true k (cutF h (w+1) q))
           (peak h (w+1) s.f true (!k) (dropF (w+1) q)))
      (max (peak (h+1) w s.g false k (cutG (h+1) w q))
           (peak (h+1) w s.g false (!k) (dropG (h+1) w q)))
lemma rF (x : Pin n t) : p.fr (h+1) x=p.fr h (p.F x) := by
  rw [fr,iterate_succ_apply];rfl
lemma fR (x : Pin n t) : p.F (p.fr (h+1) x)=p.fr h x := by
  rw [fr,iterate_succ_apply',(p.turn _).2];rfl
lemma rG (x : Pin n t) : p.gr (w+1) x=p.gr w (p.G x) := by
  rw [gr,iterate_succ_apply];rfl
lemma gR (x : Pin n t) : p.G (p.gr (w+1) x)=p.gr w x := by
  rw [gr,iterate_succ_apply',p.oppV];rfl
lemma agF (x : Pin n t) : p.F (p.gr w x)=p.gr w (p.F x) := by
  rw [gr,p.scF,p.commute.iterate_right];rfl
lemma afG (x : Pin n t) : p.G (p.fr h x)=p.fr h (p.G x) := by
  rw [fr,p.sbG,← p.commute.iterate_left];rfl
set_option maxHeartbeats 700000 in
lemma rays (s : Law) (k : Bool) (x : Pin n t) (i : Fin 8) :
    let q := p.patch (h+1) (w+1) x
    score h w s k (orient (h+1) (w+1) i q) =
    max (max (ray h (w+1) s.f true k (cutF h (w+1) q) i)
             (ray h (w+1) s.f true (!k) (dropF (w+1) q) i))
        (max (ray (h+1) w s.g false k (cutG (h+1) w q) i)
             (ray (h+1) w s.g false (!k) (dropG (h+1) w q) i)) := by
  dsimp only [score,ray]
  simp only [p.orientP,p.f0,p.f1,p.g0,p.g1]
  fin_cases i <;> simp [turnP,map8,swap,p.fR,p.gR,p.agF,p.afG,p.saF _,p.saG _] <;>
    simp only [p.rF,p.rG,p.saF _,p.saG _,p.afG,p.commute _] <;>
    ac_rfl
lemma peak_le (u : Bool → Tile → ℕ) (f k : Bool) (q : Tile) (l : ℕ) :
    peak h w u f k q ≤ l ↔ ∀ i : Fin 8, ray h w u f k q i ≤ l := by
  simp only [peak,max_le_iff]
  exact ⟨by
    rintro ⟨⟨⟨a,b⟩,c,d⟩,⟨e,g⟩,j,m⟩ i
    fin_cases i
    · exact a
    · exact b
    · exact c
    · exact d
    · exact e
    · exact g
    · exact j
    · exact m,
    fun z => ⟨⟨⟨z 0,z 1⟩,z 2,z 3⟩,⟨z 4,z 5⟩,z 6,z 7⟩⟩
lemma grade_eq (s : Law) (k : Bool) (x : Pin n t) :
    let q := p.patch (h+1) (w+1) x
    grade (h+1) (w+1) s k q=board h w s k q := by
  dsimp only
  apply le_antisymm
  · apply gradeU
    intro i
    rw [Nat.add_sub_cancel,Nat.add_sub_cancel,p.rays]
    generalize p.patch (h+1) (w+1) x=q
    have l := le_refl (board h w s k q)
    simp only [board,max_le_iff,peak_le] at l
    exact max_le (max_le (l.1.1 i) (l.1.2 i)) (max_le (l.2.1 i) (l.2.2 i))
  have l (i : Fin 8) := gradeL (h+1) (w+1) s k (p.patch (h+1) (w+1) x) i
  simp only [Nat.add_sub_cancel,p.rays,max_le_iff] at l
  simp only [board,max_le_iff,peak_le]
  exact ⟨⟨fun i => (l i).1.1,fun i => (l i).1.2⟩,fun i => (l i).2.1,fun i => (l i).2.2⟩
def lane (ok : ℕ → Bool) (a b : ℕ) : ℕ → List ℕ → Bool
  | _,[] => true
  | z,m::l =>
    if ok m then lane ok a b z l else
      ruleG h w a b m (z%2^28) && lane ok a b (z/2^28) l
lemma laneP (bad : Dark n t) (ht : 0<t) (hn : 14400*t^2<n) (x : Pin n t)
    (ok : ℕ → Bool) (z : ℕ) (l : List ℕ) (r : lane h w ok (p.a h x) (p.b w x) z l)
    (v : p.hueMap h w x∈l) : ok (p.hueMap h w x) := by
  induction l generalizing z with
  | nil => simp at v
  | cons m l ih =>
    rw [lane] at r
    split at r
    · rcases List.mem_cons.mp v with a|a
      · rw [a];assumption
      exact ih _ r a
    obtain ⟨e,f⟩ := (Bool.and_eq_true _ _).mp r
    rcases List.mem_cons.mp v with a|a
    · subst m;exact (p.rule h w bad ht hn x _ e).elim
    exact ih _ f a
abbrev Trial := ℕ → ℕ → ℕ → Bool
def judge (s : Law) (D : Data) (a b m : ℕ) :=
  let q := Tile.mk a b m
  let u := board h w s false q
  Nat.blt u (board h w s true q) || ((u == 0) && (D (key (h+1) a b)).contains m)
def Exam (J : Trial) := ∀ x, lowest h w (p.patch h w x) →
  J (p.a h x) (p.b w x) (p.hueMap h w x)
lemma accept (s : Law) (D : Data)
    (u : p.Exam (h+1) (w+1) (judge h w s D)) :
    p.Covers (h+1) (w+1) (live (h+1) D) := by
  apply p.pass h w s
  intro x e
  have r := u x e
  simp only [judge,Bool.or_eq_true,Bool.and_eq_true,Nat.blt_eq,beq_iff_eq,
    List.contains_iff_mem] at r
  unfold forward
  rw [p.grade_eq,p.grade_eq]
  exact r
def filterL (D : Data) (a b m : ℕ) := (D (key h a b)).contains m
lemma direct (D : Data) (u : p.Exam h w (filterL h D)) : p.Covers h w (live h D) :=
  fun x l => List.contains_iff_mem.mp (u x l)
def test (L : Cloud0) (J : Trial) (K : ℕ → ℕ) (a b : ℕ) :=
  !(Nat.beq (pr h w a b/8) (key h a b)) ||
  lane h w (J a b) a b (K (key h a b)) (L a b)
def Laws (f : ℕ → ℕ → Bool) := ∀ x, lowest h w (p.patch h w x) → f (p.a h x) (p.b w x)
lemma grant (bad : Dark n t) (ht : 0<t) (hn : 14400*t^2<n)
    (L : Cloud0) (J : Trial) (K : ℕ → ℕ) (l : p.Within h w L)
    (u : p.Laws h w (test h w L J K)) : p.Exam h w J := by
  intro x e
  obtain ⟨_,_,_,r⟩ := p.minGet h w x
  have m : pr h w (p.a h x) (p.b w x)/8=key h (p.a h x) (p.b w x) := r e
  have y := u x e
  simp only [test,m,Nat.beq_refl,Bool.not_true,Bool.false_or] at y
  exact p.laneP h w bad ht hn x _ _ _ y (l x)
def nears : ℕ → ℕ → Bool
  | 0,_ => true
  | 1,_ => true
  | w+2,b => !(b%6 == b/6%6) && nears (w+1) (b/6)
def few (w b : ℕ) :=
  Nat.ble b (ys w b) && Nat.ble b (vr 6 w b) &&
  Nat.ble b (ys w (vr 6 w b)) && nears w b
lemma nearP (x : Pin n t) : nears w (p.b w x) := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih =>
    cases w
    · rfl
    rename_i w
    rw [nears,show p.b (w+2) x%6=x.i from headD x.ok.1,
        show p.b (w+2) x/6=p.b (w+1) (p.G x) from tailD x.ok.1,
        show p.b (w+1) (p.G x)%6=(p.G x).i from headD (p.G x).ok.1,ih]
    simp [(p.va x).2]
lemma aB (x : Pin n t) : p.a h x<3^h := sizeD (fun _ => p.dl _)
lemma bB (x : Pin n t) : p.b w x<6^w := sizeD (fun _ => (Pin.ok _).1)
lemma fewP (x : Pin n t) (l : lowest h w (p.patch h w x)) : few w (p.b w x) := by
  have bd (y : Pin n t) : height h (p.patch h w y)/3^h=p.b w y := by
    unfold height patch
    rw [Nat.mul_add_div (by positivity),Nat.div_eq_of_lt (p.aB h y),Nat.add_zero]
  have d (i : Fin 8) : p.b w x≤(orient h w i (p.patch h w x)).b := by
    have r := Nat.div_le_div_right (c:=3^h) (l i)
    rw [bd,p.orientP,bd] at r
    rw [p.orientP];exact r
  have e : (orient h w 5 (p.patch h w x)).b=ys w (vr 6 w (p.b w x)) := by
    change (ver h w (side h w (p.patch h w x))).b=_
    rw [p.sideA,p.verC,← p.ag w _,← p.sideA,← p.verC]
    rfl
  simp only [few,Bool.and_eq_true,Nat.ble_eq]
  exact ⟨⟨⟨d 1,d 4⟩,(d 5).trans e.le⟩,p.nearP w x⟩
def every (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec true (fun i b => f i && b) n
lemma everyP {n : ℕ} {f : ℕ → Bool} (l : every n f) (i : ℕ) (r : i<n) : f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have e : f n && every n f := l
    obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp e
    by_cases z : i=n
    · subst i;exact a
    exact ih b (by omega)
def jobs (g : ℕ → Bool) (r d i : ℕ) :=
  every d fun j => memo (i*d+j) fun b => !(Nat.blt b r) || g b
def parts (g : ℕ → Bool) (r d s : ℕ) := ∀ i : Fin s, jobs g r d i=true
lemma partsP {g : ℕ → Bool} {r d s : ℕ} (e : r≤ s*d) (u : parts g r d s)
    (i : ℕ) (l : i<r) : g i := by
  have z : 0<d := by by_contra! j;simp [Nat.eq_zero_of_le_zero j] at e;omega
  have j := everyP (u ⟨i/d,(Nat.div_lt_iff_lt_mul z).mpr (l.trans_le e)⟩) (i%d) (Nat.mod_lt i z)
  have a : Nat.blt i r = true := by simpa only [Nat.blt_eq] using l
  simpa [memo_eq,Nat.div_add_mod',a] using j
def early (f : ℕ → ℕ → Bool) (b : ℕ) :=
  !(few w b) || every (3^h) fun a => f a b
lemma earlyP {f : ℕ → ℕ → Bool} {d s : ℕ}
    (e : 6^w≤ s*d) (l : parts (early h w f) (6^w) d s) : p.Laws h w f := by
  intro x u
  have y := partsP e l _ (p.bB w x)
  simp only [early,p.fewP h w x u,Bool.not_true,Bool.false_or] at y
  exact everyP y _ (p.aB h x)
def slot (z d i : ℕ) := (z >>> (d*i))%2^d
def cutN (w b r y d i : ℕ) :=
  let g := slot b r (i/w)
  if g=0 then 0 else slot y d ((g-1)*w+i%w)
def block (n : ℕ) : ℕ → ℕ → List ℕ
  | 0,_ => []
  | j+1,z => z%2^n :: block n j (z>>>n)
def unpack (n z : ℕ) (u : ℕ → ℕ) (i : ℕ) :=
  memo i fun v => memo (u v) fun k => block n (k%32) (z >>> (n*(k/32)))
def scroll (n z : ℕ) (u : ℕ → ℕ) (i : ℕ) :=
  memo i fun v => memo (u v) fun k => if k=0 then 0 else z >>> (n*(k-1))
def oneway (h : ℕ) (D : Data) (k : Bool) (q : Tile) :=
 let y := D (height h q)
 let v := y.find? (fun z => Nat.beq (z/256) q.m)
 match v with
 | none => 0
 | some z => if k==(z%2==1) then z%256/2 else 0
def shots (D : Data) (i a b : ℕ) : List (ℕ × List ℕ) :=
  let u := D (key h a b)
  if u.isEmpty then [] else [(i,u)]
def decks (D : Data) (a b : ℕ) :=
  memo a fun a => memo b fun b =>
  let g := ys' w (bs w h a b)
  let u := ax h w b a
  let z := fun i a b => shots h D i a b ++ shots h D (i+1) (xs h a) (ys w b)
  (z 0 a b ++ z 2 (vr 3 h a) g) ++
  (z 4 u (vr 6 w b) ++ z 6 (vr 3 h u) (vr 6 w g))
def amount (k : Bool) (m : ℕ) (y : List ℕ) :=
 match y.find? (fun z => Nat.beq (z/256) m) with
 | none => 0
 | some z => if k==(z%2==1) then z%256/2 else 0
def quoteP (f k : Bool) (m : ℕ) : List (ℕ × List ℕ) → ℕ
 | [] => 0
 | (i,u)::v => max (min 128 (amount (swap i f k) (flipM h w i m) u)) (quoteP f k m v)
def charge (D : Data) (f k : Bool) (q : Tile) :=
  memo q.a fun a => memo q.b fun b => memo q.m fun m => quoteP h w f k m (decks h w D a b)
lemma addQ (f k : Bool) (m : ℕ) (u v : List (ℕ × List ℕ)) :
    quoteP h w f k m (u++v)=max (quoteP h w f k m u) (quoteP h w f k m v) := by
  induction u with
  | nil => simp [quoteP]
  | cons i u ih => simp only [List.cons_append,quoteP,ih,max_assoc]
lemma shotQ (D : Data) (f k : Bool) (m i a b : ℕ) :
    quoteP h w f k m (shots h D i a b)=
    min 128 (amount (swap i f k) (flipM h w i m) (D (key h a b))) := by
  simp only [shots]
  cases D (key h a b)
  · rfl
  simp [quoteP]
set_option maxHeartbeats 700000 in
lemma chargeP (D : Data) (f k : Bool) (x : Pin n t) :
    charge h w D f k (p.patch h w x)=peak h w (oneway h D) f k (p.patch h w x) := by
  have e := p.fg h w x
  have r : (p.patch h w (p.gr w (p.fr h x))).a=
      vr 3 h (ax h w (p.b w x) (p.a h x)) := by
    rw [← e,← p.horB,← p.verC,axR];rfl
  simp only [charge,decks,memo_eq,addQ,shotQ,peak,ray,cap,
    show ∀ (q : Tile) (k : Bool), oneway h D k q=amount k q.m (D (height h q)) from
      fun _ _ => rfl,height,orientM]
  simp only [p.orientP,turnP,map8]
  simp only [Nat.reduceDiv,Nat.reduceMod,zero_ne_one,if_true,if_false]
  simp only [← p.af h _,← p.ag w _,← p.sideA,side]
  rw [r]
  simp only [← p.horB,← p.verC,hor,ver,bsR,axR]
  rfl
def tab (D E : Data) :=
  Law.mk (oneway h D) (oneway (h+1) E)
def tax (D E : Data) (k : Bool) (q : Tile) :=
  max (max (charge h (w+1) D true k (cutF h (w+1) q))
           (charge h (w+1) D true (!k) (dropF (w+1) q)))
      (max (charge (h+1) w E false k (cutG (h+1) w q))
           (charge (h+1) w E false (!k) (dropG (h+1) w q)))
def probe (D E V : Data) (a b m : ℕ) :=
  let q := Tile.mk a b m
  let u := tax h w D E false q
  ((u == 0) && (V (key (h+1) a b)).contains m) || Nat.blt u (tax h w D E true q)
lemma probeP (D E V : Data) (u : p.Exam (h+1) (w+1) (probe h w D E V)) :
    p.Covers (h+1) (w+1) (live (h+1) V) := by
  apply p.accept h w (tab h D E)
  intro x e
  have r := u x e
  have z (k : Bool) : tax h w D E k (p.patch (h+1) (w+1) x) =
      board h w (tab h D E) k (p.patch (h+1) (w+1) x) := by
    simp only [tax,board,tab,p.f0,p.f1,p.g0,p.g1,p.chargeP]
  unfold probe at r
  unfold judge
  simp only [patch] at z
  simp only [← z false,← z true]
  rw [Bool.or_comm]
  exact r
def semi (u z p i : ℕ) :=
  let y := slot z u (i/p)
  if y=0 then 0 else (y-1)*p+i%p+1
def ones (z : ℕ) :=
  let x := z-((z>>>1)&&&0x55555555)
  let y := (x&&&0x33333333)+((x>>>2)&&&0x33333333)
  let u := (y+(y>>>4))&&&0x0f0f0f0f
  u%255
def tight (d y i : ℕ) :=
  if i=0 then 0 else
  let b := slot y (d+32) ((i-1)/32)
  let j := (i-1)%32
  if (b>>>j)%2=0 then 0 else (b>>>32)+ones (b%2^j)+1
def vault (u g d c z m : ℕ) (r : ℕ → ℕ) (i : ℕ) :=
 memo i fun i =>
 memo (r i) fun v =>
 if v=0 then 0 else
 let b := slot z (d+c*(g+1)) ((v-1)/g)
 let y := (b >>> (d+c*((v-1)%g)))%2^(2*c)
 let x := y%2^c
 (m >>> ((b%2^d+x)*u))%2^((y/2^c-x)*u)
def thin : ℕ → List ℕ → List ℕ
 | _,[] => []
 | z,m::l => if z=0 then [] else
   if z%2=1 then m :: thin (z/2) l else thin (z/2) l
def flagged (r : ℕ) : ℕ → List ℕ → List ℕ
 | _,[] => []
 | z,m::l => if z=0 then [] else
   if z%2=0 then flagged r (z/2) l else
     (256*m+(256-(z%2^r)/2-1))::flagged r (z>>>r) l
def freeD (r : ℕ) (V : ℕ → ℕ) (i : ℕ) :=
  memo (V i) fun z => block r (z%32) (z/32)
def subD (r : ℕ) (V : ℕ → ℕ) (L : Cloud0) (i : ℕ) :=
  memo i fun i => memo (V i) fun z =>
  if z=0 then [] else thin z (L (i%r) (i/r))
def bids (r : ℕ) (V : ℕ → ℕ) (D : Data) (i : ℕ) :=
  memo i fun i => memo (V i) fun z =>
  if z=0 then [] else flagged r z (D i)
def filled (r e c h : ℕ) (L : Cloud0) (V : ℕ → ℕ) (i : ℕ) :=
  memo i fun i => memo (V i) fun z =>
    if z=0 then [] else
    let l := L (i%r) (i/(3*r))
    (block (c+e) (z%32) (z/32)).map fun m =>
      (l[m%2^c]?.getD 0)+(m>>>c)*2^(e*h)
def hashN (a b p n d z i : ℕ) :=
 (b*i%2147483647+slot z d (a*i%2147483647%p))%n
def hn := (hashN 660752767 1206674460 293 1128 10 0x29d010203c01d0fd14070b9000003040001801410360000000c04020040534e1f07f9d9580581a0205f1741f0300f020090c0440e46014c0104c040283c4cc0b00000438080581b0081a2200e04d3602c0f004ec3740805406531614852100019000840347446c1c0742e12c00020bc004500140532c02000060040a01011004231281803c2700004138080241e0281000c0f0010b0b003030290381f0446e0b0002785200c1c0f417034002d4360043f024270744600c2c004370d8001ec0e024012140502412170440a40a0100000011020090d4000180316c03000010f42c0100200c1b0f0621048304043000000a00702c0000c030b0140002e004050308008c0016c18020000000419039039110005409000114630402405004020091b8140bc030400002803010000d4020000004c0612c2e0080104c150ac0a0300b004010a02c300160781f03800008070e00702809000090045c064100e0270040f03c14058020000a0ac0c0000800400)
def hnA := 0x11645a7900000001d57d2017bdf6799e5851d797a9ee1df37ddf279df8858000000079df6739fa7edfb7e5ff7c9e77d9ce7d1f57c9e17f9fe7c5ec781f0849e37c9e27bde67c6197dde4799f07e5fb83df26fdf37d9ec559cee1dfd7c2047a9d47a5194729481dfa799f17f20183df075dfd7e2047c61679ad7512b880610865f37d1ec7f1f17bd33980a87b20d75df57e9f56992ee1de87f9ef84abe145fd7c1ef78dfd811f57c9fb84df4751ee7d5e97cdf57e20b7d1fe7c9f97d5f87de017d9f37a60b7f21979de1799f77f1f27ba04835f77320d7e6047b2007f9ef7a5fc7b1e87e9e97d5e57b1d57d1d481dfa799fd7cdf87c9ec87dd987a01789dc7a5f67c9fb819f884e07741ef831fb805f57d1ef7c6006fc00000007b5f17f9e7795e06b760a5211782105ee180f1ef7ee0400000001ec799e9815ff799e683de37c1d678df2861f57ddfc7ca00829dd805fe76a2adda49819f87a5f17aa1679de1798000000000000002197e9d77d5fa7d5ff81a0a829fa895f57e5f2805d87c800000007c5e47980000000765f26fdef7b1f57d5be835f07d1ef7b9fe78dfc7c5ef7e1e97d40000000831fd7a6037b1bc7cdbe835de7ea257a1f6805f77ddf27c9fc805e981a0a7d5f478e0279a2b805e1799f97a2047d5f37d5f37d1e37cde77c9dd7f2197a1f2805f57cde07c1ee7bdfc7ea07ad6e8ae201829fe7ddfd811fc799e97d1f17a5f17d9ef79df47e1f77f20a7c1f87d51b522dc7c5f47fa06a983f00000001fd781c5789ca78df57ce0480602859ed742137ddf47f800000007e9fd7d5f17d5f885de275df17a5e600000001f37c9fb81b2ec85fb7921679e02859fb811f8000000021b7f9e37c9f27ec000000076dfc721f7859e6ad5882a2007a9ef7c9f67ed136c0d87adf87bdf1819ce7ddef799e27be137a5fe73ab5980a879de782a097c9f27cdf4806929486f7edec6fdf7801fb7e9e4835f67f2017c5e3841ed7b5d47cdf88aded765f2809d978df57e5f2859fe78dd9771f57a1ea7bdfb7b5d47bdff7c9f17a5e6819f884df97d9e682dd4841e679a2b7d5f87e1fd801ec7ca177a5f57e1fe735ea78dea87a137e9dc81de7771cb00000001ef7b1e9745e275df87ee1f7d1f57ee097aa0a83dca805f37c1f5809e481dfb7c1f57ddf77ca06779c5799e481dbe1ca4976dce84dfd801ec7b9ff72df77b20a7edd8031fc835d7745e87e1ee761fb79e0e6e5f77b9e67e5fb81206771e980e1475ddc7ee017b9c6835f379df27de18721f67cde97ca187d5f77621f7bdf7859fb752197e9f57a5de7a1e37d1f77d5fa841fb7b1f97d60770a017b9e4835fb7ce0479dec7c9f1785da7de0776a017a9da7ede4859f27edfb7a9fa805fa7de1f7c9f17bdda759dd73e0a805fa7d1d1789dc7a5f17d1f87ddf87e133ba2b881dfe7f9ed7ddfe82a047a64222a9181e08865f57d1ec77df67c9fbe02347be047b1f97de167f5f87bdd782210558aa745f77fa1645ad29e5f380dec8020a776057f9fe7cdf5812d7ad2a07e5e8811ed799dab55b0361ee7b5fb78dff799fb78a0a7fdf97c9f97d9e679a0775df36fa0d7c1f57d5d27f9e355b3e745eb801ec819ef84e9286b8778dee799fa791d746ed0a51f07ee1f7c5fc7c9f17320d7d9ee7d5e77d1fe7e9f57a60c7ade985de87e1f982a167cdfa7e1ff809da7ddf57e000000007d60e7f9f17a9fe7d5f4805f17e5e67a606829d77821085e007e1fd7d1fb7cdf87f9fd7c5f27c9ec87df17e1e97e1d678d33620a87b9c27ee922a9d17a5ec7b1eb7c5f27d2067a5f579df2819ec7edfb7e1e97b61486615812047c5ef799f1801fb7fae61bddd7f2197d5f57e1f47e1fb7c6108a1d1801f800000001f6745e97d213776017d1fe7ddec781f27fa0779e1e87df47c9f57b60c76a097d00c8060182a1982a017dde1769fb831da7b5fb751d9831f500000002057fde682dfc7c9d97e1d77c9f17bdf57e22b7c1f07d5f17a9fe7cdf37d5fb881f578e2284e0f771f57c5ec829f6789fb7e9e972df77d1f57be007d5f7819ce76e1a84df77b1fb845f4776097fa0aad500ae2017d9ce7ddea7f9aad9a797d9f97d5f77f201829e878deb7cdf8805da6e5fe7ea017aae61bded7e1e946da0331dd841e37c5f77c9fc7bdf57d9eb7d5fb7edd47c5fc7c9f57e1f57ea04835f27a1fb805ec7c9f78422877dfe82acd522dc00000001ff871e3a4b3e745ff809da79dd8865f57d9ec7d6087c9f57d9f28a872926017e2168492a145e5851d7771fd7a5e9809da7d5be835fe83201771fb805f07a5f57ddf979a42aeb8762a9ee1df57c9fb7592a145f77d9ef81e26805f67a1fb81a1e78df67b1d17d1f272df77b1e07a9d47a60079a1300000001e67d2197ae0d7b20c7ee017d9f27760a739e379dca87de879a137c9fd7d5f07c6017d9f67ee062eb217b9e475ddb802137edf4781ef7ee047b5fc7edf27d5f5a49cee1dfd821c57f5d28adeb74a2b7d5f87f9f77a9fe79dfe76ad74d2a07ee14865136c0d87dde3841f9811ec7b9d17bdf4819e97bde8811f87e1f5789420fde17e9e6809f1866cdb42947b5e77cad245a798361a84df6861f575df4775f87b9ef79e0a7f9ff871e37c5ee799df7d00c785c280400000007d9f17bde675de97e1ef7eded7c1f57ede6769f77a1bf7b5e6769eb7c5f27c9f27bed28c8cf7c5f57e1ee7d1d179a0775df27e5f57bdfc7d5e780a1679df07e1de7ba257d9f67bdf67b21f7edfc7ede9809da80a0481dfb7e1e97d5fa7e1fe87a137de16799f3781f278dea7f91b522dc7d9ec87ecd920cc79a0481df27cde97c5fd812027a1dd8fb669e5fb805f27edd084de67de1978dfd811ed792167e9ee81df67d9dd82e1078de8829dd7ddcc835e37f9fe7d5f07e1e189a01815ee799ff7bdf27f1f97d5f982a167d9f97d5f37e1f57e1d378de97f9ce7d1f67a5e97421c7bdff7ca065083f7c5ec7edf17a1fb7e5ec7d5f17b201815d2895ee7ea077ae08715f17d9ef7e9f57bc00000007d5f88ade7761f27aa1e84dfa71a0d8162284dea772017cdf3811f37e5f276a12775fa7ea077c9f47d5ee7d5e97da187d5e27f1fb7bdfd7b2097d9f27d5f5781e388a137cde57b000000007d5f37d539b72dc7b5e2829fa745ef7b9fb7ed33402b878dff799f87b9ef7c9e27be0283de37ce0e7f8000000000000001f97ee047cdfa7e1ed7421379e108658aa7b87809f4865ec7bdf57ba107eddd841e37cdf67ca0d80213835d87d60d7f1c87c5f87e1dd811c87ede77c9eb7d1fb7b1f17bdf484ddd7cdf3781fa7f9e3805e7829ed7f1bf7d9fd7d5ff7f1ec7e9f487e0281dd7865de805fb721f5775e4721e17e9e67c5ec781ea832017e1e97d5fa7d5efb55b0361e2879e37c9f57d5f97f1f582e1078df57ddf27c9f37a5f87c6017b5ec6fe0275de97d1fd87dfa7820d789f87a5e374a2578dd2895f47f61f7e5f1859e27e2137c9ed7edde811e97ddf48adf67edfb805d8865ef7f5ec7ade0715f27b9f574de4811f07bdfb7ddf87a5ee7adf577614841f17621f815ea7fa0a7ba25b36d0a51e37e9e67ddc87a5fa772077c5d887e0187a1f7ba177bdf27d9ef7fdfe73a0b811c882dec7c9ef7c6167bdf6799f77a5e67d1e97edf77d5f87b1e67a539432dc81dea7f9db761f57c5e4799f67d1f57ea027a5ff7f9ce7d1f272dee7720780602859f5781f2865fa75df97f5ec789ec7edf57c1f57fdec7b1fa709fb7d9f57d5a6aeb877d1f57c9fb765f27b1fa81df27c9dd789f87a5f27aa077d1f17a61b7a9e3819f87a6017f1f27cdf37d5fb799da7fae61be02801dd7a9fa805fa809e97c9ee7d5fb7ddfe7d9f27bdf97b1e97b7808d1db7b1c846e48331f67f1d17c1e97d5fe751e97c618722057f6047d9ec805fd835ec835ce84df5839fe79dde7f9f97f5ec7ddec7edf37d9ec819de716027d1dd7be047b1d1789d7805f87e1f67b5fb7b9c6835e675de9859fe78df27a1fb7c9eb7d60180de07dde3841f77f604819ca78e01771cb7d9f57d5ed881f5785d07bde67d1dd7ae007b1ff8621c7c5fe859f1721e97ce0e7f9eab986f46ed0a51ef82a1679ddc72d7b7403c765f26fdfb831da7b5e47e20b7f2197c1f37d5e27e213805f47e1df7c9f273dfa75dee7de1f79e01829ed721f57ede47e1d3812047c606739f1861c879a028adef82a167b9e0835e7759fe779ce78de77e1f8805f6739dd752107e9ed7edf17ddf27dde9799e7769b97b9f57bd569486f7b60c769f17b1fb7b9f57bded811f87ea0475e01795e07ddf07e1e17a9fe7cdf27cacd680cc00000001f2745e97e1f97edf97fdf283df26fde67a1dd7b9ee81dee7d20182a1a78e6d8603c85de275ded8400c7b9dc81df77d9ef7d5f5811f77b9e67b9e972e01759fe7c607769fe751e900000001e27d2077e21278de2779c5749fe78eafb72dc7f1fa81dec835d755a1ae1c0000000829e878df27b1d1785e0866067f1fb7ddd88a0000000082de4721f1762287adf8811f17b9e679e03781f579df27e6007d5f37e9f57c5fd811fa7c61f7d9ea81dfb7f1bf7a618871ed7ce048fb669e5ef7b1e97de06739f37d1f27edf47be0d841f57e21578dfd85a2b7b5e282a0080a137e9c6835df7aa0a7ba027a60f87a017da067edde791e97ba027a65ea7b87799d978df6789ef7e9d87edf27f1d1809f7866057e9e68162284de880a136fb76925e22eb217a5f97c9e1741ef8ec88a51fd7d5f87cdf87e23bd829480a0775dede0234459b633ded7600c775f47fad2b4a797b5f47824222a9182e14841ed752197b9f487dd97c1d744544ae1f77a1fb80a028add972a019092ee1df37c1f87d9e27be0e759dd7e1f47bdf47e1fb7be007d5fb765f27ef808d2007e9e9abd0cb71fc799e97c9ec8060d802137e5ec7a5f87c1f57adf46fdf27d9dd73dfa75ded7c1f5805e1799fa7d20173dde805f7721e977a1a78df67b9f59b5d00f1dc7ade9795ec6f1fe87a137edfc7edf37d5e081dd07bdf9801f57d5f47ca007da0180e1475e07782197dde4799114d2a07e9ea78df87d5f5835ec721e6801dd7d5f37e1e27be13795ec6f1e182219829e47a5f17320d7c5c87a5ee899fb775ec7c9f57ddf27f5f17c9f580dec7f9dc804000000000000001eb85a2b7a61c78c00000007ee10031f67c5ef00000001e7759fe7d1f57ed19472947ede2829ee7f5f583df875ecf472946ab669e5f3821f27c21578df17c1f86b488a5206771e97ea267edf57e9f87c5fc829f47d9e976e0084df17d22b801f2805de7a1e3000000020f831f58060e6e6137d2017d9fe81ed26d8cf78b2ec85ee7c61f735fe78da622a917b6017ca01759fe7e1fb87df17a1bf7d1f27d40000000b3d1ca51168c8cf805dc72dfa85def7d1e97ec000000075abe145f17e1e9809d77a400000007e9e0835e9871e37d5f27ca11822107e9ff72e007e9e97e1f37d5f47ddf57edf3811ee811d7000000000000000a4a521bdec7ea077ddf87a5f685de9815d2896067d2077edd084df37ddf2805de7f9fa7adf57f5db7b1f7861c800000002067be137fe0682911a92b87a1fa7a5e77f1f2806107c9ff7421c7b5f3811f07de017c9e27eded7d1efb3548b71e97bdf2805f8859f57d9ec7d9e87edf77621f7adf07bd11ad2a07ddf47e1ef7a2047cdf37e1eb7c20400000001ed7e1e97ca067ede2a983f7addb7b00000000855e4811f07ee1fb5ea4ae2037b1bc805ca87d569486f7edf17f9fb7c1f57b9ea78df37e1fe7ddea859ed792167cdf27ee057f6047ddec805f37e22b79e107c9e8829dd7f9fa805f1859e67c5e3841f7801bf775fc7c9e77a9da7b5fc7edf37e9f5789de715f07b9ef7cdf47bdee7820d805f07e1eb7d5f87cdf97c9fc835d779df8859ed765f27c1d378ddb841f583a12775ec7c5ef7c5f47d5a622a917f5f46fc0000000
def aim5 (a b : ℕ) :=
  let x := key 5 a b
  let y := key 5 (xs 5 a) (ys 5 b)
  let v := slot hnA 30 (hn (min x y))
  let z := fun i => ((v>>>i)%1024:ℕ)-(500:ℤ)
  let r := if x≤y then (1:ℤ) else -1
  Vec.mk (z 0) (r*z 10) (r*z 20)
def dart (q : Tile) := aim5 q.a q.b
def flies (q : Tile) : Bool :=
  let u := dart (cutF 5 5 q)
  let v := dart (dropF 5 q)
  decide (u.x%3=1 ∧ form u≤478934 ∧ act (X (q.a%3)) u=sm 3 v)
def chart (a b : ℕ) := every 8 fun i => flies (orient 6 5 i ⟨a,b,0⟩)
def screened (D : Data) (i : ℕ) :=
  memo i fun i => if chart (i%729) (i/729) then D i else []
lemma oriAB (h w i a b m : ℕ) :
    flies (orient h w i ⟨a,b,m⟩)=flies (orient h w i ⟨a,b,0⟩) := by
  unfold orient map8
  split_ifs <;> rfl
def ruler (x : Pin n t) := dart (p.patch 5 5 x)
def Travels (v : Pin n t → Vec) := ∀ x, act (X (p.d x)) (v x)=sm 3 (v (p.F x))
set_option maxHeartbeats 400000 in
lemma axisP (D : Data) (c : p.Covers 6 5 (live 6 (screened D))) :
    p.Travels p.ruler ∧ ∀ x, (p.ruler x).x%3=1 ∧ form (p.ruler x)≤478934 := by
  have e (x : Pin n t) : flies (p.patch 6 5 x) := by
    obtain ⟨i,l⟩ := p.minimize 6 5 x
    let y := p.turnP 6 5 i x
    have a := c y l
    have r : chart (p.a 6 y) (p.b 5 y) := by
      simp only [live,screened,memo_eq,height,patch] at a
      split at a
      · rename_i g
        have h : p.a 6 y<729 := p.aB 6 y
        simpa only [Nat.add_zero,show (3:ℕ)^6=729 by decide,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt h,
          Nat.mul_add_div (by decide : 0<729),Nat.div_eq_of_lt h] using g
      exact (List.not_mem_nil a).elim
    have f := everyP r i i.isLt
    rw [← oriAB _ _ _ _ _ (p.hueMap 6 5 y)] at f
    change flies (orient 6 5 i (p.patch 6 5 y)) at f
    unfold y at f
    rw [p.orientP,p.inverse] at f;exact f
  have q (x : Pin n t) : (p.ruler x).x%3=1 ∧ form (p.ruler x)≤478934 ∧
      act (X (p.d x)) (p.ruler x)=sm 3 (p.ruler (p.F x)) := by
    have g := e x
    have z : cutF 5 5 (p.patch 6 5 x)=p.patch 5 5 x := p.f0 5 5 x
    have r : dropF 5 (p.patch 6 5 x)=p.patch 5 5 (p.F x) := p.f1 5 5 x
    have j : (p.patch 6 5 x).a%3=p.d x := headD (k:=5) (f:=fun i => p.d (p.F^[i] x)) (p.dl x)
    simpa only [flies,decide_eq_true_eq,z,r,j,ruler] using g
  exact ⟨fun x => (q x).2.2,fun x => ⟨(q x).1,(q x).2.1⟩⟩
lemma thirds {d : ℕ} {v w : Vec} (hd : d<3) (e : act (X d) v=sm 3 w) :
    v.x%3=w.x%3 ∧ (3∣v.x → 3∣v.y-v.z ∧ 3∣w.y+w.z) := by
  interval_cases d <;> simp [X,rot,flip,act,sm,neg,dot] at e <;> omega
lemma shave {u v : Pin n t → Vec} (a : p.Travels u) (b : p.Travels v)
    (h : ∀ x, (u x).x%3=1) :
    ∃ y, p.Travels y ∧ ∀ x, sub (v x) (sm ((v x).x%3) (u x))=sm 3 (y x) := by
  let w := fun x => sub (v x) (sm ((v x).x%3) (u x))
  have f : p.Travels w := by
    intro x
    dsimp only [w];rw [act_sub,act_sm,b x,a x,(thirds (p.dl x) (b x)).1]
    simp only [sm,sub];congr 1 <;> ring
  have g (x : Pin n t) : 3∣(w x).x := by
    change 3 ∣ (v x).x - (v x).x%3*(u x).x
    rw [Int.dvd_iff_emod_eq_zero,Int.sub_emod,Int.mul_emod,h];omega
  let y := fun x => Vec.mk ((w x).x/3) ((w x).y/3) ((w x).z/3)
  have q (x : Pin n t) : w x=sm 3 (y x) := by
    obtain ⟨z,r⟩ := p.fsurj x
    have m := ((thirds (p.dl z) (f z)).2 (g z)).2
    rw [r] at m
    have j := ((thirds (p.dl x) (f x)).2 (g x)).1
    have l := g x
    dsimp only [sm,y]
    generalize w x=t at *
    cases t;simp only [Vec.mk.injEq] at *; omega
  refine ⟨y,?_,q⟩
  intro x
  have l := f x
  rw [q,q,act_sm] at l
  generalize act (X (p.d x)) (y x)=r at *
  cases r;simp only [sm,Vec.mk.injEq] at *;omega
lemma forceU {u v : Pin n t → Vec} (a : p.Travels u) (b : p.Travels v)
    (h : ∀ x, (u x).x%3=1) (x : Pin n t) (c : Vec) (e : dot c (u x)=0) :
    dot c (v x)=0 := by
  have g (j : ℕ) : (3:ℤ)^j ∣ dot c (v x) := by
    induction j generalizing v with
    | zero => simp
    | succ j ih =>
      obtain ⟨y,r,s⟩ := p.shave a b h
      have d := congrArg (dot c) (s x)
      have f : dot c (v x)=3*dot c (y x) := by
        simp only [dot,sub,sm] at d e ⊢
        linear_combination d+((v x).x%3)*e
      rw [pow_succ',f]
      exact mul_dvd_mul_left _ (ih r)
  by_contra z
  let k := (dot c (v x)).natAbs
  have l : k<3^k := Nat.lt_pow_self (by decide)
  have q : (3:ℤ)^k ≤ |dot c (v x)| := Int.le_of_dvd (abs_pos.mpr z)
    (by rcases abs_choice (dot c (v x)) with e|e <;> simpa [e] using g k)
  have d : (k:ℤ)<3^k := by exact_mod_cast l
  exact d.not_ge (by simpa [k] using q)
lemma shorter (x : Pin n t) (clean : Clean x.v) (l : 478934<n)
    (u : Pin n t → Vec) (a : p.Travels u) (h : ∀ x, (u x).x%3=1)
    (small : form (u x)≤478934) : False := by
  let v : Pin n t → Vec := fun x => x.v
  have b : p.Travels v := fun x => (p.ha x).2.1
  have py := p.forceU a b h x ⟨-(u x).y,(u x).x,0⟩ (by simp [dot];ring)
  have pz := p.forceU a b h x ⟨-(u x).z,0,(u x).x⟩ (by simp [dot];ring)
  simp only [dot,v] at py pz
  have p0 : x.v.x≠0 := by
    have := x.res;have ht := p.ht
    unfold hv at *;omega
  have pos : 0<N x.v := by
    simp only [N,dot]
    nlinarith only [sq_pos_of_ne_zero p0,sq_nonneg x.v.y,sq_nonneg x.v.z]
  obtain ⟨k,r⟩ := Ham.clean_dvd (a:=(u x).x) (n:=x.v.x) clean pos
    (dvd_mul_left _ _) ⟨(u x).y,by linarith⟩ ⟨(u x).z,by linarith⟩
  have z : k≠0 := by have := h x;rw [r] at this;intro e;rw [e] at this;simp at this
  have eq : u x=sm k x.v := by
    cases e : u x
    rw [e] at r py pz
    simp only [sm,Vec.mk.injEq] at *
    refine ⟨by rw [mul_comm,r],mul_left_cancel₀ p0 ?_,mul_left_cancel₀ p0 ?_⟩
    · rw [r] at py;linarith
    rw [r] at pz;linarith
  have high : form (u x)=k^2*n := by
    calc
      _ = k^2*form x.v := by rw [eq];simp only [form,sm];ring
      _ = _ := congrArg (k^2*·) x.nrm
  have kl : 1≤k^2 := by have := sq_pos_of_ne_zero z;omega
  nlinarith only [l,kl,high,small]
structure Rack where
 n : ℕ
 atN : ℕ → ℕ
 slotN : ℕ → ℕ
def slim (U : Rack) (d : Data) (i : ℕ) :=
 memo i fun i => memo (U.slotN i) fun j =>
 if j<U.n ∧ U.atN j=i then d j else []
def fromU (n : ℕ) (U : Rack) (L : ℕ → ℕ) (i : ℕ) :=
  slim U (freeD n L) i
def rf (n : ℕ) (L : ℕ → ℕ) (x : ℕ) :=
  memo x fun i => block n ((L i)%32) ((L i)/32)
def stepPick (f : ℕ → ℕ → Bool) (w a b : ℕ) :=
  memo b fun b => !(few w b) || (memo a fun a => f a b)
def issue (byF : Bool) (f : ℕ → ℕ → Bool) (j : ℕ) :=
  every 8 fun r =>
  let u := orient h w r ⟨j%3^h,j/3^h,0⟩
  if byF then every 3 fun d => stepPick f w (u.a+3^h*d) u.b
  else every 6 fun d => stepPick f (w+1) u.a (u.b+6^w*d)
def latest (byF : Bool) (U : Rack) (f : ℕ → ℕ → Bool) (j : ℕ) :=
  memo (U.atN j) (issue h w byF f)
lemma takeLow {x : Pin n t} {f : ℕ → ℕ → Bool}
    (u : stepPick f w (p.a h x) (p.b w x)) (l : lowest h w (p.patch h w x)) :
    f (p.a h x) (p.b w x) := by
  simpa only [stepPick,memo_eq,p.fewP h w x l,Bool.not_true,Bool.false_or] using u
lemma showBoth (r a b m : ℕ) :
    let q := orient h w r ⟨a,b,m⟩
    let v := orient h w r ⟨a,b,0⟩
    q.a=v.a ∧ q.b=v.b := by
  unfold orient map8
  split_ifs <;> exact ⟨rfl,rfl⟩
lemma ticket (D : Data) (U : Rack) (u : p.Covers h w (live h (slim U D))) (x : Pin n t) :
    ∃ j, j<U.n ∧ ∃ i : Fin 8,
      let y := orient h w i ⟨U.atN j%3^h,U.atN j/3^h,0⟩
      y.a=p.a h x ∧ y.b=p.b w x := by
  obtain ⟨i,l⟩ := p.minimize h w x
  let y := p.turnP h w i x
  have a := u y l
  simp only [live,slim,memo_eq] at a
  split at a
  · rename_i f
    refine ⟨_,f.1,i,?_⟩
    have g : height h (p.patch h w y)%3^h=p.a h y := by
      simp [height,patch,Nat.mod_eq_of_lt (p.aB h y)]
    have e : height h (p.patch h w y)/3^h=p.b w y := by
      simp [height,patch,Nat.mul_add_div (show 0<3^h by positivity),
         Nat.div_eq_of_lt (p.aB h y)]
    dsimp only
    rw [f.2,g,e]
    have s := showBoth h w i (p.a h y) (p.b w y) (p.hueMap h w y)
    rw [← s.1,← s.2]
    change (orient h w i (p.patch h w y)).a=p.a h x ∧
        (orient h w i (p.patch h w y)).b=p.b w x
    unfold y;rw [p.orientP,p.inverse];exact ⟨rfl,rfl⟩
  exact (List.not_mem_nil a).elim
lemma issueF (D : Data) (U : Rack) (u : p.Covers h w (live h (slim U D)))
    (f : ℕ → ℕ → Bool) {d s : ℕ} (e : U.n≤ s*d)
    (check : parts (latest h w true U f) U.n d s) : p.Laws (h+1) w f := by
  intro x l
  obtain ⟨j,r,i,b⟩ := p.ticket h w D U u x
  have y := partsP e check _ r
  simp only [latest,memo_eq,issue,if_true] at y
  have a := everyP (everyP y i i.isLt) _ (p.dl (p.F^[h] x))
  apply p.takeLow _ _ _ l
  rw [b.1,b.2,← show p.a (h+1) x=p.a h x+3^h*p.d (p.F^[h] x) from growD _ _ _] at a
  exact a
lemma issueG (D : Data) (U : Rack) (u : p.Covers h w (live h (slim U D)))
    (f : ℕ → ℕ → Bool) {d s : ℕ} (e : U.n≤ s*d)
    (check : parts (latest h w false U f) U.n d s) : p.Laws h (w+1) f := by
  intro x l
  obtain ⟨j,r,i,b⟩ := p.ticket h w D U u x
  have y := partsP e check _ r
  simp only [latest,memo_eq,issue,Bool.false_eq_true,if_false] at y
  have a := everyP (everyP y i i.isLt) _ (il (p.G^[w] x))
  apply p.takeLow _ _ _ l
  rw [b.1,b.2,← show p.b (w+1) x=p.b w x+6^w*(p.G^[w] x).i from growD _ _ _] at a
  exact a
end Web
end Tilt
end PowerEight.Fan.Lane
namespace PowerEight
def Rep (n : ℕ) (s : ℤ) : Prop :=
  ∃ x y z w : ℕ, y ≤ z ∧ x^2+y^2+z^2+w^2 = n ∧ 2*(x:ℤ)+y-z=s

def Cone (n : ℕ) (s : ℤ) : Prop :=
  ∃ A B W : ℤ, 6*(n:ℤ)-s^2=2*A^2+3*B^2+6*W^2 ∧
    3 ∣ A+s ∧ B%2=s%2 ∧ 0 ≤ 2*A-s ∧ 2*A-s ≤ 3*B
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

def Good (n c : ℕ) : Prop :=
  ∃ x y z w : ℕ, y ≤ z ∧ x^2+y^2+z^2+w^2 = n ∧
    ((c:ℤ)*(2*x+y-z)=0 ∨ ∃ j : ℕ, (c:ℤ)*(2*x+y-z)=8^j)
abbrev Coeff (c : ℕ) := c=1 ∨ c=2 ∨ c=4
def required (c : ℕ) : ℤ := if c=1 then 1 else if c=2 then 4 else 2

lemma good_of_rep {n c : ℕ} {s : ℤ} (h : Rep n s)
    (ht : c*s=0 ∨ ∃ j : ℕ, c*s=8^j) : Good n c := by
  obtain ⟨x,y,z,w,hy,he,rfl⟩ := h
  exact ⟨x,y,z,w,hy,he,ht⟩

variable {t : ℤ}
lemma adjust {x : ℤ} (ht : t%3 ≠ 0) (hx : x%3 ≠ 0) :
    ∃ u : ℤ, u%3=t%3 ∧ (u=x ∨ u= -x) := by
  by_cases h : x%3=t%3
  · exact ⟨x,h,Or.inl rfl⟩
  · exact ⟨-x,by omega,Or.inr rfl⟩

namespace Fan.Lane

lemma arrange {v : Vec} (hc : Clean v) {m : ℤ} (hn : N v=m)
    :
    ∃ x y z : ℤ, Clean ⟨x,y,z⟩ ∧ x^2+y^2+z^2=m ∧ y%2=z%2 := by
  have e : v.x^2+v.y^2+v.z^2=m := by simpa [N,dot,sq] using hn
  have u : v.y%2=v.z%2 ∨ v.z%2=v.x%2 ∨ v.x%2=v.y%2 := by omega
  rcases u with a|a|a
  · exact ⟨v.x,v.y,v.z,hc,e,a⟩
  · exact ⟨v.y,v.z,v.x,fun p h g => hc p h ⟨g.2.2,g.1,g.2.1⟩,by linarith,a⟩
  · exact ⟨v.z,v.x,v.y,fun p h g => hc p h ⟨g.2.1,g.2.2,g.1⟩,by linarith,a⟩

lemma choose3 {x y z t m : ℤ} (h : x^2+y^2+z^2=m) (hm : m%3=2)
    (ht : t%3≠0) :
    ∃ i j k : ℤ, (i=x ∨ i= -x) ∧ (j=y ∨ j= -y) ∧ (k=z ∨ k= -z) ∧
      (i+j+k)%3=0 ∧ (j-k+t)%3=0 := by
  have a := sq_three x
  have b := sq_three y
  have c := sq_three z
  obtain ⟨r,u⟩ | ⟨r,u⟩ | ⟨r,u⟩ :
      (y%3≠0 ∧ z%3≠0) ∨ (x%3≠0 ∧ z%3≠0) ∨ (x%3≠0 ∧ y%3≠0) := by omega
  · obtain ⟨j,v,w⟩ := adjust ht r
    obtain ⟨k,v',w'⟩ := adjust (t:= -t) (by omega) u
    exact ⟨x,j,k,.inl rfl,w,w',by omega,by omega⟩
  · obtain ⟨i,v,w⟩ := adjust (t:= -t) (by omega) r
    obtain ⟨k,v',w'⟩ := adjust ht u
    exact ⟨i,y,k,w,.inl rfl,w',by omega,by omega⟩
  · obtain ⟨i,v,w⟩ := adjust ht r
    obtain ⟨j,v',w'⟩ := adjust (t:= -t) (by omega) u
    exact ⟨i,j,z,w,w',.inl rfl,by omega,by omega⟩

lemma init (three : Three) {t m : ℤ} (ht : t%3≠0) (h0 : 0 < m)
    (hm : m%3=2) (hp : m%4=1 ∨ m%4=2) :
    ∃ v, Clean v ∧ form v=m ∧ v.x%3=t%3 := by
  obtain ⟨u,hc,hn⟩ := primitive three (n:=m.toNat) (by omega)
  rw [Int.toNat_of_nonneg h0.le] at hn
  obtain ⟨x,y,z,hc,h,hy⟩ := arrange hc hn
  obtain ⟨i,j,k,hi,hj,hk,h3,g⟩ := choose3 h hm ht
  have H : i^2+j^2+k^2=m ∧ j%2=k%2 ∧ Clean ⟨i,j,k⟩ := by
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> rcases hk with rfl|rfl <;>
      refine ⟨by simpa using h,by omega,?_⟩ <;> simpa [Clean,Dvd] using hc
  obtain ⟨e,f,q⟩ := H
  let A := (j-k)/2
  let B := (i+j+k)/3
  let W := (j+k-2*i)/6
  have a : 2*A=j-k := by unfold A;omega
  have b : 3*B=i+j+k := by unfold B;omega
  have c : 6*W=j+k-2*i := by unfold W;omega
  have X : i=B-2*W := by omega
  have Y : j=A+B+W := by omega
  have Z : k= -A+B+W := by omega
  refine ⟨⟨A,B,W⟩,?_,?_,by dsimp;omega⟩
  · intro p h r
    apply q p h
    simp only [Dvd] at r ⊢
    rw [X,Y,Z]
    exact ⟨dvd_sub r.2.1 (dvd_mul_of_dvd_right r.2.2 2),dvd_add (dvd_add r.1 r.2.1) r.2.2,
      dvd_add (dvd_add (dvd_neg.mpr r.1) r.2.1) r.2.2⟩
  · rw [← e,X,Y,Z]
    simp only [form];ring

end Fan.Lane
def UpperS := ∀ n : ℕ, 2500000≤n → n%2=1 → ¬3∣n → (n%5=0 ∨ n%5=2 ∨ n%5=3) →
  ∀ c : ℕ, Coeff c → Good n c
namespace Fan.Lane.Tilt
def Last := ∀ {m t : ℤ} (p : Web m t), Web.Dark m t → 0<t → 14400*t^2< m →
    ∃ D : Web.Data, p.Covers 6 5 (Web.live 6 (Web.screened D))
theorem coneOK (q : Last) (three : Three) (n : ℕ) (l : 2500000≤n)
    (hn : n%2=1) (t : ℤ) (ht : 0<t) (h3 : t%3≠0) (u : t≤32)
    (f : split5 (6*(n:ℤ)-t^2)) : Cone n t := by
  let m := 6*(n:ℤ)-t^2
  have b : t^2≤1024 := by nlinarith
  have r : 14998976≤ m := by unfold m;omega
  have a := sq_three t
  have d := sq_four t
  obtain ⟨v,c,e,k⟩ := init three (m:=m) (t:= -t) (by omega)
    (by omega) (by unfold m;omega) (by unfold m;omega)
  obtain ⟨p⟩ := existWeb (n:=m) h3 f
  obtain ⟨i,j,_,g⟩ := both (v:=v) (by rw [e];exact f)
  let x : Pin m t := ⟨⟨v,e,by unfold hv;omega⟩,i,(g i).mpr (.inl rfl)⟩
  by_contra y
  have z : Web.Dark m t := by
    intro w w1 w2
    have h := sq_four w.y
    unfold hv at w2
    unfold m form at w1
    by_contra! no
    apply y
    have := abs_choice w.y
    have := abs_nonneg w.y
    exact ⟨w.x,|w.y|,w.z,by rw [sq_abs];exact w1.symm,w2,by omega,by omega,by omega⟩
  obtain ⟨D,good⟩ := q p z ht (by omega)
  obtain ⟨tr,g⟩ := p.axisP D good
  exact p.shorter x c (by omega) p.ruler tr (fun i => (g i).1) (g x).2
namespace Web
variable {n t : ℤ} (p : Web n t)
def z1 := semi 2 0xe1
def z2 := semi 4 0x90000876000000000543210
def z3 := semi 6 0xb40000000b0000000000000002ba80000000a400000289c00000269640000008e200086001f00000000000001e75c0006da6580000000000000000000000000000000000000000000000000000000000175950144c04910103ce00d30b2892001c61440c2001000000000
def z4 := semi 8 0xc3000000000000000000000000000000000000c200000000000000000000c10000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bfbe0000000000bd00000000bc0000000000000000000000000000000000000000000000bbba0000000000b900000000b80000000000b7b600000000000000000000b50000000000b4b30000000000b200000000b10000000000b0af00000000aead0000000000000000000000000000000000ac00000000ab00000000aaa9a800000000a7a600000000a5a400000000a3a2a10000000000000000a09f000000009e9d9c000000009b9a00000000999800000000979695000094009392000000000000000091908f000000008e8d000000008c8b000000000000000000000000000000000000000000000000000000000000000000000000000000008a8988000087008685000084830082000081807f0000000000000000007e7d7c000000007b7a7900007800777600007574007300007271700000006f6e6d6c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b006a69000068670066000065646300620061605f5e00005d5c5b5a000000595857005600000000000055540053520051504f004e004d4c4b4a00004948474600000045444300424100403f3e3d0000000000003c3b3a00390038373635000034333231000000302f2e2d2c2b002a29282726250024232200000000000021201f1e00001d1c1b1a00000019181716151400131211100f0e000d0c0b0a0908000706000000000000050403020100000000000000000000000000000000000000000000000000000000000000000000000000
def d11 := freeD 4 (vault 14 3 4 3 0xb5086c05b500 0x1530ca2070014a0354c32a10825530ca84209150a405 (z1 3))
def g11 := (vault 24 3 6 5 0x339781d4200056b56800 0x42060e1828300042060e182840c1c18102001040008205020010308181822002060608304020020608141000c1c1000e1000204003860814002000c2060008284020030408181820c10080004207040c30500042070a103000e181010a100030004104004206040c30400042060a101060e181000a10002000430200c1c0800e182030c1c0800c1c2840c1c0800c1c0800a181000c142000c141000c100800c10080 (z1 3))
def t11 := early 1 1 (test 1 1 seed (filterL 1 d11) g11)
def d21 := subD 9 (vault 16 4 4 2 0xb002c00ba827906fe0fa40 0x133a5e00ff01ff00fe07df02ebc8a103bf5d07001f (z1 9)) (zipF 1 1 (pull 1 1 d11))
def g21 := (vault 32 4 6 4 0x2000000800000208880060888016eeec022198000 0x1424302142c381102810016282801420200162828010281001628303082810000060838b040030a001028281102c3800c30a0e20200001c208080038804042080a28302041430a0c0828a000c20a101018204043081418080080058a0c0848800142c38316280806085080e0050804042090400488060830a0608508040430a (z1 9))
def t21 := early 2 1 (test 2 1 (zipF 1 1 (pull 1 1 d11)) (filterL 2 d21) g21)
def d12 := freeD 6 (vault 12 3 7 4 0x44184300008600010d8001eda8032994053f2806ba4c06662800 0x5b65512a92268095b22448055955112a91a490100b016d92248a0512102a532c90a46124089016d89225101008014c9024488659551244aa4490100b016ca92281408085b4c091a20075944302468a08095512aa24812404080b5a920100501653243024612408080c012450289204888 (z2 3))
def g12 := (vault 28 16 7 6 0x34d2082082082080007df7dde79e78dd34913461450a000 0xe181040e18500041038608144060c202840c1c5030c240040e2c501161c084141c0050c202840c2c1040c202840e28002101800510280020e180050e180050a0800a10185040a105861018580080800610180040e180040c20504142c2800c2828110282000c1c5030c240040c1c0850e185810c1c0850c1c5050c2810410185040e1810416185001028201142c2800e1858108080870c1c0841018585101850008085070a1058610180050c24084060038a000430b000430b0e18005040058a0e2c00204002880c202840c205820a04308040058a040058a0c202840e2008404145860e1800514202800c2c0040c200050c20005142c001142c0010c2838514201001420200 (z2 3))
def t12 := early 1 2 (test 1 2 (zipG 1 0 (pull 1 1 d11)) (filterL 1 d12) g12)
def d22 := subD 9 (vault 5 8 8 5 0xfde8d5186068e62b072ce402662d483146200d399b4dab38c0318a45ec4146000 0x4854b890002bea0913b184972d85527d5559144278ab479648a0f07fc7db8b7d53b97a3cfc1fd7e85495144feddde3aeddf0abe3d7fe376c4fc774c0e045eb9348ed5855f1e0ad6b7927bf77ae2aebe5e4dbb0ba6 (fun i => tight 6 0x26000000086460c05fc80d7effe57 ((z2 9) i))) (zipF 1 2 (pull 1 2 d12))
def g22 := (vault 28 8 7 5 0x1a82d01048c5e904a0e4030cdeb27ad23017bd62f724a4000 0x1c305851c403000a1000c2030284000421018400010008591080060d080830c00108901c406851840280203c201203020118402021a301051838504183800418340041c300050a1070c080c80c1a30104080880c1e300851840005041440c1a400051a403051838880020028c0008590000828c040020c1a44604204460218405041a405031838200184458218442001a305810010510203028222406041c402001a300051a30005081480d1838802080030c000869018388052030305000428d020020c000828d18443041c308011a403002044201204460520382002240684041080d0a1070c0400290040061004006100004311000420c04006101c308001c301041c301041c3028418341041c30500183880518388001c308000008710021030e18388020a10010080880d080058f0a1070c080050e080c011080050d080480c080809020200020a0058c0010311001080c0800690 (fun i => tight 5 0x7000000022230402fc4017a7fc06 ((z2 9) i)))
def r22_12 := bids 1 (vault 1 32 1 1 0x1ffffff8 0x1 (z2 3)) d12
def t22 := early 2 2 (test 2 2 (checkG 2 1 (pull 2 1 d21) (zipF 1 2 (pull 1 2 d12))) (probe 1 1 r22_12 (fun _ => []) d22) g22)
def d31 := subD 27 (vault 8 12 6 4 0x386422222222200c9554cccccccc02dccccaa8888620859999108440001bc9966666444003fff6e665d4c8400 0xf7fdefd307bb01ff3ee64d56eaf8b65bda028542a1177d03fe015ffd7f08be4901f5b298d7013f3e971dcf45eb2bf52fe53dc73e5a59fffe (z1 27)) (zipF 2 1 (pull 2 1 d21))
def g31 := (vault 28 12 7 6 0x3ceb6ceb95f6881430407ffeb7d103aba6796304000 0x1430180041068e1c302021a30500000840e000430c020010c020050e020050e1e38180020050e1e382801e38180020060e020050e020060e1e38200183828118340821c200011c300021c300021c302001e384821a3810018381001a381001c3c40318381001c302811838501183400218340021038002040c40c040c70c040470c020840e1e381001c34202000c60e060050c000450e000460e183c3001a30002040c40c1838182000450e1c30080040078e000868c183818218381821c3c302183c2811838200060848c1c3c280040078c1c300821e300821c300821a300021e300821c300821e300821a3000218382001a300021c3c080183818018381801c3c3021c301001c3c3021838082183400210380021a3030018382821c302031a303001a30302040c40e1a30300080048e000450e000450c1e38202182028218381001c3c30118381001a3818018383831c3c10018383821a381801c3c1001838082000870c1838082000870c18382811838501000850e000820e040c78c020870c001858f000850e1c301001c3c1801c3c180183830218383021c30401040030f1c30082040078c060858f040050e (fun i => tight 5 0x5800000301c400428e2060a1273d ((z1 27) i)))
def t31 := early 3 1 (test 3 1 (zipF 2 1 (pull 2 1 d21)) (filterL 3 d31) g31)
def d13 := freeD 8 (vault 8 12 10 7 0x3f6cbd29c2a2004c3ffaeecb5e6406ea50151401e2f1aefd79705c314e7cb0a00b57be39ed5190f59273e546003bfcedc5727c57ad151c2a2800eddb6e3b14223c66a8e95100000 0x1494534b28a4a4800815532aa8844006149454132b48a4a480a914b4514b4a8944a2a815544b2882208614945413302b48a884a48440ac15514aaa8422420715508b2a2888054322291312294884a4461552b08aaa290541081534b432b0ab4a8885444400800d15342b4aaa89454442a00a155452b1108b2aaa2904410b1554508b288804408814b33312310a8a4a09488844a20d14b4910b4a4944a2281453524aa8a5250444012a1553310a8a4a0844a4404a145353104aaa8524230915551331310a4a28a4a48440ac14535312504885244424032b13288848048440471555132aaa2888448440804b15550aa8448402a0800915552a8a4844a4200814532884432106145332313028a88443091555350a8a4422a71451302a888443230814b2b0b08b4884442400800b15523208a8854221202915514aaa284804804009154aaa4a28a4a48240091534b432b10aaa89444422a00c1554522aa8854221081554500aa8a300200815514a4a2a08a88804a24a15149412b10aa9444402aa14b3308b4884442400800a1554522a8221202715514aaa2848048040091554500aaa88a5420815149412b1108aa9444402ab153514324aa8a8854242014b15343250500aaa8542014a15488802a22514b2ab4b0a8a0944422200400c151412500aa8a5434249154aaa2802a08007154a88882802a2802814908b2aaa294444022914b08b490888044424024080400d151410500aa5461331310a4844a48444004a12b130ab0a8a0929044915145110500aa44048153452512aa50444012913330a8a4a088844a4404a1110900b290441071534531252104aaa8524404b13312a488484440713308b290888044328131292108b292884481453324aaa888525044401204c13288848048440471533325232112885244424024c1328884804844407 (fun i => tight 7 0x40000000077043e80008bd0240116cc99374fff8063edfffb ((z3 3) i)))
def g13 := (vault 28 12 9 7 0x1b32609cf1b263c70300eb7ee5b335e9cb93223030200ac64b95243e5c9112034303007a68a919c344c70d181c30300468d15f3a5eb95223e74b0b0000 0x200308020060f040060e1e38407000460e0c1c508000458e000430e0c0048e1e38400000440e1c284041c20380080030a000820e020050e020050e020020e0e18608000830f0c100090e18108000830f040060e1c343001e380801e38100000458e0004309020048e1e384071c284041c3c380080030a000820e103c0821220386102820610282061c3038000083090c1c688000458e0c1000f000438e020050e000830e0c100080e18608000830e040060e1c3448718383001438300102460e10287000c1000e14207800c1c100081800f1620286102c70110247801a3830018384811c302801c303011c343801e382001c304001220187122070712207011e2400612207071420706142060e14206061028186040058e000450f000450f12201070c1c60910247861220107081800c1e38201000450f020038e1c30404040030a1028702040040e102c0061028786102878618287001220006122070010307001220206142078714207871420707122028614200861028307103078016200071820700122008612200860c1c7880c1c788102408610240861c343011c3c4061c3c1001c3c10012207010c1c7080c1c00f1220006102c2061420106142010614201061028006142010612207861e3848012207861024206142070612207061028700102c386102c7841220006102c386102c78414201060c1c488081878808185080c1c488081800e1220187122070618384871e38100183830010380010c1c5080c1c708122000612202060c1040914203071220786102818610286060c145080c145080c08508102420610242061430006103800510241060c1c58804107880c1c588001878a0c1c60818384061e381001838100183810018385001a384061c3c402102470612202071e3810114203071838001142030710287041c305001c305001220307102820610282061220701103070114200061038002102430712207021420706102470214207061420606123808510280871c200011420700102870410287041220206183810014383001438100183850018383001838100122000714207061420006022020610307011030007142000610300070c1c70804185080c1c70804187081420006162070014200061e200071024704142020614202061e200071420206143000714202061028386183830118383011a383001c3048614200061024704102470410247041028307103c10610283071838002102800618200861e200061a38301123c300102408618200061820006122870110240861230087142470014207871c2008614207871220704182000612207041220704142070610287861420086142008618384001838400123c380183840218384021e385001e385001c2c3801c3c4061c280801c28080 (fun i => tight 6 0x3700000007bc87d0001274090045a54c0ba6ff4063ccfff2 ((z3 3) i)))
def t13 := early 1 3 (test 1 3 (zipG 1 1 (pull 1 2 d12)) (filterL 1 d13) g13)
def d32 := subD 27 (vault 2 8 10 6 0x237595502c70273b6685848d2450246b2685d5d2386021abea95d60e2c501ebc6985c6523c601babab8dd5d2345018ccee8de6533860159c2b91b6123460129ba991c6122c400fbd6c9606d538700c6deea62713389008fb2581c6132850063df2b64756346002cb2781c4cf2c50000 0xbfe7ffa7bfffff55298b67fefe05733fe1fdd7d6f5ffffbd669cb7b41e6f2a7fef545d35f9a8599f6f46eb8e0d1be351edff9f344295efff399fea7d3d7a7ef6bffb65ff10ac6fdacb7d7aedfa95d69d6a7fa7456fe135f85fedfe77dfbdda11bd8eff5c68bb7d9f5f5ea7fcbbea59f6d5f99bfddb08beb79d1ba7d265edbfd4db2f466f3bcee5e5d8e46f4fe76eebd92404c7de87963fef47fe0fc127dadc8203bdff381df (fun i => tight 7 0xde00000001b40000100b18201658cd3839a7c87841aedb26ab7c9f697789b7bffebd80f8468cff ((z2 27) i))) (zipF 2 2 (pull 2 2 d22))
def g32 := (vault 28 6 7 4 0xe972108330ca420e2e6188416cbb219024a97431034ea864204e5950c40553b219000 0x265c9042c5090424582802c5c9042848200080081604100162648b002c4c6800a005962a48084080cb922c48704264808428582002648b00265c480264810426480852848b0108080160a10a1224500050808992080c6130410b130a10b1226480840008a1628481040200512244c80000042920010716080051200082122c50200264800524500842c5020104100962c4c084244cb80244cb03041039626508012c485852c5c3842c5c9032450b002858201285810004103162848b052e4c4002c502800410a122648a0400047162848604020029402002940200512040099724584002c541000814b930a100170014b14080071602103160800b960800814284828008089962e589842c480040010b120010b15 (fun i => tight 6 0xbc00000002f00000000b0000020624018a488478010304913b015a182183ccb00e4090408030 ((z2 27) i)))
def r32_22 := bids 4 (vault 14 4 3 1 0x40404040404040404f3038202020202020202f1e0 0x68001c154055 (z2 9)) d22
def r32_31 := bids 4 (vault 10 12 2 1 0xe0010002fc020004000e000 0x2e407005 (z1 27)) d31
def t32 := early 3 2 (test 3 2 (checkG 3 1 (pull 3 1 d31) (zipF 2 2 (pull 2 2 d22))) (probe 2 1 r32_22 r32_31 d32) g32)
def d23 := subD 9 (vault 2 16 11 7 0x3bf0c36694b86f5a2f4e88d941a140429f3bb463af3223a68c16a73e6888a00ec3d73d76ea4f84ed9ad5084d12181c0336ad4264786f5db25ea119d2a4058300b83768c76eacf8cf1a2d4a84d9416140272b9567478b01c30589d19e2c486850085baecc77abd29511db1568ce16181001a1edb3059a72e2bf6ecd6a53a58887004af3e0b74e84d84f5a2e4a6ca10181800c4bb668cb8af5c32589cf9926385060019f3e2bb5a6c37ad98ac4e84d1316140000 0x95a10952c80ab897e35d214f23ea09425db6682476d8f6bd8177a7037da585490a64ffddd3e41855adb96142908dcdffa338d988eb8e252d02d793c9b8d651e114a3e9417959ae1001119a624581f5265d94da3b5cbd95adff6f1767fffdeeee7fe38e9f63377d7fbd82723ca7fc31ab4de9b631b39caf7bdd51ef0517297e6f59429fe8fe1ef7b14e8bec3aa3dabe7b1f999ead7554afe63f7fff7eb3dbdfdb0dd3340cd2d03cb2fc59576b741cb95515a712057dc46aaf9d671a9f0953979dc3d95040f896c269779c98ee9d76fcaa97e5f54fa4b9ad09596001d5ed1cd7e6d400fbbdb9981ad1d72a6f243ebd7b581863e578d5bc7b5cf96dc7ee7ed0c47f15bbded3e7e93fe47ccb57f1c923dfaffd273461cd170117b505f949ffbef76ffbfeee901c617f74 (fun i => tight 8 0xb000000000b000000000ae00000084aa00000924a600004e0099803c7c618e08615c31791f7478ff671bd716ce51cef976f9381bfffcfe1cffd8ffff00fffffe1f ((z3 9) i))) (zipF 1 3 (pull 1 3 d13))
def g23 := (vault 28 12 7 5 0xe6290729041062f73138bd6a4a0820448b9ac5a92820c410339460e62d273106102183dcc52506290410118c1ed5a90729061000 0x1c816225830000183910018497204818620487020c100172c407862e5800102003130018b130c00b130c1c0162c508060e1801708180172c400802c400800c00b960c00b9602003170008417060031000083120c008122c5c80328588060c080160c100160c1c0102240b060c1081124403070200310205840220580852640b010c007102c404060c140172c5c80328588070c08016081c016204830720442062044a0600188942c50100205800300188140218b102c508060c10b110218b900c04b140c1c0162044b020c100162c5c20108180160818a10204cb040008b1700089962c4000420580020c00714285838024400862c4030428583000018b170018b170c1001620580040c140160c00b10205840006003902258400081891008180102048b072840b012648b00285880626400062440006244020628588062e582012e582012440b002240b002a588062044b002044b0724404070400496001861020584070400311021c81624588062058700244010622400070e184160818b901c184101e00711 (fun i => tight 7 0x45000000008a000000010c000002120800000123f00000c007200606082cc0085304160192000b27004406023b1442c02a50400453705960006a30012e38406 ((z3 9) i)))
def r23_13 := bids 3 (vault 2 16 6 6 0xd2fb258e285f69534c2c6000 0xc6205801ae908c0295f95c0c00 (fun i => tight 4 0xe00000000d20000000900800409620080001040014890 ((z3 3) i))) d13
def r23_22 := bids 1 (vault 3 12 1 1 0x100040010007e000000000 0x4 (z2 9)) d22
def t23 := early 2 3 (test 2 3 (checkG 2 2 (pull 2 2 d22) (zipF 1 3 (pull 1 3 d13))) (probe 1 2 r23_13 r23_22 d23) g23)
def d33 := freeD 16 (vault 3 16 14 9 0x166a7cca37096e31546813a1748c340e803348d8e7f0570af4de210370b516e9541998922700632fc2d5e66f95aa1cb1fee2682cd2c79361685a00bf56c9479847a0ef06f3315e8d401a4a4350f01c01738ed33b80b9db6771e86401bcc157a350c7421002cbdcada2972e8e43dd0d15fa74cc54210ec6817005651cfd966ef3579ac7a02ca59ab10a63230a41800a5670364a9516731280379629f441d8b22c0f834013ec58ea3348bc01d2d2602a518803d1a096340b802675c55ceb93a99c9a1ef86b2fd5a80371443e0d0049d74694c5e00f973b2966a14a1dcc0531e0bc24008e96bf3d95c92250b7a38996a9461e8d0561c88801123656f161a249e2afe7bb817c97451e0cc340e8020b1dfea3036fb151a69177ab8d8cb9411d8a817003de5c5d765ed553a34be04e06a2f54063230d03a0074b73372b353e71217a35d8aa8409d0a42b1204800dca5d6c74195435f6de63ad530762f948762406801a1fcf632f55da8cfe5101723352c7f3692c7217003103e1e269ef56ea64be1af06cadd4a732e0fc44005a83557dadcfa4ef56f3317498461a8b03b1205c00a7b6bb4580b4d326b1878b7d7ab1479e0b6440e801348dce8b2169abcea26fc72b4d8c9436900521200231f93bb53e873187bb5acca51a58e857258bc3a003ff3779eb6516511b7cb9daac358a7cf0611f87400720f1f85a0bf586692285bd19aab47960762409000c7ab9d5a6917803b9b8c5572710a732e114721700160fbccfe0af754a149610e15fa89207e338e83a00252f0b63ab5264f107f39daac3509fcda561f848003e35d2bb4697c35f6e4642ad4892401b882240e800652df646ff68a8caa10e664ab1407e3396c921700092988b8d3e651b87be1acb94ea00d25d230bc3a000c333d87bad927b368cbb19ea8431bcb03112048000b75baa32a91c05d4cd632bd3a8b3a1606c240b800000 0x2911688968015696885445108910880089008816a9554440a95022288a5aaa5a25444193113223294a4948889484b484a4444a48aa55aa5440022a5522a94a569212912224a9482224ca448a00899aa5a555a510584310002ab542aa5195954448440824aaaa5142114a114114a4a95544a4a3a245942a542914282145134452b254b244488a555552a92a2928ca815a4549999518a2a252a6489111488a0655252a992a881d44144cd44cc2a94a2949111092a9e94a6666950a94889095508886208e512ac21509448b440b408aaaa49554484862a055462845512551048c5240aa22215455532430242b42a48844554654952a22114c8c9999542a44442244222229542aa88442422554215454a294a21220aa0aaa0aa208a9aaa92515651465115126910690668f48891300a53232544550aac92a0550caa2aa2995980592244442a8a628861511124a924891110d48548a30485400544aaa48455550a4848215502aa3088888854448a4444008a00548290656aa9151495141514aa942558a285519548aa2228b208a20245452a2a88a28822848904800a554855084a22a0d50c8c94a9955a5a12aaa955155064652aaa94525122101151211120c55051220a88aa440844284405524425542512aaa415554a28a8832882280205aa24a202808a55552204a96844911075354a88a044a04244999a54255424224522a845511084a86a445521222251955552888883288228222551152a512a40088c888884aa98aa8084551551251092cd5222292885566a5112900a8852125122accd1212921216a9114465444408a890011000220102002425550d4cad08aad25252510a225548a295128452225295554a202240405545144512312932492249124902428aa288a9288955260889465086108aa52a5aa925281d222422212891250955089266111085094c5554aa94229410aa8909154444b24a488435409522accc928c4a514151518aa4829925444222981a910a908a90091095091108950094890866612a999a899a889899955244524452245202245222522241252614a453332a44a88488488844844a431128288915625522425482148a4a14aa11221520aa154115304aaaa444443210905490550a4aa8aaa8884484932093209127aa848444595948592290aa88092aa46aa89a889a8254a2442222a89352215211520144cca92229122902221211210ccca92a8a8892444435112224c91120c9108309081289116665110910881090b3228b5548a8a4a8242950a9111566546651664b54428aa88888211444d55228a22881122912210021935453540aa348a344252424264d4d4c45490d14aa94aa11149aa4522aa955048450852a8aa0229229555055516885288120852084156a8a114a104811480102105555552a8a80205554484040d52242522cccacc8ac88a22511211d55430aab0aa8a314a0145542628812694556a916a82544a45512a85112a1090812a14aa5188515444420425aa2d2555254115555288882225554120854ad2425211290ca255952914aaa2451154525012d0122aad2544110090009d32a8845284103455544552aa8aa889122100218a229921a55a045a245a02955285522294211554000aaa871554aa0844aa04a2454d2d0928aa90c99555229422925a225a029554128ab288a923482348134554012108291014954494a5444a224219448b2852245552aa880000ca454a452a450594a55992941353234954048aa08aa548aa4440440015152455145502a8d112292a9015555081092a88a2059a4154aa1d10441052a5114aa90a511595a584a448840882d1012aaa120202a441a4014254194814aa5084aa5544225059102545449992225215109132aaa448a4444905948845542242055025291221121240c421288266a69448888a08a222989555885584558054843444404842215221422140012a92a4281156215521088812108a429a40944a242a24222119235444251121111542115448a4a4488a32888a2611526512651255124488886121095484a2242221944912844932a8888284455294cccd4ccc2a5129512851252aa52a08412508a4a20a5550328a11648844aa92a12a4229155115415532a88442490395884445225204512524d04aa90452a45083291129089108909206654aa93284444b28432844d4d111480108c99992294114a531130a444948823245944245242a99052421532aa8442aa248a24524242422133328a84229112908a265110886654a95925aa244441a888a66511265125512448888c9542444422241d14a04b32888880844322420d48caaa22a220aa2114852b488a4443a444a2198a9a512222a89228910909000891549144c4cccc554200110020aa895554aa8048888349112aaa94440d49548aaa44843229114889444896944888b454b3244b4244ab2452c852c4d2c425512511082a98a95555425404294202a82d552ca2220ad155290a889a88855a255222a902948853350842a22482240542212caaa20a8e882622215555228894884199225a9a5a12255922a5524aa511491108a5084aa4c88b288aa88a2888a882442b4222472a68a08884aa12555912a41a514a51088aa46aaa4945994559451944554124412415a41124c8892a522a44088910aa9aaa888459592240a42d24ca551222208a212904a456a44692a91111491649048e59a244444022194954aaa82a224844480444948044455522125101510c914a91484aa4445525022a886251155111268911110488c80022a591002195332b48aa844948a5502526088956454933492332311030b544b4448a8a4a8a0a8a028aaaa044294254d14891222294cc94c8890c18aa599a599a559a518a595222444a4448400225a412225d522a28c1251095112a80aa00915644a909554908aaaa04554842912a569211215691296529548888800915510904410441004424008a96454b554b52888844a442aa2aaa225166116564890690648860090a402a002804a800a5aa424023550422a912ad12a91252a154090aa22aa20909559a5455a2954a334ab34a314a2a554a354a1548884888088044a48b266551489108889684084a8844422024851d25511228d048022909224455128aa288a12002d4d2d490aaad114a9142904a89111e92d15528a42415024aaa8a51094b153284a8aa94484a445a4444211244521488508850880aa4894aa94a245542a4882aaa96515651112451044a999180452a2a194404aaaa9154444811545994a594a4995495549542221194a394888a422249124112c1122aa894d511091aa6a6a696a686a48551288a540888e528815522c8552a120d332aa8444494354aa4cca94a50d48951310a52aa42a444432426aaaa541144914411214224b48a884845540848554caa92522110c9991815554a22a2a2a082cca94c89222292289132a93294889432884a114566a911148890aa29559a959a559a15988444a3215520551212921210a24a24221525552512cc8a88892a556888a6254a5289310111011000543042291094944a295544a444a1a955548044000654caaa1129252125155216a8c142a8912aaa444492a3a5aaa5a248801a18254d454d254d054902225114a89111ca24a59954555242224202d5552a80aa80242292652a12216555652922551255025488888880652955430ab542b44088a42a92a5220a928d4894852a842a44443348324064ccaa21111250d44b4910888884a444a42224269054899145a22a092128a308a2b3544448335452a512488626115664a168a5452d410aaad22ad11421042091109002155514aa094915108510811004b44822a26262122211148489680484aa5aaa5a2599122541a09005431244888a253544404240059944985a545a422122955222a96a45484444244404c5a555a5122aa1a95694a11421128850a11081088886294608530812b2a88802454442a212911211110968aa94a5504aad5212a0ad1022a1510b508b4b30890b4444210b462a94629562945550954090aa902a890910aa22aa21aa20a2848084555a314224a84a9488948045545a49a5a2525400140224896449640951100a6a8a668a62888484845344452440a90850944522aa12515520d54885480222434ad4cad0c2d4c2d0a4c924091910a90888954ab1090a44488944b48242265109009500850ca541a441a4119aaa1aaa2d04acc88ad1122a510a845540a14d5222889125101112a2088888955431542a254a2144aaa242465541544154111541215444aa94aa904222212a59845440a2aa92aa821248aa9545482522a52225a55554225402524a5022424a2aa4390854911491106a2228a55821155a4284a222234aa115441265166511110510551044aaa8d2a94812a802a544442902a2aa5564921142a84b54830954888844824a24a842284028022555548a41511390ab508b4a30aa022a0025550a2aa92aa10955214854911048547354b35491548aa2244b4424404b4754a22955020a8caa8055552aa1102a000a2d48ac92249202255148a948889201e861600056889116894a1535528924354242555110a800a8ca445525a12a64a49564952264956a556851684a8a8a02933288a822882a882255544554308072aa866a862a85482900a900289554955112954922a888844804aa22555a2011000122a155542892486510ac00aaaa01555088896896a548a44892291111454881164e895489504a4118aaa59441aa91555690889088108009290ca02a4aa14a80220a200a1554351114908aad291111122289090a61564056215554115400aaa88aa8e54a292c9094aa8a494884488048044554a62491512a11280a46888a8aaaa80000551294889088896940844aa12a4aa01555194a814a01355490aa35545251692445044502542400a9945984581928180541a441a2aa8194518454c08aaad522d515201500140214001ca24a942258a545540558292940448a255554d5545552902200012aa98888a5540225432aa02a8021550d454b412b3222345542ac924228d54812b5444a238aa588a5555855545550224a20223aaaaa555110210001142550888b52244344234088865520cad542d52a2a2a22112098a41a9aa9519145921aa12a02154222a00a9552220928a0a8a9954448ab2889442222548210862aa468849511044a84468a4d522a88a288a22ca22aa2289125109120a8344b2443223aaaa8aaa5101255424c424908a252111112a44a491209115284a8a8a46888a8e9844444144012aaa22aa18403512a421a401a244402122d40a412a4120402a2ad515209500940a8120812028a459a455a451424a2aa42cca2220d15549550912a832a80955432111211012520c84a984a15992591222442a910690062aa9545121102aa8c515250424c88a5110aac96691208015294a568894aa444522501a128126088954720288aa28aa020204aa8045552aa0112a22954294416114735508904810001044422d240004000e91129001548909689508aaaa085542aa044904410024892c092a2a9222911110c4c9aa6564489122469608552922a1229122210a12949a2255584558209520852a8a906908a892681216a15155090881560e52a824a224221955335512a444424a2aa452a962a951522511250488b2b512b11291129049344914444aa75112aa91221214cc90c40d2918a558a54850954a220a222a660a220895546aa25084201521d542aa110924882410a4528a8851254a994a89489922220224414913489294b094a8224452908a6665294910949090aaa2280958085598955481558311110910422a10928944955895544422404940482a85355442251221115411128aa932444503aa25549819421142229122161044886995525a225221aaa6551094889088884945548ca54888885a2252221a2208843252a61225628875484a844a332888449a8444222159124821528552054b3142850930b44a888808a4850912ac2052c8e910a6a6544946a64954454444b1100ab24aa229a2844a9448922889686651088a66086606908c942240482a841ccc92114122a911112acc28a1122a1229122214aa5944884448402215842aa91048884553255303451144442aac8d15451445114432910a908a900a6661291110946660466505211512451045024121116a88825044a292229122900d2914aa22a22291848184545949994899144842224a220948a473448a2a480a44b124a5224a8425221548252a94d44ad44a01211110d4489121d549154895480a0448ab2290864d514d114c51412a2ac92ac118a5224a524a442524108929344488b28890430824445b10444522551240a92ac4aa44882900291aaa11548914880564950891288455522a8922221a96669566946569216911690112108888008932b30914444aa44a84aa52408915240424229165461128890888a8882888c44412aaaaaaa1449111496814a12255511289094564aa10532a885524944484445544d444aaa9211110120aa918a884a0228222802255992d54954492194218402222952854284a88894482a8458522515950492a94255924592140922a212221154c92956529248888088884992222814441944494332a844433214845a5495a22522251842114891289108872a1124c92220e8966856681656a516a1111109488e448812aa654889110884901108a544250114911401122cc22ca22c80d24a0922282284554444422292d221521152012d222d212d2000cc9d54454445230891308892089269955995424a2242225512224c8ca108a112aa52aa1154888124096401640124e551145140948851532a24835524aaaca0110c999242292444222215542d5225521552028cca221221102121eaa642a52288995a444a42252411993551124cca2248a249090248024554245422a992c9220656656891111011088a259a21915491a551088a41110748b29492948822444aa525552553250884552551122a922a912a90144c8521194892944484443212a4891051448ab32808448884 (fun i => tight 10 0x838000000020e0000000082c60100002080000210181e0000000204000042207eda0c16101f7201020017bc02042671ea4204004277881b58945d1321a4ea271d40504d91be309920126d727800019a79a1e992465f681607ed89233c7b025fa02b4308d6e4975931b57553bd235956540008325141e78cadd340b26f9b64a7692400591a541679c341137f27f6cee9f6d379f374ffed6008cd4882bfab2c7dffebfdc95feebffdf1f6ecefdff06d056d4aed143ff6fffec327ffffbff04fffbffffc00f87087bf ((z3 27) i)))
def g33 := (vault 28 8 8 4 0x4095a865432108ba7654321081ba986432076b876542106bba987641060987654320578765432104f987654210468765432103eba9743210338765432102ba9874321021ba987652016da96532100998754321000 0x3268f000400b9a04043183068782306cf000a1801e3064f01307840032601063878480306430732605870008c1e001839830785013c606010c0091e0c007183c6038038788870c0089f0004c1e0200d1e0c048993c60304000831830783833c74c063c603043e784863c7cc063e78b01307860030681860400d9e3478c07001031902003180e007980c1ce983460f81306cf8206003190c00a980018a1e3a782013e782000c0089900087183460f800c100190004d1e0008318001ca1e0018b1e08184183c7c80604003993c703000c0061e327c4823460f003e78c860c1c01e3a78c863a78c860818d183e60b000e18c980a18f183c603000004d1e0c00b1a0400d9f30785060008c1e0010318040041e0a1801a0e187990c00f1a0c0071c0c1c09e32780850200f9e30740060c00b193068b063a78c860400c1e34606863460f8104003190818f180018f193660f0030780843460f010a1889f0004d1e02003183878c073064f050c108180c0071e3460506327c3820c00b1b3c60405041c49e30700060008c1e3878c873860f003660f00306cf003c7cc0630640070a18f183460386040071802007193c60002307878032787803c702010200398000839800083183c6040230640863c640073260f003660f043478c86306cf003660f003460f01040071a0c00b1e0a1809b3260f023c600010200c9e081849830647000c10f9934600870c1ce183c707003e78b003c7cc070c3881c (fun i => tight 7 0x3c800000007900000000ee10080001d800000007b000000007400000220e0c0402001bc000080036800004046a02040040ca00984401800009220af000001205b00110010b3004000015040302082841000040cd010820009600001003202042000220201002143000008008008200020fc00000011ea80000003a0000408268901000a2c4282000018800000002e000030804ec20500608002040668e040411001700440809202124062021a41202802200220020000400700 ((z3 27) i)))
def r33_23 := bids 5 (vault 2 12 9 6 0x18e144afac91e40c04c3cdf3bac6d440d2c40807a4903cd30b2891a408100d0e77ae585f6973c91c1012fae175903ad2aa1238a018b0a2385e6d638c24510019655cb242eb2ba480810000 0x18ca052a1aa189544900698cc9c221ca650840718e60744a3fa6b9bed94b7bbb4c34060bd763142bb80cbd9b6c4402660ec05530b7b1618781c73b538729ea40a291441dc9910f0227912390d01162fc18261db0c63c14ace (fun i => tight 7 0x5200000000a40000000144000000128000000804e000048008c006818c31000002081b8e28007fae1a0100ce4019f264925402a6d3084a0442e338046090813 ((z3 9) i))) d23
def r33_32 := bids 5 (vault 4 12 7 5 0xeeed5a4a0e5a0a3042b4e2f7356a3948302cbda717b9ac52462015ad22f7358839883000 0xa0b2ca796b1b1b030212018c542091201e2849cf7707de9561161161111355d091ce029c126c691e9f93400bb341410 (fun i => tight 6 0xc000000002f00000400b4000008426018070057c1188408564224814c21a99391440600080cd ((z2 27) i))) d32
def t33 := early 3 3 (test 3 3 (checkG 3 2 (pull 3 2 d32) (zipF 2 3 (pull 2 3 d23))) (probe 2 2 r33_23 r33_32 d33) g33)
def d41 := subD 81 (vault 3 6 9 5 0xf626e4900e3941aa30c0d1d520b3900b7cd62c41009ea45c930c08ac522d410072ee6ab414055b45aa30c03fb522d494029ac5aa310014a45aa410000 0x16bda67adc479d5b36bb3f3fefefe6ffff3fbfabef94ffbdfd96ffd3794dfad1a4f7dfe7fddfdff37f7ffff9f7f67bfff67dfdffcfbdfffdfdf3cafd7efffce3e9ece7dd3f9bffdcfffbfcffcddc8fdfbbafb95fefdfbdb3bf7f9ffbfff3ff577 (fun i => tight 7 0x8400000000f800001419b600000ee320000002e580085012487a5d00104c801780a80092bff7ff ((z1 81) i))) (zipF 3 1 (pull 3 1 d31))
def g41 := (vault 28 8 7 5 0x5072cd5eb38c41059bd20f6a8e204292d48398830309ca307b8c501d8b56a4a0c200c6290731483000 0x48120400710000c513000481200184900400312244060024402020400710204c4020608910020851002085122044002204c4000404613040c890040c2920008910040c8900008910040441000089102440301020889000087110008710040c91002089100400910204828020487002248303204c60024300822048002204800202002112648302243010024402022430100244020222400802440002244020020483822648702244018024443021848100040061104006110008513040c7930608592000899004006910608712000899004002132440002040091000086900400712060871200089100008990060879300089100404512204c303204c302244018220483032440100020861018480820410892041079206007121c40180001899000186902440680040c8900208910001c89004006900400712264810024401002444201244030000087120400410000891322400822048701264818024405022044303204840126400022440002060861004009112648080204840202088900e0889026481000608910060871200082120208712244050326485822440302 (fun i => tight 6 0xc400000002d00000506a30000034240000002e78010a02496e1140041440094050009232f7e1 ((z1 81) i)))
def t41 := early 4 1 (test 4 1 (zipF 3 1 (pull 3 1 d31)) (filterL 4 d41) g41)
def d42 := subD 81 (vault 4 6 10 4 0x3b2a18c288eca75209eb6e5d4826db97542098ae5d908257b97531093325d908240c9753108d2e5d4c4229da85310873ae18c820eec9752080325d4841f4b8642107a7b259081dbca8642073fae9d481c1ba864206db6e5d481a9ec9642066f2a1d0818fcb8542060f2a1908177db964205abf69d0c15bda8642053bb2a194140ca864204d2e5d908129eb8642046ff2a14810cdb975203ff6e19040f297642103a729d5080ddeca742033f2a18c80c3ba864302e2a5d4c80aeeb86320283725d08093ca8542021f25d4c807bdb864201bbb25d08060ba65310157f6dd08046eca75200e32a1d4c02cba86520086e5d908016db9753002661d4c8000 0x5f73fe1f4141fbff6d1c33513e669f1f771d3b75f2f3f3ff2feeff3997f371b1b1fe03c7b13ad3bf57fb5f1fa2d177d3c71d7ffdda77ee5b6e35f7b7f75f73e9bd3fdd5f391fa7d211e37f3f65b1ff47be1ff372e2b7e1f1edfcc1b1ffb7bfe7fea3e7f1b9f3763e6d751f4d1f177f3f2f7fb53f3f37f3fbf73ff5bfb7f2e1f51f7b9dff1ff3efeff479f371f3f7f2b1f773f63f6b271ff52339ffff1cf1bdbc3f3e2f57361b7e7ff1776fe73f3fff3f68db1ff3e367e7f647f2f3f363b63e3f1f68d547fb1d1e3fd36f3373b3dc6bff1fcf1fd3f1f7f3fef58fbef6b3f3f3581db3d773f6c1fd83dfdfdf17fff29f77f1f7f76f7fa1ff1d304f7ff3ff7f39f6b133f2b13ef3e1e1033f3f39f7f2a17f1d7d3afe1d17b173f63f7ff3a7f32f3ff773b12e32611b7e3f273ff1e16ceeff2f73eb7ff7ffbffe1651b3f7f3ea3a3eff377bf31f7537d5d1eff6 (fun i => tight 9 0x4f80000000276600000053a001000009d000000004e40000001268200809412d48080648920260c0a4c688184926a1e8874063301c4d22f067a62960395389acd66b2d98efb86fdaba356f917950febdaeefa1dffadff3cd9eafffbbe51f1efdfff1b5ffdeffd09fffd0408038050264ce00afdfbfff ((z2 81) i))) (zipF 3 2 (pull 3 2 d32))
def g42 := (vault 28 8 7 4 0x4c298855cb98754209330eca8641025d950c841bd3b2a19082dba9864310457530ec8205fb6e1d0c404cc3b2190800 0x20081d3068e80386000230745803a6450032705000200c1d0004b1c3a602010014c9c04002983868c043a7020032703813064184306458434605843074e00001009c061031d041031c081499c0400218000cb1830640043860b0400042193a60300307480436702003068e803460e000210b1b0a10c9838600020800a1c0804c1a326850032746053260e0032705003460e0032600043a600050800c1c32744043460e800a0081a3074380080801c386060204002180400c1c0008d9c3260e023068e81386000230704043874c043070282080059834608013270281061001c061061c3460e003860002081401d0a0061c08080180800e99000839c0004c1c0004c1c3868500386828038685000808c190410b180804e1a001091c020091d3260e0030681840010e180200a1c30645000014e9c3a70c053064e80307460004109993470c850010b1c (fun i => tight 7 0x11400000002200000001440000000088000000010c000000120000002503e080800007c00000000ec80040201b80080084b5000020025f0a000a10a880500805291081010221002100038884401805c0020c1107a22460808a002412010e0030800014c00000001800000108000401100 ((z2 81) i)))
def r42_32 := bids 4 (vault 3 12 5 5 0x3dac5e6f7312628400 0x1800ad6388ddd428581b8e5 (fun i => tight 4 0xc00000000b00000400b0000000090080000270022000070000000030002680000000080c ((z2 27) i))) d32
def r42_41 := bids 4 (vault 6 6 5 4 0x43aa08561d50c41baec84200 0x200c0c016903300601c40a08a100806662c803040408 (fun i => tight 5 0x8800000004400000002000000008e000000247000000002781800000a000e0200010002052 ((z1 81) i))) d41
def t42 := early 4 2 (test 4 2 (checkG 4 1 (pull 4 1 d41) (zipF 3 2 (pull 3 2 d32))) (probe 3 1 r42_32 r42_41 d42) g42)
def d43 := freeD 20 (vault 5 16 14 8 0x9c784403d13a39e958c7f6e65584f4a3935201b160500f1c312feba5641bd8944e0bca894805c482403bacaca39a8d7c736661585342312c170a0500ec0302beaa76521df9b5a16d3914e08c582403a40a4978a81685f564d483f322d241b160900e672721df9e5c17d694530fce8d4c08c4824039009f8e857c776e6560534a46392c1f160d00e186624e3a25f1dda97540fce8c4a08c4824037c998938a857c736e61584f4239302b1e1900dcc712ceaa46220dc9b5816d4904d09c88540366de0cfc6a59c937e71644f4a3d34231e0900d636e2be8a7641ed8955310cd8b4a08c5834034d5c4bb9e9184776e614c433e2d281b0a0500d046f2beaa9671fdc9a5815d3904f0dc783403355a89f9285786f6259483f322d28231e1500cab6e2ae5a4611ed9975512cf8d4b08c5814031f5c3aaa5a0938a79706c67564d4027160d00c4caa28e7a66321de9a5915d38f4c08c58140308ac4b7a2958c837a6d645b4e3d3023120500bf1b936f3b06d29e4a15813d18f4c08c482402ee2d4c7bab1aca39e8980635e5548372a1500b83ab28e5a1601bd895510dcb8a4704c382402d62746f6a65605b5249403b322d1c130e0900b3bad26e5a46320df9e5b19d793520ec983402c3aa49b8a85786f6a65584f4a3d281b161100ae5b12feeac6725e3a05d19d7944e0bc781402ad28f7e796c635e59504b4631281f120e0900a90ed2beaa7641edb9a5614d18d4a07c68440298f98877e756c635e59544f42392c130e0900a3deb28e7a6631ddc9a5612ce8b4905c38140284bbfa6a19c8b7e7560574a4534302b2605009e3302ae5a1601cd9955410ce8b4704c3824026cca08f8a81746b5a4d443b322d241f16110098b3af6b473322decab6a26df9c5715cc86402541b4a7a28d847f76716c574a413827221d00923762fe7a56220db9a5714d38e4905c3824023b598938a856c635e5148433a2d281b1605008c76622e19b5a18d6924e0cca894704c381402285bcafa69d9073665d544b4239241b0e09008726c25e2a15f1bd7965512d18e4a06c583402119948f7a7570675a55483b3229201b0e05008216620de9d5c1ad8965512cf8c4904c382401feda0938e89807b726d605752412c272209007d36e2deaa6611fdd9a5714d3904f0bc582401e95b0a79a8d84736659504742353023120900779712ae9a66321e09b5815d28f4c09c482401d21d4c7b2a9a09792856c5f563d38271e11007136825e2a05f1dd9965311ce8d4a07c682401bade0cfc6b9a89b8e8170675a513c2f260d006b36924e3a2601ddc9b5916d38f4806c382401a29bcafa699908b7671645f5645382b1a0d0065b702ce9a56422dd9a5715d08c4907c5834018adb09b92897c6f665d5047362d201b1205005ff6d28e4a15f1dd9975310ce8b4907c281401749a0978a81787366615c4f422d241b1609005aa7b37f5b26c2ae9a15b16d3904e09c8834015bda5a09b9290776a61584b3e31281b160d005462d2ae7a3621ddc985714d08a4806c382401464b0ab9e91887b765d58534e3d342f2a21004ed2c24e1a05f1ddb985614d1904904c481401304a89b9281746f625d544b3e2920170e09004972b29e6a5631edc975612ce8d4a06c4814011b0c3baad9894877e7568575245382f26150043b7532efa7631fdc995610cd8a4906c583401019c4b7a69994877a5d544b463d2c1b160d003d56825e2a05a16d392500dcc8b4804c381400eb5c0b7aea9948f82796c574a413c332a150037d69e5a2601edddb995612ce8d4c09c683400d4eaca39a958c877e6d604f4a41342b120500328b02ceaa76520de9d5b14d2904d07c581400be2a8a39e91887b6e69604f4a412c271e0d002cea8e6a15f1bd9965410cc8b480704c281400a97b0a39a9184776e65584b3e393427160900279eb27e4a2611edc9a5612d08f4d06c38240093bd0c3baada09b8e81786b665d544b2e190021af733f1b06b24df9b5610cd8c4906c38140078fc0afaaa5a0837a75704f4a412c271a11001b3f330eba86724dc995513d08e4b09c683400603b3aea5a0938275686356514d442b1a11001542d2be7a35f1cd8965410cc8a4906c38140049cc8c3baada4938271604b46392c231609000f5352fecab6725e19f5e19d4924d09c786400300b8b3aaa1987b6a655c574a41382b2219000923331edaa6724df9b5812d18d4b07c38240017cc0aba6958473625d584f3a2d281b16110002f2f2beaa6631ed8975411ce8b4906c482400000 0x1555688a26455332a44888444883a2444599954442a0424021540a85155541555455502aaa3142aaaaaaaaa2401041c221142001220aa200aa12a8aa55555455448901144aaab23a555a99825112aaa0690aa91461090aa800aa8840403345493454534540aaab48aab455555409540c86880916aa0515568155688a202010808a0d540caa8c22222200155125556910a9110a8910a8110888aa094d4aaa21a4425a4225a4025899915244a5224a5204a1999845555428a2aa20890e891296664511095108948aa924a89244328a4308a04454044446914aa4aa4215255506608942a308a155025214aa12a55506a00944a90852308a089242845542aa4215502aa424209208942089420094734452aab04412aa410aa4aaa524444515124d2d42a82ac10c4908834ab04a12aa21249a0d22554cccaad2221121112025560215566260556088b2aa4184a485999551995444aa2a4442c510a25222928950c8aa64348b2415512a2a4452a44408a942114a2066aa9091268910687412a8b444229999a518a2454a41aa1152a1110a6a9091445480894808849549481a94455449a5419a1aaa551088a884aa0e26511108a8544935248a2a85483a55545422150221424aa2aa422ad25225252a52520e888aa665111266473288a88834240954401542a2211acca202115021110ea9055111085449550844300442aaaa8914842a22a6aa4a5aa4a412aa222a2220a2aa90954284448a41a095499115152224252d2122250ea90142440884000825455a22222152d2d066211129655292146ab4b48b4b42a9942a9940a9840442241258a284422044020a648882ab4b42b4b4284a9084a105912a22445221112066a6a80084844528a19191509aa901aa11d04aa85508902248b41aaa4a42422255541cd5222288ca288890115114512944528442232212aa2a444a99955999542444a22d512222228a566a5500a84554881a222444952155554d55508a8a514354294a3542852a83954a240955142240a22250ccaa8cc8a8ea906612aa9111107004542a2322a22235444a1912a1512450a1128a68854951289112874508a1a51010a04040520021200042002074935415548a22951228451aaa4c10ca110c210e452a52a914940a875284b4284aa88842a8444a21810aa8840955108a9648400a05490901a99925a4554a4552a812254acaaa45508a22208a21044ab2415a22551842104d5105540a8852a4484444308aa2548480d501422ac9095228d490890908855444b4444a2a888455222044551d11112422a8a91095449084100541a944455459222221a929106962aa9628a65211515651156461210d34448aab12412a4410a4455522289591512acc4455444512a24204d11045111aaa951500a84848b21a2499a04895a8522422425255485444a496954488886a44441558aa20559152ac4d2a44a84a9251121150890492644122472548851154451443a22220d444954441154810e1156601565562a95628921210b54449012a5010a4aa91248442a4415415551154455544512a922212ac922420a92202242228916511110544121111042955444422440499404892a8522a251222111154128d6a6a5684a495648725528aaa44514b251092450925111290caccca2221022110eaaa51561245553535511308b24b24444954420d2094c8ad4c88d4a5522122c915668a911110549552aaa8825112924a4402222191221064885226114a16a875353552434452aa452a8044525a8214a8210555aa22841208411200434922522892101088e66551508a4525548532942a84a495999859991c4420a290a0a96aa835488815244a5224a5204a1cca222110a094a5554a550648686b4aa2455542a55aa52841508414a2144284542045182103aa108a8108a12250e654a6644849146870888884b54554a238451a59aa21514aaacd4d2cc450ea8852a88128a11602105556a8b44944484522a4a210ccc2d284ad2155212a809088968344453312a85294239485a5449949aa44449925492d068a55031088884408490a23a4aaa09110086a6551508a452554924548aaa028aa02530b4510b4412b47a9a51555aa209511d0000a2aad09488a4925504a4b54554a22595a4584a412ccaa12114921040eaaa842488a2184404552444a5514a51122aaa1524435224cccd52252a29224c92aaaa965111104446aa40284ab42a44a1429541920a1d542d221520aaa28ea80945556812a207332a8884522555512224408aaa1d4aaa94a550aa0666665294aa9515148948894488942a2955544aa444aa1a2225049215422000014594a0d25501122a8a2644149129489289129489294aa495484954554803a921a555a02295522855122292c4aaa866a69668494855486a4b44a4b4029819982aa5822a5554102994a2d4a52aa2250a650a52891454ab32b48a42a244a924a52224a1d125522aaa8954001211545488ab4888a2a44295524522aa21d55502ca2aaca22a248d1265294348954852aa842aa3348032408324006555990a4551055095129105290046a84aa455442a49aa5a254254010140522d12a92a050ac2504a12a8345223324b488948113104555112884a14acad22244220440e666226644510949089689129489290d5208b01212a8924155444a910255454150aaac9091155490d494942a8aa81944550d4d4d2a891091140e48aa8334444aab108ab103aa192544295442801a45204d1285501154915495668753332848a82a048445548242220558824c512a1521111210e926654889464408754b1154a90824443514a25119245192254292102a80656a12522212688874ab114ab094a908944441444459249228a20224551d154d491140950888412105254845144a2aaaa244492409091d1112a24cc8aaa9164528854448508aa900aa038a9098a59a55aa22045524c91292229122210ea88895521055620754444a348a48850043344aaa2555242425541c444406891526666452aa9088444809083aa429444a22a4291a451291521111210eaa22112889108886aa932a8932a892aa8922430905a9422a14224a2481d5294ca52aca52a22a51229512285120841152948cccc26148894565541254aa5109502aaaab0425510512aa8149114a2aaa944410e9211548aa948aa07554a8a0944881044a2304222522045112aaa91144c8a952656888946120744a8b11132135503aa55595a8214d294850a948889484308a41a95525542554845222aa222a82c82288a2228a8088a488891661116511164106926469254f3493415289925552150aaa2a114955410d50aa9490910909509090948844b48880332a3aa222918484898444495044992ccd14ccd109224d1224c1200c16a226411148544452ab50494aa83552220259500595004952242290688aaa88aa165548121149488451532aa24903aa49955595402221d5541554412211488aaa12890968909110aa868844424b282a22290a94cc92aa1111110e694a4046485328841a54220d55512a2c90aaa8902ab3281aa9990d1292056911034b544a88882922424459912caa10a2220a28a50353534244522522940c88c925294a25221291112a51084aa64555488145aa20cd1112224c8aaaa49508a5108a5055110008405510d52a841555290a91210689650552644800421222940c2522152948444c0e1149034553410044242524244422044204442242222069126691255288886aab30514525144244888114525aa22291848545954999448994144893411112a221114cc8e288652911054400902aa2a8004315504252490d554cca2120a2120e51156451444894441444920aa1212a0010c5120e566252288849055018459922a42222421d22caa8c242511115111051111692665088906510868884814a2490d02222a914aa90caa90491111542a2b2a1845515922414caa4ccaa42154a925111211116a9110340444ab3282855a5845a5518581d502aa2ac804d510d5444889694848887411114011024512425442244421d52c8552c44a5514a5112082a952c419662888955450224902240b48844842a48aa22440554005525589255882510934acaa86a456512a94a4568490088889541aa124a2120544421d2852a24910a5564029554a15288815555109121054969435324524ab3132448b4245454a544aa244a22114c51111110910908aa8902a8106aa40314884194aa544444110089049002435442a48884042403a22424a4aa245551d12d2ca91148911245220a91115022250222000220644ab21aa95542942202a81540424555285556950888892910755113551112ab442aa444aa4422a442199a81d0152a5509090a880343332aa8102aa1445449909aa201aa2252209520894d5520d5521266689091105502a8a5442299112454a41554ccca25109111082a95441244420a2cd105144488929080888755488a054425114445144254991d14a144954c0954a222922221114a119149082242421a9442422a91415212aa55088444828a2421a44445a49924aa21c922caa55215209148ad1488d16566882949544aaa825422254022524a4424a42512514d522101510eaaa891126445110445108842b4488b24888a3aa9a2a82221412aa2a921155128e0844956914554288a35442222a90cca2ccca2acca22a2209220ad155521a552902ab4881aa49984aa2444442a49925520942552222228ea92a9555505449490844508045004442a22455525245252122552148a5092810d5048835442b5402aa355424242455021222a80c92ac8691516895168151666462005156926496a88968890442941a2999812185444522991191222d12d24a91124d2ca4d2a8a001168928a6a9151146084a88884a2a1a12a45aa025a8021d55512224c888a28e491160911550860a668888842a18200254a55295a41ca5522222a8a68860951109111072aaa49442a435544355042100212a591242a90526088355554a8aa42a51445aaa25aa2244499255255069540961154513344484304488a3aa45254215155225291111252c9252a92a0289154604a91468904481004255252044a81224d1220910a88484290004100042a4a450d42a9211540aa055035555555550a202a48aa44a444aa444855222425a42212511228c088945428948308430b33444488a448884242150aaaa906a96a83535452a913115443aa489aa48194aa294a225991844444199183ca154a4c29112820e9500a9400a6aa91215646aa90a12004199459984598192281802541a4441a42aa8a19459184594d5012a2aa9222a908d5508d5488d541956a9116a90a9008a8008a0128a0028d10444aaaa8100443255040d12524a1112c52ca2aa502ac51655689529504448b21225542254412a811068a964348889444a494b5494b524888858aa8a55922484591aaa44845510aa900a56a905504455004484432004304422a90d252a06aa896aa856aa81510948556a4456a8456a4f4888894912894444954449444094446a402595552555524aaaa4aaa94aaa82000415552425552110250a44085266548896868ab141a288a9922444551228aa2288a2a888886a06a86a9544a94468554a4a4b42229440d52c54a5122cca122a2a8cca1165080a10809262a92622889554b494ab494a2a455434554422422122208862a891411544b50881a2a2a9804512245506a4256966956a8896a8811156811568d54222a888a2524910c2ac52d02a914a10d09214621105549541a92245288a15104acd4d2a89110c844442b21204555405554344a240d1110d11102ac422ac22102a824324aa288404444483124450cd2214c220452212a52a9115510a9219110443111081559a52455a155108d5088922228109512aa94554aa9094909110893332a1aa055429421421100688915292a845534a4450a2111110d552aaaa200954968285554852882a8123554854222015214aa25100aa9116a91111084472aa489088490880894aa894a22aa48094aa74aa2420455200551d4442154220a666450a8a8549154844482214452114512a4caa11108a955456489160890888484a6a8b3534a4452a2a90aa554240aa451c8c8906666548a52853335513354a444aa44484a42444aa268898852222119211cd5550651091169145288448a4945532a3a81559999152a2a454a220922886a65502b5544408aa2222240c4ca229248a92088d50aa9502a9090950909095449514494848443aa4aa0a8a22a88a28a92655665284888464a4221a29aa892248822455551229aa2914a20666654228954209442a99955294a2a9541aa248868a8aa60554a664474888b448a3332a43a444a1995414822a888888aa1145488904888941a249182411542aa1a5255252510a45114344443332948932a892aa892a85a82244221210aa1204889283409441aa1454295214aa221055109110442ab48a4455424444519952199121d55512a8842022a8e28849566a921144708554b328844922448224224220a215505548488889455444514444b312a3998800a92928551128551284aa4021914440104510aa8c066884965545126a874a444a492a2948800aa225154d4154d2154d0125555615555688056800086a88b2a9141455000d1111511104cca544ca522caaa244a9a856882a86041aa48a94a25444441ca15524c2a9128c1128012666aa662a9488950889494848a452941298802888014d14a92a25122250ea9555148050400068aa30450aa2aa2120d500022aaa88d510ea81143155544aa024aa003a28aa982258822555551555500802532a44aa91100acaa8e90a5569128555544800002a991244a25124401a5111214a5154aa8d44114912284aa84485548484942a8444a8550a49aa550251a52d5252d1024400e9112a2a6905544035400025548a0d512521211122aa8e1211435044b5004a844243aaa1840445155aa115a22525222aa92892aa8880000548889332a5322a4949148944a4944a6999950cca289111200cd50e64885156648a1686202021aaa550c89114090022aad222ad1114216a20091689004544754b544341225445152202212001ca110a4c2d0a1108e4442496a449484474b4aaa45542a59549595485954522a2444012cd512202aa894aa9490968555412808a82ab543a59845845a4885a4485a122212c04552aaaa0a68a10955685532a8885542528420ca44248890912910ea5146966aa566aa166a948890466a8d51308a50b45528834410940101155410a914229042109110aaad02aad190aaa833108531081310044b4484998845452115112a2d2d52d2d10e9114564890888084a6a89532888844222110901109011011aad2a911550888a882884041a22218885a8845a55984255108a055112aaa0d26550890248900470100414252242521244441944c88688891566a921144695288913082205540d22ad510422891111142128aaa88a550491084910801108411004480121488841514d54c912222288ea95514442544404222a8944544ab2a89081235548a4aa24205551a42222212d154420e666a9088909080889144884442490b424a21120aa2208aa1aaaa12aa810aa0211555692a8852a88055568b332a88854484802322842208021514cd2a220114d5114cd114c50c8929a89212508805088074a52aa944094a942104049a212092a40056a895112685548aaa842024808008952006552688a5484888aa44a4428484555480550801d2522525202aa12a11551292656925556612965129641288888008880f493481a444059225029aa19124005552108a1285550408452a2aa94324a80242101421092ccd5112220d0aa90909285501001a444aa42224422042484199552aa409051112894888448446202141899112a09514a288c2288acd5211125126664948954896847528951309450b4839aaa1825555512a2121225148ad1488aaa550ea95551500914928745455304aaaab423a8211455a4122221c95552220894ca294ca210a552835095418842288402880225a24a115112acad4acad0a24c90e22120896900484463412a199915899155244452245224aa2c91252228894d521101112a664a496848895474222219944a42211155550a92aa8a95529484444425474a954b248a2522a252220548255a55522aa4152ad0a412a8950855091150911074ab4844444314aa35954a22a22128550952050aa16a61264a1204864442a442222a444a8444a425a42aa5524cd55252208aa8254568881152875508a1a24442224514212224409112d08c44444310b4908b48b3094444224554225502242aa42424a25412aa1515211150e8a12955690549542199944444412441524411245205105508a911122a905212a8911108a12aa4aa142925a122254154aad51111511100eaa455112a851000215449249aa94449241aa12a50a29292d06aa6483332884a8222a295a544a4444a41d2222122220a95569480445249241a80154554012aaa19112a85165102a8444849485548a32220a2200a215541c4c8aa92222912212255112551554614a15684aaa14412aa2212150d10914aa88a4d528e5095089684555288a082a8a55438955a5222015000522aaa895508e8a4568a4462490204901512a9112a8c3430a1222150d1515514054c92acc92a22ad4a2ad0a22d08c4c9220aaaa08aa9550455105551044a6510d5350b5348b5340a889484a94aa54444422401d1008d0000aaaad0e81165522905449488aab448444484004a4aa10d1222492554125514c8a91122155404554005211686848881552aa0acaad111110941a44aa59240512404a91502915029113550c28ad110222d0e9124a66aa45495548442a25525a4a4451525a1d22d0ac92a814050e912910a5686691475554284aa82994aa44915222401d542a8508955089505548229155454822344222224a415501522550825400e1090166455112a88911088ab4a199855255042550002aaa2492d5054aa9511089100889492895248a122aaa1000012291122111112d28810892a94025215526aa906aa8a9500a9400ca5550a308a252a400d02ac2ac5294a110c9216028888a255402542aa0c912514552944528e264694891489280644408440002a9211555a512222190909064aaaa48aa95540115400a615424054c222221aa9450d52aa068a46a2491551281112a0940000255542525a5090aaa86424015025453032505550aa834a88345328a5308a4328a4308a8a2a40a2a00a2804a2800455aa445aa181153d2c52cca11251250d0891435412a1a55920c55202cad50a492820928088914749554a44082424450d222d52225210880e096483488450884508804aa49494aa84554a2a4947a44a8a44a0592450291a206896955512890888749540199aaa4a5404a5001a2488a20888a916a80a9000a0100a00095449408aa800ab03222450d55552a902212aa8ea11282885542aa802999112a2a5142422aaac9245540e88089555615555122a9488928ab322444940244aaa155551442220d0950a216a82288aa228b22101010cca5224aa5111088d22448348894a42222a54445a2121111a0112a221222112d50a4892a0892955444a6a9088488b355541a9211544a4022221d148d44922441222aa5090a51283248888a254404243a2a41a2a01555aa1d522aaa1250a4aaa511068a6510692a82154222224a4154254cacc9291220e22aa969105690051211095450b2888354254b08880b52239aa41485aa154aa514a520a26469489108928474a5552a802a88829508845444a0d088d2aa22055488e89152496a888950724b24243222aaaaa5255415225244c42111110c90892952856a44964911609104a468a892228822225421a50212424441d2ad52d40a2412a241202402a20120095208940aa16916569155109288aa908a4948884448844034599245912222441a855515220952008e6644605564a8a90714254ab5224443444234408885a85aa55454554441cca914c8912222a8e66aa4332a94889482222440d5422022208aaa88944210115647555222a888222343a21228451159aa42224a24aa0d112c9110c88d1129035522550488844543518404444102aaa1d540a5412a2aad521520a150090120901201d0aa9090928485552488342a4aaa0d1252121110a8891156649212a52128495488314802aaa28415544a94aa0c24c12912a895200142001211686a84b4948882a49a55a25a014001d14ad24d220a4896a4496911000a6a94a6694a6294cb4aa0b4a200b08a359914444aa224451a4cc10552110a1294545228889542992550aad50060aaa955440a2114750400aa94a452b43a44450d112aa425008444a828494a5548824448244080140400066660910955089550095489280b548881a42aa555504a845191241110400aa448886960469607324aa889045354453444533445aaa5254542545221a4d1122aac0924888320ab08b50a2a2422552a81529112d54ca554ca55449109296904896a9616a9509522490488b493451291112904a44aa4955222299921a521c85112284a8a6660822108282492020902aa45294a991288911252c1252a0ea9089666651109474b3131012b1010ab54444a48820d4aaa05110884aa0855532a834b0322443999a259a22492551c22912d529222210ea6888482544aaaaa453042445540d29541121108484942aa912a82442a95a8a9588549a222255228d29094cc890c40e142556956169521128888a4aaa1aaa2510152152a1108924888240d0aa2088aa0544444b48a48953289512891324a24a64a4894a4492112218921206aa88815520055607550842944a2944224404922a851d55440a2110aa04954626491548888889234b048912299a220d5529122910aa8926a812109088915508156056a14c84944848442aaa895522215552c42224a20910e88955656a1656216522165208a88848234a42aa5588a5485509524a222112aa855508830455015512502222002241c8891152448a66665129489109465012a154441010a3888880aa4c9111140a8650a84509552602a894830b081525a252522150aa9490929554c890928554c966952034b144309122a519995422544424aa422510acd0924222110e66649248a055528554284b09308b44a0b44a58558450a59149154914aa9142a8d5449486a64540ab3354443544435448909a281550ccaa21100d210ea6649508a1491550915484ab301aaa5954022444481d5220aaaac944440a6288a622885148441224220d24c944a2aa91140c4650844508514890a22442a25a2a2522999551a29112211108aa90c2222002210552952ab14424519925422244421aa21128924222110e648a111154a664871093015a12209155491544911548e962212a88928888415648b544488952889123844225a19912a02414a11015420e908a166648891547448888a2842944480d154c2222108a2888a22884b48844884a2aa248aa04852422424222511142ca2aa24c90eaa89444508494890122522025221521114aa212aa212554c910928aa211aa222156889548886909121aaa42444421522114cd42089240e6488891154514b30ab44a408a43aa1225558400a591a522106aa88956220015647554440895208912351a420219814ccc922114111110d554882855304888428888848a22144451245110aa9089666614666111094a9108a9088a9008f54113234a488a4888a44234a45a14488aa2254999548992918408184352914a4449244410d4948912a1048885219a5524402421a8912222112242c8a42255242552225520222ac928111a5564a2628a156096095126888b54a45294a48211254a444a21845444849a2244448412222d40a9500292aac4a2ac48d5121680565554886aa1068894419222255552455521c0011152cc8aa566152288889507554a48811224a4590c9114aaaaa144411144912928902455081a42a90d211142aa92d544ad444a2aa91101202aa91e60888956644b5444121a520d24cccc8c2440c22d5112d11122a2c92a2c82a2ca222248302a9054a442aa55295a89540242a55209a892aa8110666a8a6688a66288734a4424a482a9a22912224445912184252c41211148a9562695225605484414840148b555088aa44202b23554220a154492aa90aa96666966669566694662966511211000889691108a30849444254443528922555525554222292128ac86a655109289090886a8444555122aa022a8022455991d55110546948914909148875544489332228903a8892a8882552291ccd120692a10894884488521a222255a894a5521d5524422acaa811155221220951556495560872211294a44894a43a22290d55122aa44800290e914883128832aaa445512295a448448455a484a5994a559200223524514cacc2112aa112a12902252a94854544501444aa308548b24888820d502924244a251202512128928a8908a6655110aa4955512884442aaa422aa4408222080221290ca290c212aa492a24914a5554a55048944842a8429852242a94250491d154caaa212a2210c092116956488888489324150a42121991552a4a28c212d110d1148911088544888145a9408a221082210aa80891166111650704452a88882801995a4424a42225a442555112244c0a2248822492a6556a655149289490889554488893283284222844a5522520495004910259100592d5511056910929108944907554930aab2a804438155422222155521228cca22210e8865255525408886452aa452a82aa942aa142954449154214a242aa8ac942910954a0d55648350248a55328a8844a8844214440d50ccd10ccc0521005211296a50894885444881a52225aa99221240044224a2cc4a2ca4a2c820d248c91116248889111050b4890b484a0332548845484459aa228aa22548981d1251512110a84508344093404b340092aaa443552835508618a280d454ca28920a900896a924553324a48882a519985199844225aa445aa4244442204243c01112aaa4aaa24810c211551102aa092455282845920caa21240921154c8d0888900888549324844502954224a19920a421aad11252a48911289110885544b3542b3540b2ab52884a442b5286422440d0221410922a9111554c92469252808891660708aa8b244490450355a442019915244c4c8c2255112511122224956655566550890880908894893223284222843aaa94aaa845552240259000492a551106a910954490a910822a64955492aaab22a422959992224441d5521455222a8cc92221112aa6434b448a88882940428404258a2445599224442aa2110662266446652948896910942893354448933235444485542590245802422a99252954a442211294892911124910302a9219112254a44149554c954cc9154aaa9491422156912512889108886a448818822982229555441d52a106aaa6432b489094849113254a444a49994aa22444491aaa54869166564109441088a890945532aaa84100483a41224aa4944459245992420ccaaa2125522255212552010292191112430888900884b2b323995444222912554c9101208aa10d4448892924929106455324455229552222899155224925110aa12a488910544888114482 (fun i => tight 11 0x2b18000000056300000000ac60000000158c00000002b18000000056300000000ac20000404158000001002b00000000055e02100000aba8000000157000000006ac0004108155400110840aa00462000153118000012a5a000000054800080120a868000a8114fc002a04029d80a0008153784002010a67000880214c80001000298000000a052b010000aca488c000a1546f100286628d2000000051700050002a24500a002143c00020a028580092040501906070689f200158e033ca0712000677001020054ea082041009bc21a1b4c5358c048151268014042484c5cd5282109741130854f2e0820000025900000623cac0124c00194081d299512626060240a4649229113c84518802248f298741c031a84bf540ea2fb094a41545b220000058ac0500202313c100901b21fd3ec523c431225586c784347906ed904a054c93de019d0a646ebf3f97981707ca25d1dc22f8140808011ec111012313c929a7d8a47728748ba76ea733627075cdb3c2012fb8bb59924d56f3e5e39958d8fdedf383da8b087f57cb473cb2000567a011024becba8805776d8dc52f93fe304fe7da9ee5ddf4e7ed36b5ffdfeb44d61fce9e996aac5fef759b53bb30dce20a1b57edcfad3677b7bbfea571cfef53b4a1f0004002920a80053211a7954fb69a2063add2fd41af99dee0c7dfb2577bdceffffaec9e9c83fee9fa7363ae71fefa66bc3b5bfbcc05dfbbddf967fc7ef79f2a7df6e7f0053450120120a014a153a9128daafbff621bdbefffb63d7e3fdee3c6bfffdefff8bbf7f5fffd145d3e77f7e21fffd7ff3434fffeffef84cdfeffffe0638ffff7fc087fff840000bc030c294800b37cdaff ((z3 81) i)))
def g43 := (vault 28 12 7 4 0x98764310b197530eca86421332ea61d950c84206e5d4c32a190833dca98765432104ddb9752eca8640632ea61d950c840665d4c3b2a190800 0x2189260c100a640893000c108260818e21000512602186260c009264090c060c1c8a000188264481300408840640900060e188240600321409c6800c00c274c9d0074e809000200f22408468644980020c008204c84b814c840860818e21001932308188264c944064c9c802000cca708190a040893000a18026408860640893000400fa74c8030540986864c813800c10b2004011260c100264e98200000832140893004c847874298e064089380409808440985810a1802604003a00018e200c10027001cb2702003a74c9d0060018d204290b044c9c6000c084260018f2400051260400c260c10e2000043a10a192200e010a60c0072048990074c910064084e064290b0000083a040893000c080264c901004280f000c100a20c140200c148260818024408d380408cb00408400742800864c808000c009264c8900602012a6489d0070818b200c112214098f020018d26 (fun i => tight 7 0x2d800000005b00000000b6000000016c00000002d800000005b00000000b6000000016c00000002d800000005b00000000b6000000016c00000002d800000005b00000000b6000000016c00000002d800000005a00000080b4000000016800000002d000000005a00000000b2000004016000010002c000000005620000080ac000000015400000022a800000005500000000aa000000015400000002a800000005500000000a6001002014c000000029800000005300000000a600000001480000000a8804000004f804000009c0000040134020000026800000004c00000001980000000130000000025802000004b00000000960000000128000002025000000004a000000009400000001280000000240020200048000000008e0000008116000020022800000004340200000860000000109000000021000000003f000300047a00001002ec22000001d004000003a000000007400000000e000402001b8000004037000000006a00002020d00800000190001040032000000006200000002bc000002056808800002b080400005600000000a80000800140280000026000000094c000000009800000001180000140a30000000040090400007500002004d880080001a0004000030000080405c80000000b00004000140020000426080000004c0000000098000000012000000801f1000000234004001005802400000a00008000140000000024800000003a0000020070000000006010060080c000000001100000000040004000 ((z3 81) i)))
def r43_33 := bids 6 (vault 4 8 9 5 0x16939414b8bdab418a304ea2e624e5208129feaf6a34e30429ec49ca41880fb93dc941c8103a6307b5693100d87b989394820325ac5a8c51040bc7358b4a0a302b9ac59ca41040a19bdaa4a061023a7072d2838c07b839683948301ad8a49ca418405f73169398a40145cc520c518804372d483986200d6707b5283080228398a39062004a5073587184000 0x16f060996281618142c3c0326e24c3014208f01631c1438706d147601e2469679604866c7120160db6c128c1c3090e370605759a260c5e9f058246022c51d32421805838c4742bd64c90c120e1719304300483c0b43014c5330c41e07163c7792a00924e380a0b05162310c0120f03c3b0c7102860ca05d0e05190c2852430699260d4b1e1c1ca48d341055c05e3202182c02126454c141913302a441c31a1c5c6501c706e13090220eb05 (fun i => tight 8 0xa400000000a400000000a218000000a200000000a1800000009e000042209b400008409a200000009700010018960000000291200460018f001040008c100000448900012010860120000483001009007cc2040128770008690073000104226d4050830069400000d0664000082064000000825a0326c092580001000253440430004e00401c1048880104843f2aa0580239088082093282100c90294481289122083021441e0121000815ad5000420d090e904002b440b2500008000080 ((z3 27) i))) d33
def r43_42 := bids 5 (vault 4 6 8 4 0x6420b2eb75430a4eca86309676543108fa97652085a7654207b985432072dba651065fdc843056fcb53104786542103feb9642031dcba86024fdba61015ba753200aa97431000 0x106123507318650321293ca560201841af7bb52c26581738c1e201166b050c4021b64b1663200b4c58e183e702580b138e608e35e38534c2c7c88104ec808670e241848c181c181702855822716882d0e1c455c2610e20a301902202 (fun i => tight 7 0x17400000002e000000015c00000000b8000000016c00000012c800202005800000200a80902008144008000627a00400004c000028048d0a000a411400000005f3244081037206011485c801413329853084820e20a8868913a00c442c1a0980042418379000002800010000004020848 ((z2 81) i))) d42
def t43 := early 4 3 (test 4 3 (checkG 4 2 (pull 4 2 d42) (zipF 3 3 (pull 3 3 d33))) (probe 3 2 r43_33 r43_42 d43) g43)
def d14 := freeD 10 (vault 5 12 13 8 0xfee4caa88e644e2c1a01360e6d9c2b19c89725b4a3324170093d5f55d04ac338ae279c138e068046f33ae6aa5601c5913d08cc8054021ddc9a781532902e8c2a07248220100ae4cfb8a794817263523f2a1300793695ed450c63cb32aa0189009803952f2a6621de195490ce0b4804401b3175573d1f00dec0967c5e301a00cdec0b3a4958873645744392c150060f6a5fd84fc83fb92fa61c9408802d2b3af6aa5e21f5c15508dc8854014f99d7b552704e2c4a694764c26009aec8b7a497887b6c594a3b280d00473695cd54ec639b428a0168f048020532afec27621edb16d38ecb85c00e958d7351370cead0b29866441e00684e0cdb6a58e7f6c5d4a372211002d25047c039b32ea31d99138d098014134af6b25e09d5812ce88c703400865d1a7855b3d12e4b6987248220034ac4bba4978677685140312011001436c62da4ec43db730a61c96098006bb3af6ba6e4205c96d20d4983c001c1c19b7953350ae0caa87e5c2600000 0x5252529292968001a949494a4a4a5000d52d4342ca4aaaa8950548a9235524aa2284a354b4ad0aa82909922025054112a908c54a210252d6519420a514a5090a2222a58854a12895952508294a49486a528454929108293564a529094a12841424288a2200abaca9252929420a428045456b42c91202a4992542489004aab4a96a49095252528448494d6b4ac9324412a92549116a290a0bad2b2ac25552929420821144200975ad6924aa4952045a9688a56559514a5212942508288441097294849aa528a110421eb45294920845104d54d4b50ca5112a89521055152152e948a608549424a494148424d2aa5144220445946424d508228b4a49504294a1262189ea994a5090a2155554454aa10955ad6925414a4a82992045a860aa52908d54a0942135515254129485102aa5515045084ba562a521404c92225422456aa5100020005ad6485494948909148f2948484152440106ad249549494a1224810214812556494a1251088210807a2284a025290929450a92102955654951541495052aa94948502ab2aaaa292955550a13d25412925a094001ab2a894a52135454b42104a001548494a526a4a0946ac64a8214a450b5128f49515412aa94948511401426b2a8a29551092d6354d4314a948a12842100252ab1a220852935450b5129152d2b15290a02648810a2526b4a924a829495053244910294305d6b4249505292a42829910a252ab592a318215252942210314d2942410a9252149a49549324a92848912210524c92a9254942245294814225092648825524c92a488a5214525d29424a524a649494a5202404aa52925494a12248112290124d4b29490a4a648494a04a2aa94a5090a1051535454aa1055454a521420a4a8aa0a6a8411420aeaaaa2318c1555148a109154ca48420880110290840426a9a22524a5142a452108294d0b2ac8aa521450864794a10525412a8a4228f42ca92229495164428648a52528414951541495052a93524ab28c4b02a94a4164510a2aad6b1a565284145511424a8850a97524ab28c4aa51644910428a694a425284a105152a2a8a90a9542ca92848b02a5284164510a4a949252207524ab22a52942105214450124a9492542104400a9294880953424a92848902252491042926b28c545511082a88a11515a56558460a2a5290a104508aaa9614528a528490040f59422a225284a10550888a1204528b121031350b1a449022945892240860994928491042a4892142901132a48b2225284964510a48a52909494a509042a40444ab22a50491042902479494a50925421042948802132a48a94a5059144490a40926859060152948294323a9482110250105a96328c14a524b4a520a524a250426a9685a114a524840c8f4a520a524a92112408128aca9452125414aa288f42ca494a50290606a4949494a222882000f52d0929252528a4081eb5a494449504228820011525092925284948291ea5a125290a128092a2948514555ad2548288410946acab152145510a2128f52d492948509404952508514a28aeb4ac1452084a2d4b42ca49510a281ab5ac54851082128d52d0b28c22a5290191eb15292541088128083d4b524a2a5064181ab1a5290529042a4a112829085548a949220854852141e849454a525480c8d52d4919444a494a420a42826b251109108292d4909404a4a10529ab4acab0a49454a48a128420a00a5d4b19444a4a9084a10428a4282ab2515444a5092284a1080a02154ac85202548416a211e8a92a0a55529290a228115ac6aa528482200441eb59052a42908108120091552aaaa1445090a6a521452942495212202508535ad2b21480951282102401268a92a0a5512929482200214d691a294a124a90a0244a28a92a29829544a4a5284820a4215d2b4a294a2a848515022a2a5a5685529082d0420c1149515414950826a8a14a412692a2a8292a104d4a4208004d2aa22849508a220007a124252842040b4ad09212504a8846acaaaa8a4a529484d515290a22104a001b5aa94a22848511444088002685529082d0422d254550525420a52908a14a252ab4a92424a442044d25462a5292a42285110825000aad544508a92288811000452942440a5254850a2110429ad6948d544509404a5214288a11174ac2aa2284a0252550888ad6a48814a4285108820449518a949a908400947ad235515424288a114f52a94288024a224a52914294a1128f48d1340c94a52685210840094aad69485144509404a48a1113454a5042aa94a125105210a6b5a564252548108320891454a5142aa52144501084126b55294241100220d5a54b2129221024011e528a554424a2210d4a428a528454842021e95a521452942491202a4244d6b42484a4884190447a9221529494a894104f54c9514a949a22842902252695a5255952155114250129404aa110426d49102948516a209ab1aa6a192a318a54a450a12108012994a4aa942424508a211eb58054a5212a104d44495042949a94a50894895544509404a528485002a88a11042652a95244250845acab0a8a829154a429082d0450d575aa549424081094210048acaa29114a420951104005534aa449020425084011e92a42829114a428b5110400d5485210250844a0a444a444100b5ad2a9021284200251e82912048014a520b5100354d454950522c00a516a5a0821aaa944a5214004a108d4ad289424280894211eb2a8a45529482504105114aa5090210250846a0a4481200529482d4400d535a52894a02250846acaa2916258860552949250410517552aaa8a929aa2a4208420008002e955292012829080d58d0122400a52145a8888916448012a150443515252a2a4a82529482104a002ab5a514a509001282908515a294a1094040026ac6a19154a4a90a114f45494a426a5284a6aa955545495051421042104400100065694a294a1240148421022b1a02448014a428b5150444d6b5a29480894040007a8690a02458852a25055115345494aa2a0a42808a14a2108012aeb2a8a44909294a108155144d11042a4a52849aa2a52140212eb5521024004a120023d6b4aa929121280894240449a4a82909294a055114f54d11042a4a52848a14a2126b5ad149489204084a124024d6551489212528492a2a8880aaaa95494a5091421080109154d1314a688a10a420848a5149489214244a12422456b5a284a0214248827a468189220528943568a128285092209aa18854a2509452aa98a52942425214450108102eb550940124482d6302400a5128181601528b42d55452aaaa210109942428481c9519454a8290a02648810a994a1284145494aa2a0a42808a554b4842102400a514a12a24a82951525414c912440a52915294630828aa220a551524280aaa12318962152884352342d0918c4b10c22a510a422a4a8ca0a545495214129485211529424a224a529144404a894a3284a10515042a88821080011712294428e4a5414850112440a53d4948c22a5108121a4a8ca2a82951525414c931211529462a22085494a509148aca8591632528b024084200325451082a48814a42820794a505214450125420a52282554a528a92a2a8292a10529484504abaca85916448c94a2c4a5284850c9718c10a926252908189e3184609805314c085210314ca528ca0a2a4a82a0855108022aa5a4a448494a2c4a5284124d654248aa512042100192152440a52149294a0a4288a024a842085291412ae118260154931290d294a2a2a5282154420088a4a448494a2c4a5284f5954928c4aa5292a41e528a1524c5294450940485210525ca5092888415252942442232511082a4a5284853d49494a322c82a49484922528a60854929210523ca504aa4982208414a5222528ca12514a92a088210804d2528489204085292412a284916258160452949520b2210045ca514c50a922284a0252108292a12511082a4a5284d04c10a92505294868c9454a48821080354b494a12248102294a414a12aa51926418a5524c928448844d092948894924091a8594a459114a52129424b22c485015928c9320c50a92508914a5226524a525485042208401112948a9496052140091e50926489020954932294854ca492a10822005946499062982532210f2924a9221244910421e8494a44529484a4b1294a1048045ca49424882a08549504280a9a114a5254842090210800c932849120410a9224529e529424890209549324a4a4210525ca49424890208449087a4a528492924884208801113294892148084964420888949524c9304a120448a41493292528215244108401e9294a124a4b2290a2280841155294a12448104aa499212528a4a94908411002a4b2924a84a0a54148501128a4a5291242902124a5092c84554a4a9224882108014a2922529465092641901324c5304a521480846ca5224852012442104400889 (fun i => tight 9 0x49c0000000e38004a16e7052dfffef0828000000040c00000025f802204a44f56440804478251200003a910020245ba65321698cc6e2b55aa5e332aec45a99d365fbbd17fbf7f73e77edfad9922df73dffff8fbfd9ffffc3dfffffffe00effffffd ((z4 3) i)))
def g14 := (vault 28 12 10 6 0x195d54913ca2460c2027e8e179d6954d02c81c3025b8dd6995d54d03891830238caeaa581d61654e1c6020671a59344e2881c510201ea8e079b69748f34810101c7a679207194d2286101019e5944503cd287144081018881d5d348f38c2881c5016881f75961655330a1440148ba9a1e71744b288185011a9a481d6d95d551230300f479d65748f34b20510300d675c6944d03cb24814100b975b6585d550f247141009c6d95d349034b18408100818e179d6d85d640a141005e81f75b59238d245103003e7db5934913cd2c8181001f7dc6da6154cd30b1020000 0x1628009102490b02005130a00792101090b0c2000b0e2090a000448b162800914300882444100164c48426487802648400264820020481000020512144c4810200712001040b020049210100921430900142c308143098414309000e20013164c004162800814300881628308000431202005130004312142c288142c98814380091828008242800900047120c0040b244c0012048505204848002005920a005130c0040a080040a0400413142c308122060a163c9001430308020059204003120004413080840a162890816287881a2898408240130c2058a143048816389010c2058a14304882430400244c2012648380142c088264810120482001600289142c108143078918288081628008162820816282080c2090b143000916289801430288162848816289861430908142c9081e28008142c908244000126481002648100244040026485882440200142c208162890818289881434986142c0891628981163890020289000c2058a14304881430981182890016409002444080244c4012048584264828026482802440400244c2012440380143020820280081438900100898b08200921438088162898814309072248400142c2092648280142c2091628988143c90818280081628488182818816284881628986142c90016284881628986142c008142c3081828308182890018283081430009002810816283081430089142c905142c9081828813143048824304802048001244c3802248400244010016281081430900142c0891628488163c088162848816400881a280891430088142c98818289001828900142c3081c28900142c20816480021828089143090618280091a28008182830818283081628901162840914303082048100142c00818289881828988244c48024385882430400204850920484001c2800914300881e28009184c48020484012428004100090e14309001828209101870b262808626280861828009143c008143090614340091430906143078814400881c28902162820816289801628980143000814340891430008143030816289881430900162898614300891628209164c084142c20816286121430904142c9091628008162800816282081430208142c90814309011628009142c208143090416289801628980142c208142c488202800818289811828008142c209143020814309060c2000c182800820484001430906182840914309801828900242800214302091828909143c9001438108142c98316281881828986142c90618283081c28008143098914302091828901022c209142c208142c9891430208002820914302081a28808162828816282881628989142c90018284091828409142c9001430988143040914301081e28009142c980143c9002028900143c109142c9061828985142c808182898816289881828908143090416281081628308162890124289801438980142c712142c108143480816280891828308162871214309011c2890118289800c2028a164000818280082428405242c0841828308162800916280091828906101c08e1828904122098a101800c101c90a0c2070a14480071434008162820916282081628208162800824444002048701244c4802440280101808f0c2008c102400c102400c102470b14302081628009263c50824402801438980142c288244058814349001430209143020918282082048300204810024402802648509243c50824402801848508142c90910240920c2070a122000b16289801430208142c409142c788182800918280081438981144800218280081628008142c009102478a100898a162830816284092628089143028814409001430988102478b08200131648006182890018280091430980182890624280021828900142c2881828008242c00816480071628709142c00802282091628008142c907142c4881828308162828816289801628288143000914301891828908142c209143c088142c209142c209142c20900281081430986143028814309881430209182898816300081434008142c9891628008142c9891628900264810026481001628008142c9081828989143028814309012444100244c080244c080143408814349801430088162848816283881628388143040916281081a280881828901142c908142c00924406002440600144c482102470a142c08816282091628708142c90818283081448089142c9081828308162820926487002440600244c4801628008102470b122008a0c2000a0e201001400308142c2081648006101800b122020a122060a1828888202890014340091a28900142c308142c089143028914309011434089121890a1430308244c508244c4801628208244c48126485802648580224850822485081a280081a28008182800914309001430309182890814349811828909204870b244020114300881430088143c9001448009144800424280021430308142c88818282091220092101870a122058a100090a16280092648280244c4801828808143090414347081628888143028924401002638401262c404244c480244c7800c2050b1430409060081214343081628289162890816280091628989122060a002090e101890a1828089122098a101890b101890b143020818280091c28900164c009142c109142c1091628904142c10916282081828908143098818280091628901144090114389001430208142c08916282081628208143090018289801440009182820814400091828208142c9882648508142c2081828909042490a101870a2440001244000124405022440502244c70016389001628488142c20816284881628909142c20816288091828908262800226482012440200244020024401001628908142c7921828308162890816283081a281091828008142c409142c40914389011a28812162820818283080e2080a0e2080a022090b022090b101890a101890a0c2001210240131a28609182880814349891828988244c701204810026280021c28008101890a102410a101890a1c30008162830814300081828388144c004162818914307921828808244c0011c481001c4878014300081628008040090c101060a142c3881628989142c208142c90014300882228008142c9881430909182820814389001438008182880818280081430008142c9892428008182890614303081448082143490020485001a289092444400244c600 (fun i => tight 8 0xed00000003e700050321d42db7fcd0d400000000d200000009cd01100122c664408044c14a240000bb44008091b032990b089f6e2b55aa916215d88b7b74d97eef64f9e9fa9f546ddac91240627beef4286b67ff7d134ceefb5b00eca47d75 ((z4 3) i)))
def r14_4 := freeD 13 (vault 18 2 4 2 0x24991e45e0a40 0x9fe1aff869fe117f86bfc127f063fe1053fd3fe297f84bfc1 (fun i => tight 4 0xa00000000900000001700040080580001000300801000100002400000000008 ((z4 1) i)))
def r14_13 := bids 3 (vault 12 48 1 1 0x1fffffffff00000000000000000000000000 0x750 (z3 3)) d13
def t14 := early 1 4 (test 1 4 (zipG 1 2 (pull 1 3 d13)) (probe 0 3 r14_4 r14_13 d14) g14)
def d24 := freeD 15 (vault 5 12 14 8 0x221b141000d0fea2862e05dd9145350cc08c5803397b7a18e877a70604a342d200a00cb8326e69a6626158d5918e4c87c03217b7b3a09c92826f5f4f3f261300c58252420dc18d590ce4dc9c8c40030ccbaaa948774645d533d30200a00c04b02da8e7219fdb1713cb4742802f52baad9d907a5e4b3b2e1b140400ba624201cd817124fcbcac90381c02e08a28f7c726e5545382821170a00b59a9662461dddc18d58f49c684002cc1d5c2a3938676695c4936231000afb27e31fdbd653d20f8b884682802b4ddecbc1b7ad8b7e56463c291300a9beeaaa9a7e4a09b14d009c5c34029b5b49e94816e61544134271a0d00a406de9e6a1ddd915cf8a06c5c280284abdb39787715b4e382e271710009e368a4a21edb96d391cf4c08058026ebc0ad97847464574a3727200d0098aea26239f9d1a99910d084502802583b1a191847164484437241a0d00934b9f2eeeba9239ed4d00b4684c023ebcfc2bb9f897f6c5c46332310008c72d2925205ad6144f8b8a8683402268e1cec4ae9e826f685230231600861f572ed67e19b58134f4c07434020b2decebbab9b85725c49331d16007f53630acaa231e5a54118fcbc5801efca58c7f72655548382b27140a00795f7b16be7e49e58140f49c802801d79a89e918774675d504639291c007346c6922e1e01c17504e8b4684001c20c6c2a9938f82726252362913006d6b7b2f06c66e21e17d54fca44c01a7cc9b6a699837366594c3c23130066cec6aa5e35e9b5997d3ce4c86401902928b7e71645a4a43362926130061c2c6925229dd91754d24d8a44c017bfb4a79481716151382b24170d005c2f02b68241f5a9752900e4981c0164be4d1c7baa794816e5842321c00559f3efeca7e31f1a54d0ce4804001498d5c2b2a28379634d3a271a0d004f0ec692824201c16934e8b48c34013129986796c594f3f322b21140a0049e73316d69649d9814cf4c0804c011adccb6a0998c826c5c49331d130043871af2a665e9a9755918d874580101bccb6a9937d7066563d2d2013003d3ec66e2ded955514e0c478501c00e9ea2987963594f392f282114040037f229ddb545290ce4bcac78502800d72d5c8b2a892856f5f553c1d100032774ada9a423209bd64e89c744c00bcbb7a78e7e684942322e271704002c52ba7a5e05dd9144f8c46c5c4c00a66bdb0a3907d7363504024170d0026a732feb24e0de58d1ce89c684c008ddc0b9a6998f7360503a27140a002076de866a4df5b59904dccc98640076693867c6f6b5e514137210e07001b4ef6dab27225f1754d18d8804c00616cfb3a0937d7360533a2a1d0d00151e5e1e15ed896d20ecc49c441c004b0bda78e7e6e615a4d3a2d1d10000fcf7b16ee7e31e58d4d18f0a45800315c9b9a08a83705d4a3d27170a00093332fed68a31b5997148f0743400180b1a78b817464574d43331a1000033f3f16e28a49cd817124b48c3400000 0x15a52a52890428a40150850d529a10b295555505502a89442142ad134a254a51434090810902021e90128512a543ad10852841a8e94549314caa9154945065534a52516aa2d12a495490a92642841aaab29294948e5594aaa9544a5554aa2154356928a52a9294aa125494a824a6a412892aca5512535422a521082504b43d2b2929525224252135126a04d4f54d688aa948410880003511ab5aa88a1494a526a992849a9294ac21551543a504955449488280aaa5a5290851454a821495282a4aa51e514c6a18562a450a40144a01287aa6b545055a95488108508944aca542a64554652528aa5108429e84a4a2552943a44b48854a5249549085956aa92929915492a822128d48294a4a94852824a4a5222a1292944294a5288a1a9632916422c245808a9529285214a296028c85112e4452525294a0940918214a1214a210820c4b22a9292948404a2454944528542ca412c0255294a520a591aa42d1298d2b1a5234229524c5088a08949101509480d62892a50549480a8854a5264aa41a12442483208e9495204494a92488129652946328424a211054154535088895512a14a290842d6498a64a21109408522ca495264a4a908914842a5244a089211202112922124224804a2a495490a1292911294949235528a108a9254a9152a2a44621081ac8b4a49058144524a499490a4c94952922294a6494a9290009000925284294800480049294952425124a2104220529354888952a410720c4455252a4a08490a422a0a50c65284a4a2a4884108820106aca494d508210421110590932121495292210905a5434a1545928542a1022c84511eb44493554a42948944a65294a424a6854d029a1ab4a48495254a48842496a410854152524a68949474a514a12849508254a8a9415223a89250a8224844112529442245505554aa296b54c95582aaa08932916a80c207a420a5542550d0a12108108435124a051408114a11242208d4a0a8410a0aa292a50449948b5492a90c2074a84210855a5634aa942508480a089499459114a229022c845116a512948146a00d495aaa9554935922b04d5529254548825aa85290a105d6109554a51529a88aa2d2a550a89249008150a0804690829aa888a8e14aa8094a42452892152408214a42142150b4a514a1214a08424ad434a8642a48104a94215012a1e94549354a9295152a0a44125142948508252a5214a4214215412a8055348404d1484d489a81352d6b55284852800012942528050aa92c88850422329444a6a2956aa12929120221094510441ad14a109318968a0c625a508a2448a50891256319514a550821088a0084688621ac632aa94aa944211541108ca129291200a1ca3190848aa0aaa9545288220a8902a942826b0455529285250849424b541d08408421291511122a2114222529404255525410d420a42929295250195422a994a128424284352281ad1314d228a2a5250a484a09448a5245682a508a15124904822a8485084a10000492a944a5255128450a9216424084215655ac8aa5287528552aa54a448a4a914a5208928e885228514aa29148a2282128a52925494a823a50b20c952a254a448858282a22855216914c230090a48282a2a929296942550a49249241152a090254a2950152a252925494a8a950508294aa215479494a2150429530229494420441475a964092a5442940428b4289502a6554ca225282289aaa5514aa2912956528a8b251449a90428862554a4a490a921089891112a48a4910822020512902a94a529052c825116442a9112c50021495ac6129294442884ad6318414a2292a428820a8d424a8412a254ca22528228995292a104a5485088a2042a34a4a4a12829504295302a2068ca51841495214510545a44b08954a5149221241208ca949508252a2a8a4528a92a9254929408545a29529525282892510421403129e52921302c9235248422455226844aa521d492a9054a1152a2a502ca4a949282148891229028891552984a0a2494410a442ca52524a5220754a6a8446505164a2885229a9254a522c923a11054948928eb2ad6455210394932922504c9099012a921329264a4c8442145242eb2928a95110109492926514ca09925320a6404a6524c649849299243248244211b54a6328289251042910b294892488841d524a112a948a92952408486a509424a8412a5454a0a9112949e518c23152109514a550445326314a1045148a208452a94a0a208294a2a21104214a2a08a2514a51228244a520a052ca489415282148524a542144548f14a628429454914822895a12b225608ac28a5290a5109020202284d29265244a2a9410929505295522aa08ad64a4212a2908a088a58ca2a548b050d294a2112a88451095529458a4b1450882c49420a043d685a902a528728a949524a5494845488a81aa94c52952889228b4912943465152a4a540b151294929292114111094812102294a429452c44409a0852a512948421094229294a521228848c92a211084953225092a105214949492a42524a9464a4c8929492921489290a00a4b44a5249108414884949304255252a484a644210d4411529152422080010b2911294909220a440484421948220a92d200010959529224a444a5284a50849452114488c930929452a8a42a6454c0a891e84950824c8a04a08a4c8344a12492082148a4429454100040d4a12105004a3a4a94916522c2454a5294a0a291092114498220a9295242512294a5a965528a4292a54525299150949d482a88941128220b5a16b000107aa52824852a0a45254a5a49528494892910294a1294f1a16300a94a1904a11102a94b4a15520aa010a945a88a4a28555263194630554a18c0b4496810a6942a4a2128b2529492a44a1d089a10340a680492b4254841064052895a29294a02512a825484a81a492292548524a409552544209292088911023850aa528a1910842494a9248a49520496902c6842908421075112822400452a4a540b4508213ca90424a8490444888110126a5094211520aa325462a8c04191e844d081a012a52914a1524352415508a21054204322d28a4a5225504a909502c948424a5ac895911292a10511542288944a6529268548605a143429aa5129484528549488296542a5291215242948509085095410a86a54b4a113290929252a9480081104aa08542c92548004a4874952908295242a42000a949444508821ca844a5212947542035aa6b5425524a949509285204512aa215442280455d482a209422935a91252d655a88b22114a9080005506ad4a84204848908225251114220875a9112909291d610a08922954a921522c9499208851508296b22ca524d489290942125424a524a5484a8a2888a5352895048952849a92b52d4a590a3014549526524c04894849526242054a2284a2d245a40954aa9014a5250a28214942194a2104a00943ad10a0110a50935229455288851045112552caa494a5290929525284a148428a28a691ad2318908a548944168a21145228825209551515815451d285a10b2142028292a4ca424a8f54aa8954a52490a8a149529a942508490a3114549526524c8498c93112602125424a44943695ad2b152885128441044a35222a254a144b42128405086ad135a21412214a126a24c4c45104a40a5424a52948494a88288884354248848a548944914a2284a156aaa554a4a5222a1294042255048804454d105a113400555a2ab04a941528f21152880aaa1c94a4a0a900508296b010946ad4b104a008294812945ad695ac1482904a111220204009e8a5514894a0a048b5286a5352a58864a521308894a2d088a010aac52a515252a086aa955522528a8324d4a5a51491150940931088a58d62a410825088810105954b2a914a5214a286450c0d594a442c884908b21110888aaa3a904289422a4450882910426a2941a9052529292202940505a449489a8a5514894a2a0c8b4216542069452931488824c422216a54aa914294441094a122192a511294491092111298928a15140a28d588944228501c9298a88a1294212829252420a4f28894a4905220a01294b5a26944a9525294a50920205340868101135a4a94a2944285212282149a842485015634a0092216442400442a42a24f422a8255042a014aa515492a904a52451029484295d442556484248a212aa4d5085548a29494aa54a9294a528490104a904043ca025292a420724a62a2a84a50845ac894908283ca225292a521484a90828a45140f4ad295952b08524a514a14048a08148a54b421642826324c4488c9111050945425914a95490a912b54568852a480944a900053548aa895502955911452d6a54c04842008412a12d215a42310952a90aa8345455094a020b5912b22d548a404aa95452914a29008011400280041650129485210529482904a5350b594849a54a95052a2d54aaa84a22108221002d295925524213212442252a1900f4a2a525420a52528280aaa9a55aa52a4a148428821084200847a1432aaa451295552a88550d1a5230a294a5284422081290213d488924b009550a254a104a1528e45548aa0a34ac6948c6918514a5148921127ad6b24a92212412448481081201e844c925546895282a515295089410843a515292a1052929514aa085040155401049a294a225292a52125282a54d42528094a42452a54a8b2a2a4412954294a5084925120a04948a91324950a50e819269414a4a5252a084aaa11542d54aaa84a225292a10125682ad015a2294a4929488490c921112940c827a14b4286545488252a85928852864a446345294a5088449254a252a1128210892a514a1144501504928b21152a525424a145a8608a144a5084224a4a494a44d488a04822d10a4950211414a92484065454a829421220929a924a34944908b21106910920822421ca9295152a0a50848824a6a49288002254aa9424a548508822904420007a5088528821084210205a92b2909342084224ab295552a8a4512535422a521092522a85248a4910822100012b510880ad514a1214a9042112a2108b292904220002a6a44542511a4a2484442948509085090a0214792109108544aa88524aa495292a121088453d4b4450a25287292925291141c92944848108b5a1124220002a283956aa5090a1148a29104110d0ad1294944210224928921112a10e52126b44d4821088822904408441d4515528aa11085120a5410a50a25a5041116525294a490a92109522a4a248444a5288d44a209421280142934a114a514220842495232a26540c8814a684928842104a4288a0d52951542a8a318822102ab542145949492110401535226a0200d2a5650ac295842aa5094a014aa208812a9251148450a2a5285150025a949422a4a2c845128a21142851a952a94a0802395112284b25144a24945511418a54a145411282150404a50942082244a9195132a0644021342c945128ea22835a1214a1422084248428a5094a0148a20885a0a2aa51542252a0844552948211040153401005a11525124222529442825104a10940108894a8442248029001250129484aad5552a5482a901520f5a2a30428a24a5245544511a202c401800aa50911a89423494848245a9470a294aa942124100820b452a8a12889500aa005044a0883d6a58d6aa520821081210046a52a90c92112022256a5a149428a34544828104a554b14122844ab54a8485087590a35aa9495290510841908223d4329484aa550a4114922900520f452a8a1290452008220b5a86b53ca425568aa952a495490a9268c52a289442210922a82288d42a54a529424c282508b2525201201240044aa955509454a4a941524a5014a1e35a2949208420484011654a21422952401091492212294a528445292410841908222548252a858a484206292d54aaa84a49149028a950484a5414aa2a194a42550895242a49654aca9484288508a5494243494925082a514a211441252922a82208c510444a04411caa98102a4d148a164a28946a114a48532a092125121252825082188455aa5442a88142944450b2a5252a4a144a424228445008a3c10a50822a9012ac6554ca318142a450b25144a44a9494ab2951294a10128885108455210a50441128845100852888a1284548424caa2484944a12451294108a48a5498043008e9444208514aa284a9a94820804114a88894249288251252aa500211422a890006944c2085148a2812a51115350aa92892509494a65512006a4009528a2008b5254a4a9412a2548a924a2a944495482287212a4212695452a54a88911a95852828a14a915422a0353514a28842a52a91292210d4a52908288a3948b011554114b422944420c94a9294104a10844a12b29120222ab255445528a841e944428852949210a9a848432a445088a10120a928424842526a2108325044a356b5520484090252042400465294a4208220895102a55294a1092420485090854a049109201204a40845ad255a42b41450a5488a111420203545085a1081928225110900842152825294511045a92298108420843a205212a4212295254b5948901115492a82229469215242122524422412a8214a915422a8412d14a8a28aaa55541485210a6ad50a5294212085400a4450d212a421210822144a949210949aa93452622108d4489294952a1d682208828a62aa25544213428844210d4a5249549299250a4892912442484490090912a5222a82152898510a108a9a9534010864a5494884210e9412a445088a10090aa14422842500094a8aaa9a94aa92042128420a25044a3440052aa85545150442080469094942515aa2952a405400d5a0a900294a529040d425a80353c95552aa9aa5354108421004000f2426484410040945ad4b52d65224435550445288a408403d292a505252a0a528354c8a910430004414d08552a8855051504422c9294894910894a12522c4355524aa088a5084132842500094a90a91154110a6a52894a48250842009459095210934aa69442504404d5252522aab2554445288a408413d60a92a9182934410a52d2b24c8a110474a2a94428a5508495490851554114a8a528a404825084200945ad44a5294a4009400285a94aa5510aa0a0a00840008d24a2484412048949108b2911541154a2a902100b48aa895502a92aaa5553441484210840004aaa9294104a00943ad05252a0a528354c8818103001e14428845084a0012951155110879095210914aa10822100420d4a0a900294a529012d421a9ab5a492940948108958854a4849408284514a85488aa08a5252b4520294a4a25114aa0642548424d6894a488096b5956a25028891502096885495452a852944aa1642148004aa28454b55084210807a500a529085144424151555494d4a42144228006ad2aa5288148020248444500542875aaa35529494108801100011153d520a840aa5442512b58c90a8214a9105220a003529450424ad4225124952a44148a28009210a4002551251421081251a900252a2088382a2aa28a521042200058853108554a084a2294a08022ad6324a95228eb45468a529092948a52908514451c8454d4244286aa28a528a2a8aaaa4228510884216a9044298842aad154a16958c90a548891505220a00352aa8554a5454a4a94149088000a8a04844d6b4ad29052949028295042a080f58014a5210a20884908520010a896aa108421044201e94a294a084210809215242226b145004428b540555aaab41094490ab2115350a6904d0044a8c95510aa215042282108420024a3d2b58a94a405404280025681128eaa28a210ab5a294a20100000894a882288941d28a8514a5414a424a522281294f5acab512a4448aa2908b4a252a9254a4a8454d44521a881444a8890aad4aa4110222007a48494a5294250820aa215402a9d4a9168810843ad6b040142528484a048408d291242a91081c208522a8a2514414a429406ad6aa521481290010045a56b4a56284c5015094a12129124224244808952156422a682452454a0b4a21421214a114a45292208854a4a941492848aa2908b42954a9168810841820b548a0254048552a8525084952222928451041085012955aaab42a925488a9015023d6424a5284a5084889510aa2054f421242112a910844ad690481424a402420480084249ea4aca4490889ac915111292212752289aa4a211084229495204200875acab512a4440aa2908b5aa5442284242a485290a1111411088a90b210929a084204525ad28a525491082225094948854a484a12314a93452288a24a21108435522a844aa512a4a1092a921524f4a4a941492948a82908b5aa5442284222282214b4a52084a84a5092948894a08493d2424a52225042a08142a9425280512422484412ca2445228a04aa5109450821148494d6a9ad1085114222806ad2298903120ea94a9544d14421090429420894a5214a11283a5152a2a1452884508894c5294a42122a82211544a64aa29544d548aa8a4294013c50a5282a10469a85150954a1caaa510aa115294a0012aa84550e512422484411d2a10c4222d5420045212535a210a22824ad4358854a5214a11285251419093212135aa2b52a845500d5ac510202001d52992aaa555345228a2148428881009554d2b552802529485284a5094a010491ca044d6245286180432aa9284242122aa4a50348052a50e010a55510423528451202240e502a28129684528944224aac10852aa9aa8a1089553c84842144508748a94a42485410a54c829905103d0aaa15104944a2915482a1044208811100154a084a7a10b28c94a829100c945aa8a82a05080eb485610ac095801152a0a52d2000951494a909521084a4a5150a294a8294852804452a50242105294529495546aa4a532114a2290b58c6b084652528aa5110a210a9210a22a9348c6912d2214d089210b58294a8a949414a44c808901103c5050c2255294421075296a522951522009281051a8a24a52520aa215255210514207a52348c6912d221a4229a15342248549084a4555296a424a3252a219283051aa455488824a3944a42148420eaa8d549949488c8452888435544514a8229044108a2d284a1092a15548a6314c4a98848a52290529515292a52104296929521284a4a5110a214a511147aca558ca9084652528a95150a29088210822a9528921120aa52d0a552a0a440325144a285312114a15150a291292928908a52d14594a4a211255208414206410a152a0a5208890112022058c22a528548a94a8a94952829210a9905313d14494a4841074a9255242a45522a844aa51a8424a3252621928315060a356528ca4a51085490a511146a4228210948842425151a293450652526324a642210e25102a210355495142210422080408429a522a54a429452c0958a1052a08512a44a2112941252a48a424a2948d42428425080850a9ac93191aa52c21052a43a4a549414a2252511145a1152495328a5494a8a2494d2916522254a296242c4b4a16858d0a5a1434216342c2854d6498c934296842295221084a4a494944450e4a5414a550aa214945495042531094a4a41292152421131206204c0d594a9295250528a9495082948411548a54b4296152a69244245a10b18c48420e8552a504ca295144928905024a7a525484a4a5454a8294a2c5452a8a125249541294c4442808524a51495484110420a5214a0694888528a5894a5250a552202aca559414a22104214a2228d5242a420a492c82554a095212a22250356b25120a210b5911042911002203a21144125282525494a90948450a5214a09a9491846304c60152a4a4c4d54a6528a50449082944b5a4ab09494a8294a2c545296923d552541294c485208a401486aca559454a2a104210822a8d29112a510b11d20949482548752aa4822a5144a2851448201043a29244242844aa5205421684246524aa494c48428a283d5445152a29545082122c6a422902a26344a6888d109a202a9494a928524c5052142428484656125288429472524358a1488a88512a44a952a8491090944252328c6508c94a210a9214a4284842a24a4a4a449244a489421252925521d4a9546425100a21084906894a952210812109451288428850c644ad4952923522a51548a5a410a2104a90ea985510aa1118255292952014a7a95352a15192212128a0514c92489490949828a415545510828c8842484128ea52ca5242a484405049690929452110421084004a932a505488a9015021294250848508a915512aa052a945524aa40004529115148a210742a550922120a88492929a1124220b208085a949521252942524a2228a45141ea8451445152a29490916102c2045292a520a591a888d109a202a9494a928524c504210042269094212528852a4a5284a935609514aa2904a9129194232528a5220a421084091078c8918104128ea52d0a54aa442905048a08350884c6425142a292952d0a5854aa9415222a042a945521154a14a9220929481294b451544428840c64492909a952529292084a5ac92a2110940532250889248a49529489242c83521149921121d129a24b448529225044908901052922522149215532aa50a945524a95221086a4a49495292108422a442a5200486a52085904051d512a25108a1528aa4954821294f241132909251d0b1000a2ac92a295452115212a405480891ea92d129a24b448528224844808294912521442a285410a0014b5296a52291242245290b4949292908411104416000484a4c8a528a4914124aa115412a805104424a2948d291529490a408244a264a9414a910a5010a5aca54949292a104254b0a949528152280122d249a4914825442915212a414c80a921482225242103a10919454992532426442105248a2914129aca48495092108411122220d42c6852aa442a5200480021a8992a515492a904a42108401087a9135221492a5091248592952520009000425249510814c875496884a524410842245291a52229484a5252c40090004352524a4894152821085115222a0ea5252842108290800c8b5922b045248514a45484a9051202a48a95352a2482a9244ca484a04829c8840432154a5522484488528a4814106aa514411082a085400a2948d252a4a4c94851088a11042195282a4852a45294954ca104aa5254a0a92152008843d6525248a41084200892ca525252424822211252115220a43a912a9482920504254924d2444a4752928424a524a6452901049aa945524aa40a225442210414a47a525494a90945295124a211441288025242111454248848aa52213242243aca4a4102548eb295644ac855902084a8b251087aa6554c2a945520aa24a9494a9285242a42291542a68442a524a521410b2949484a10929644494845488290ea94d10484a4a2214422880420852a452926529292929643494a8294aa91452254a954a4842108221002d0b2a1489a4930912852ca524a643aa08a2a45290e94952528a52a21094916884aa5254a0a921520295250a485491494948204a91d4a854a4942409281052d692aca4a2c875296529251242244a213194945428a4514094948449e5292929521284a4859168895110a2114401529295250a495490a908a555252520a52a0a5214a001126452415224a441484290022a44148d594ab225642ac80a2494422882510021113521284214841aa5254a2a941524aa4154802210f424a8425082a1004 (fun i => tight 10 0x35800000000d60000000035800000000d60000000035800000000d60000000035800000000d54012001035500000000d4c000400435000000284d3c000100034b10040410d20100020074324013000d00080208033920408889cc72104212323b140a53ec7001801297140c418111c131e4f88caf512f3831eba559c3101ade8a108ab4b2adc275e7eb78d3a79f3a9b188a3cfe9378623bf7a03ce1a8ebe6e70a47dbe967cdcefd52463dbd3e648c0bfeeee3a1b333f7f1d81db8fddc39ee56fffd3f76d1fc751f9c6d9f8f3796b3bdffe5f595bf7e7bc65f5dbfbe5dd63bfe73ffe523fc7f7dfd2efbefe77e4467fff7ffcf2feffffff353ffffbdfcb6fbff7fff267fff7f9fc7bfeefffff16ffffffffc3bffffffff06ffffffffc00fffffe65 ((z4 9) i)))
def g24 := (vault 28 8 8 4 0xc8640f2987643210e9ba8754310deba8765420d3cba987630c7ca9765430bb987654320b2b98764310a7ca65432109bcb87654308f876543210878765432107f87654321077a976543206dba984321062987643210599876543105098764321047c987542103b87654321033ba9865320289876542101f987643210169765432100ddba98732000 0x471d001049538504831000a9b3874588385c5091024d141000e9c000441502207140c0441400084143250e00000ca9c00249192870088287450002004140c2051c0020e1500184142858e010004c1c1220c153a70100101c51c101851c1220e142858e002c50e012a501082858e0138549002a64e012a50e003050e012e500092a50980020049400084940c004142860e812e50e001018d941024b14305098038684802a60e003470a090e2009d1220a15082001c101009c0220e1a101c01c2c50e8028700060c200943868a093868001101059c2c504090400a1c0c20c14287070028700060020e16347010038684002858e041000e142c50e012854e002858e00101851d0020e182a502092c50e8038745000008c9c101c01c2c50e002a60e003860a88042001c042001c2c70400000849404004151024e1428540081024b142854308287050632540080004418287000628745852a50409000449c3850084287008638508001200e953050e80000841a0c200161018d142a7448532701002a747082860e001018c142a506090e2009c0004c1c3a50405385070134705023250e80305498100084182c50e003868a0928587081220e140020e1828546080020a1b285c50928589052a50e040e2001d2858409287000638505010020e18101801c1000a193250508020041d0008414385000838505093070a882a700061024c140008a1c28542091210e9432500082854209082001d3050e003050e0138549001000a962870688101859c12205140c20e1428700062c50409385050800089141000e1a2a7050928700092854d08287040028744062a50e092a505092858e092a5000810240152854e002c50e012858e0034709012a50e010c20d1438500022a504092c503082c5000800084142854e011220b142a5030828704042854e022a50e022c50e003a70a0838681000400a1d28541090820e142a600080020a163050e003a705093470a892a680080024a9c28700022c50e800c20e1538500861000e962c50e01287008628700092a50e002e50e000e2001d2c50e0028581881220c150c2001a3470a092858008101809c285400834702802c50e012874e00101c01c2c5000902004140008a1c0e2001c082001c385000804004942e502082a50e803a544823050e810024a1c3874a0228744042858e090200b1c38505022a50488285840928589022a5030828582080008a1c2a500082860008 (fun i => tight 8 0xc400000000c400000000c400000000c400000000c400000000c400000000c400000000c400000000c400000000c400000000c400000000c400000000c300040000c300000000c220000000c002000200bd00008041bb08010000b780000422b4000000a1b10c008000abc0112020a702810008a302100404a000000230993400018a95010010a092820004008b404022c283d100a2017f2004401079d0012400711c300e006f002002006d2000200069001c100060124360145d004000425b0180000054200d401450820401004c100840044900010440423810d0003f41004000391040401c30c02e02092aa42081002710044000238000d0001a642c002915000560800c9050125806008182a00002a12002 ((z4 9) i)))
def r24_14 := bids 4 (vault 3 16 9 6 0x299e581e7174cf28610202a58df5511c4f38b2a8a05924080486ba689627db5d448e2c81440c07b6da616d32bed32ba479a590280c0c2daa89217de6d848e2c810201216533cb13ceb2baa79850e2040192eae99a485f71a5913081820401b6d8db5d54cd1c0eaa81a59430000 0x418c401860810e0030110302024087183099619803a3051220c8c01380a63b3018c394c060404205836008c0ba0600c05900b26081370300199818871b8a03a006618b602038201820300c0389818c20400a0a10d14008146038460080115c1119400c505202d438c283d84214044808e02270258071809e02e58ce1c7910f064040303794c86004e7206a873301 (fun i => tight 7 0x1f400000003b801281886c05957810d800000001ac000000073008012816340400040c0144000017810000006c100c808250280a540898008b000115100402a5d440d70c430a9924102469815379064909452285c8ba3a8900ec058910 ((z4 3) i))) d14
def r24_23 := bids 5 (vault 3 4 6 4 0x3edd02c976408ee54c18ec8302a990c00 0x739808b04acc397c61628014c2828a0e181816d18c4c (fun i => tight 5 0x1400000000a0000000050000000028000000013000040008000410203c20000001c00000004c100000024001880101402000210800000008002c00200 ((z3 9) i))) d23
def t24 := early 2 4 (test 2 4 (checkG 2 3 (pull 2 3 d23) (zipF 1 4 (pull 1 4 d14))) (probe 1 3 r24_14 r24_23 d24) g24)
def d34 := freeD 20 (vault 5 16 15 8 0x160f8b0480561eaca39a85807366615c574e4538231a0500aae53f24fae8d6ccb2a07e5c544a4036241201534dedd9c5b19d79452110fcb8a4806c482402a2c524bc540b831af2aa6219f1694118b048053b4b09f867d786f62554437322518130e0500a6091106f4ead8beb4aaa096544a30261c120149f2724e3a15d1bd9975311cd8a4906c4814028f06057d14ac441bf34b027a31694118b06805120a8a39e998c776a61584742311c130a0500a0f1190efcdad0beaca290765c4a40362c12013fb2523e29f5e1cd9975512d1904e0ac8844027ac3835b12eaa27a51e9c138f0c8a078502804ee88c87827968635e59504b42392c1b1605009cb92916f4dac0a69c8a80766c5a503e140a013722e2ae9a3611cdb995815d18e4a07c6824026885e5bd754ce4bc53eb633ad209e0f8502804c54c0afaaa59c877a71645f4e3d38231a05009729614f350af0ded4baa896746a583e2c0a012b92523e1a05d1bd8975611cf8e4c06c5824025284a41bf3ab835af2aa61d9b12900985028049bcc0aba2957c776e615c4f3e31282316090091f94f453b290f04f2e8ceac7a684e3c120a01215621edd9c5b17d694510fcd8b4a08c6824023e6c441bd34b22fab26a41997148e0b8902804745a49f968d88837a6d50433631281b120d008d432116fcead8c6bc9a806e645a40362412011846723e29f5e18d48f4e0bca894806c5844022bab635b32eaa27a5229c1793108e0b85028045099f8a85807b776e655c534a41382b160d0088d551371d0af0e6ccb2a896847260562c1a010f0b431f0af6d29e5a05e18d792500bc98440217941bd36ac27a5209e1b99950e8a07850280426faca39a918c7b7269605b4e413c37160500838706fcf2ead0aea492806e5c5240261c12010502e2ceba66523df9b5511d08e4a05c4824020443e39b734ae2ba7209a1593108e0b890680400c988f8a817c6f6a5d54433e352c231a0d007ee957453b18fef4eae2d0b6945a402e241a00fb26b27e6a46320df9b5714d2904e08c382401f0ed64fc944c037b32aa8239f18920d8906803d719c978a81746f62554c47322d282316090079ab39271d1300f6ecd2c0a6947a602e241a00f0e6723e2a15b15d3904e0bc9884705c381401dced049c742ba37ad28a4219d1a98118b06803afdaca3969180776a61544b4231281f16110074a3391704f2e8c6b4a28876544a4036240a00e6d611fdd9a5815d4924f0bc9884604c382401c98d653d146c441bb32a8219f12900b8702803885d8d3bab5aca3968d8077724d2c271209006f5b41372d1b10fee4cab09e8c62582e241a00dc36f2de69f5e18d7955412d08d4905c483401b28de57d350ca45bf38ae2ba31c9a15910c803595b8afa6a19c938e7d786b5a45402b16090069bb916f6553491efce2d0beb47a68562c0a00d056826e59f5c19d6955311ce8d4c08c4824019bad24dcb44ba2fad2aa41b9914920d89028032d1b4a396897c736e615c5752412c170e0900643b59472502e0d6ccc2a88e7c6a5846341200c5c6d2ae9a86521e09e5612d08f4b08c58440185ede59d54ec43db12ca41f9b16940d8702803001a89f9a91887f766d5447423d2c231a09005eb33927150b00eedccab0968462482e241200baf6623e09c5a18d695530fcc8b4907c683401712e663dd50cc47b936b029a5229a178702802d59a89b968d80776e65544f3e35301b0e090059631906fce2d0beaca2806e5c4a402e241a00b09611fdd9c5b17d693520fcc8a4805c3814015d0d451cf4ac43db32ca8219d16920f8b06802af9b4a79a89786b665148433a29241b160900548b190f04f2e0ceb4a290766c42382e241200a6e7230edaa6623de9a5411cd8b4a07c482401478ee69e35cd451cb48ba339f1c98158d02802815948b867970635a493c372a25201b1209004f03411704faf0e6d4cab8a67c6a58463422009b86824e19e5d1ad7955410ce8c4b08c582401320d04bc540be39b530ac25a31c960f8b068025a1a0938a81786b665954473e3528171209004a035137251b00f6e4dab8a6948268564422009166725e2a05f1ddb9a5612d08f4e09c5834011dee05bd550ca47c13eb633ab24a0178f088022fd9c978a7d74635651483b32291c17120d0044c3715f452b1906f4cab89e947a705644320086a6e29e7a46320dd9b5714d18d4705c382401078ec61d350cc3db72ea6239f18920f8b048020199c8f7a7568635651443f2a251c130a05003efb59371d0af0d6948a806e6442382e2412007b46c27e6a1601eda94520ecd8c4b09c782400f10ca45c13cb82dab28a61d9b14900d8502801d8d7f7a71685b4a4138332a26211c130e09003a1d513f2d2300eeccc2b0a69472684e2c2200719b936f3ae6927e6a25f1cd897510ccb8a400dc1564fcb42ba37b530ae27a3209e17930c801ad6a4978e89847f766960574a3d34130e05003465392714fae0c6bcb2a0867c6258362c0a00665b531eeab6a25e19e5d1ad5944d08c684400c615651cf48c039b732ae279f16940b89048018169c93827d7873665d58534641381b0e05002ef551371d02e8dec4baa88e846a50362c0a005b4a522de9b5a17d695510fcb8a4705c382400b1f403bb734b22fad2a9c199712900d8b068015bea89f928d847b72695c533a312c1f1a05002a2d796f65432906fce2d8c6bca27866342200516ad28e7a2611cd9985412cf8d4a08c5834009d3544bc942c037b52eac25a31c96138f028012fea89f96897c6b6659483f362d20170e050024ad896f5d43291704f2c8ae9c82784e342200464a724df9d5c1ad5945210ce8d4b09c68440087b5c55d14eca3fbd38b029a718940f8b0280103eaea59c988b7e6d5c4b4631281f1a1609001f212916f4e2d0beaca298867c6a48362412003bf2220de9b5917d492500dcc8a4704c28140073a524fcb48c23bb932a8239f1a980f8904800dd0b4a79a95887f767164574a3d342b1e15001a39a1978d7b491f14dad0b69c8278361c0a003132d27e3a15d1bda94530fce8b4a07c5824005cc504bc946c23dbb32ae2ba5209c118b06800af8847b6e655c574e4940332e211c170e090014e961473d33210efcf2e0d6cca29076643a002712f2ce9a8631fdb93510dcb894806c5834004846a61df56d44fc540b833af269a1589048008349c8b7a71645f5a5148433a312c27160d000f31a18f857369370cfae8ce9472402e1c0a001b2362fe8a76420dc9a5814d28e4c09c7854002f85c57d350ca45c132ae299d1a96118f02800538c4b7b2a5988b826964575245382b160d0008e9b9977d5b41271ceac0a68c8278462c12000e62926e29e5c1ad9955412cf8a4705c38140017a483fbd3ab835b32aa825a11e980d8902800264a897827d6c675e59544f3a312017120900037908f6dcd2c8b6ac9280766c62504634220004e2825e2a1601ddc9a5715d4924f0bc68440004c4c47c13ebc31a9209e178f0c8a078502800000 0x2925294a494a42506a542850a942949295264a290941d084a295250a55514455144a55209aa942a2ab5a2ab48c1124a52a4a5282c285086145494aad54aad072acab2a88a412943410820a4a4404a522032ad5294ca42a41545292a14a49aa9328948450eb24d629945442290942042908b54a11421142ad5419220a525324cab5425322ca55a8695111504242aac86952a4950a4942a4895685aa4458c1091544414a55a26a94094aac832a11494a925146a390a35525491552a4d20252851a92845129189691291342c8948948a510355254152944096929068a249452944a51245294a2ac44a50a14154a948651128355164190a140a9459108428952815522155021465aca44aca4222941510900ca45aca452a14a514b0a1254228342421421202a508a0a9448088a5094a2c445528542a949516224954a42094410841c94822125492b290eb2915459484a4a52a425242ca842ca44529042a4a9220a91ca85486a4948894a055a16aa52942ad44a5488811692086328c94a9054a804b15289291101ad6b50ca31842318290850eb4a514a494411287291004252824c6324c630228b5228b42552252a94a25492a109295492854929a084294a2d4494894192529549521568252a444a454a8ca220444a5042a54729113211028a094425284aa52951252148951a442506a9256844a5529487424a4a910a94a523090a20964948528129221284210941a204a0d5205442948952228304a94a50682829445240a505291a94a2054a51028a0141548aa0d24524a452424522529525294252851452108a28a14a5102a4a509914884a5032d6020d6b440642288354a502916a2522425220210a44a86a90284251450aa08a21105556a5556245154a0ca528a54950a94a29524c4552d6b29110aa0944520845294a0d494a4a454aaa251148212a50c92a529122946991521a214a148b415294a104a5094a41004a5000a506a22941955444a1094842922ab2246529292a4a145a8d52948aa2d4aa2d07281448a052452883528b40c8484868a526528094494842808312d0a11252110502a1452a14501294808a22248494a6b590aaa5268a526528894594945940312d4c989141508280d2052a94a414b290d48888b1424508c6aa420052a9435292a0aaaaa84a94a829420894200451523aa452552954a92a2a92a0a92a2d108041082410800e94a5529148545294529102ad641ad44148ab4148522294a506a9486294854a22094a509490a494a5494a14415682156854a95544ab212950a162a509281483215681520520aa8aaaa8aa0a8a529458d135224352248552541286342163412529295444892a550310c68a52942a492552a342c54a1c5292c52909294a0e4842122108504a941508420a1084068412952a49294d46a1084121282408420c50a506a44aa844a9529506809681a20520d4a4a88429084210d45429292205448a494a522ad08854ab511044a84b24282a491452a142a512950852508421d4a85110440a92ad54842825110042288a446a5928458a14429144088220a444aa2548888a2282a51145ad6a20c0300a14550655525210c1210886551541804308042210430104222294551294a8a52a5434288a1088220d4a25054208828a22812c50a0a94a5054a554a42904aac80aa884452924529044d1550d2b20044210835a884a529025114a0a8429284210945528b4a50544213042129aaa83886b4550525504222949254a2506522a9294a4a29544510895ac441525294c8aa12905520894a088096b4a92422d53508088528752954a44aa5295439084110841108011d48450652954a44a0544a501ad54a0aa52a86a904554ad449aa6a1aca52115451494a524012a105a96b0216b00144a5282821141a294a94a042d4b51a8842864a5292925129210b48849489494884d452952944a2948aa4a9454a9444294424a84a0684216142a4485294154a251294a1525295252829442888a212a522aa52223049475a4a5584a4a294a5a4a444a94a0a94a14a445064a529292549489494884892914254a42950950a292922129090929434294aa911454a4a3114450a9252a5092892450e92495442282994075494b4424a94914294a044a5250d6492a8845053288e542565291529528a28c8a2888452c4ca4ca21ad4b1a94b190a324ca4444a4544a441254a3d1292d1252d1252252450a528965222825a4881aa54a94a4450a322509522a44504825282a4ca2529542954b594a444a14a4a10a20a022a6522090a5090850d54a488a2c4544295294885a96a39448a0d0a54a950929109064a212a52c9520942a5282a520825152192628822285469554694429522a6245114a20a8a29652949442290422050848a8214a1ad6285495211112901129011090e918c9342a52429524214948c8b52952a5464192883a90921064112a4a90684216542a48a51074828882152228641210921525295212942529088a2124924830421088aa428ca524288411545194849108490950ad550a952a5482a5488421081550920a529490a49094421035a9248948824a52394a440d4822d104aa6b590d084482929101a5649925285495254112254894aa5290889494352910529102aa504aa484aa4045112914a5228882285449494421094948752a10a94a42a252994a45486122d0b424130485094948594848a52419292a0d252914a8414a440e542d1294a444a508429482a9489a90891452414504228a54860a249414a4b4908414a48aa1241a529252892285291c2254a94820ab52c831a91018a8b2501092564425642256402a9459100848ab1411442a44a948728088a5212a42125296441484129646ac4450aa329014548a511154a4a4829086a21101a529252892285291d21292945490884108441154a49294a0294a06a9110a81102208480cab2ac8a2a924a50d4aa54b14883148864ad480ad402a08880ca42405529495290852a56a8508052a5439292a0a0849111500a945082a50a8511645114438a28854a5254a42425142568a14608125295252941155a9155a1a4a2ca42288550c2a8a14425290394948494b212955aa955a1421412081020811695084821243220a8492944929030a5250ca42485242482a50a8850a8411243252940c9449484410a944a5529495290869a90414a9420a94214908424421094452835a1041956a94a6521514a15142128a84a8a841128508421084a5028155282550821294a12942114a8494a8411042482442841a114a9289212a9412a8410aaa4a831a52918d28a528452252422525408420ca4a486812a94a55084088694a841a50820d14a1288949294a0d29a08254a8419514252a94154894a14a108a228829a52a18a94850a351292949554a9154a8eaa50aaa109444a5080a095a5455a5415a54f428512a2841928435294252842211291a94aa0654a552950852a24284d2a592943a950a924921288a5064852a48429321506108421acaaaa88aa129451a8a8525249094a024a4528494294210a82552950ca4a5288491155291550914a528a9a54a9a5070a54aa50a824a5210910a50634a9634a8634a146aa5281ad6a19254a1252a50842a092948511ad44949644a50a2a5423084210ca42a22950952a50d524d432a2432a04294d284929441294591055910542494a2414a248a1448a002515aa514a924a51649a28284200840002914550aab5a844a5102a00001a910a09114a8614a554a0a0a55282550881510910d5421253188aa402948a5452a5081088220c94488692a28a4108a0108689462290842528914114a156555044802834486a1a940a95122522b518621885440c432a5089486a42294222940229454ca31084411044552830040342a95251202a94102494a12a4aaa53188ab548888a544a512092a94294a954a422149084244210a895092552125420754a12a54a4a50a48826a8822a59484810848145249442412942a8e5550a4510929ad46a525220caa208aa3aa1424110915482916294908490e0aaa4350caaaa104152523aa10852a52528521884210654a88a54a0525253252502428424214212884928829094a108344a52a54a4a50a498a2888a2854a8424a142146084a8a29115510e202894a1505252121a21420a9551120848a8a151402890442472a2852a08494d68492924ad4a28d6a25290910254100542a2529220210a8a1514924941208b4a1035a08b585121ad2829292940654404542d2822cab414a9420a954a22aa2548451329488910848909028452951092510522aa842aa822d109429529294292628a122924a21208550ca8aa504aa1043a105252a8452a822c529210922d4a52a91040a559543454aa94a9424294808a1040510406b20c954a1449a108921084a4523a90849464a1412528549524294d0a15288a0d284250842094a4410429452a4a8a110a2528840a951829498248428531491495253294854510a8410a2a2a54556a514aa42868421651929498a4719494a510a42a603252290a11528684216328a14994929949299292990909948514c51594948490a22262222224552050d0b140495ac429508355165294a220c4a3a9131a9111124851248424948885442154421049490a2949425291129628156494a884208b5ac4252288142842a25294a48414a4a1949250484248349494949082511440aa44206929292829528214454c045440aa52601515450a8a52915250952501525128a24a529525294041894952a6152a212414a9949484a122414a6aa94a55225214921d4a52864a51484a50554a134410a8414a2949449293092910450854108522904286b294945924525248521122ad0898d489108522050a4902a94920494a0414a34a9250d652928b248aa5296529252894875516518ca02148a394a5221649110892854829432524a1294b20a912904a44103294a442492424903929044210814ab2a8429214282145524921a108594a484a6521a0882064a91554a91294a4754a12294942a4a5251249512482524a2548420654950a524852548894a5224914522508150a52a91040ab2922b282044548729462a4a8a552103a254a508a415490506498c642115094208451092494aa94108941432d6480894a50510405252911452849494a29490294103a412a490a5490852262a2494a2a524522294a22841495a14959149581d29294455484554071ad64a4a8a24d2490a48a28685541328a8482947580208a54a2529434d14a0a8959152450a8404032945492aa022108a0ca442a14a9214a814b151248845094a4a5510855108a529425294250884214b11214a914b050ab14290529055ac232528894154841545ac225a210a94a0a49151424a414a49294a5505255110451055294908414a54a234d54a42284412841d2524a52520a528448a42052494a994542494a2494844a2854554a1254a9254a814b1510b1510b4a482a2d24a25282a14a452a511294a526b42894a50d29290445484454072528894914292952829501229020504510a94a4a94846aa2521a108494a494aa4a1d4a992a3248a4949112948a52247451081428a9420a92d6521d6a4246a422a5190d442104a928554a521a953254649128a4028a5028a429292506aa2943294a41a94a5a94a494a491d212529452a94520d484244a424484294242842220880d482906b09294a2144842101aa4920a911928852895250d2541088528552a64a84902510a3514a512a4a124a92912a5112a10d4a4a5484a44a4a4748c9548c9108c90a514a122241222064a0880d0a2906a5296852952a92874a94b4294b0a94a3129420d1452854a41525ad125ac088224882204a414d25225252209a94a9294a4a49455294a4c6851484aaa6955110128d3529441528552514aa88a252a852d24112a4a5054a5282a404a1ad4450128a129545004228a925282a210aa108a555543a494a0d1292ca548094aaa90aaa8515402211491846019095490950456aa452aa2a4052a94a9294a80ab18c14aa94452a4a1921292d6aa12a4a50440528352d552910a452a43ad68a9252940954184945041450a850c94a52930a146455142294a2a568a520254a5291a9545064254a4254135a28880948a05148914a2aa52410889108811c94a9414a8094aa285154022110722909221082925292528a1524a5294929249204b4811541108a5484455142214a252a842524112529486b294a290c1544a509a149242a52429524214912a84a26524a5291412a92a4528a92a142942a49429494214412a8452952112881528949534289042950029488a206a950a94a52290954908544210a2215222842205025502525241ad2548a15214894916492889490c24a1028094a1aa652452a51484aa4842a229548e92949544a44aa4a8452a42aa5250904aa884228952a9108425084206aacaaaa88a552a432a6a9090841109490549aa442114554d6a1810850a94a90644a4844a484842101a52a90d24a4c8b59250a2a508288b5916042902a52921aca524d52a2d2021ca8a5288422529a955449242295294a9094a8b294845144b04a94a50485a5123215440d53294a428aab52aaa5295495044951a512102a50484126a24c4840c484144b49294a209041282a50081a4aa5a4aa44a52a4a50a24a52114513128a906944a92a14449ad10450082a94514caa5425281a624206242094aa2134548842106aa2545ac042112880d28a94a8a94a8a54a8a1428a92884225298915440884226a994a5214154a15542152a4a8aa4a82a4a8224a901804a1955529554a4a1144a11022aa92d0828492950a900952a5484a528a1804250d50a2a482508a245032814a452a42ad52a22285112a51d108a41088142128e42215294a8929487212292122024a851112841565424844221295165291652114aa54832aaa52aa952aa84a21488004852d22209449a86494a92221112a106188481aa65255284550844292a2292a0292a0092a3d2b555295545094c5010a848825222a12229e42aa8324a0b048029929452d6042d605429540d54828844489545282a5252148aaa148451524a548b58252828e3104a3004155a94425289455694556094a943a4aa5090422864211529a2842114705064aaa94aaa903ad28a1044511529886a9116a111554a28724a622908a28c432552a51094a1a884228422911450e94a2a084a1424c52911494a28a52d621a48454a5311128a10a8a24635888444084040eb2a942915542908a24a9542a6aa108454884508a881122255155aa8aa4448811488110c952948954a24a11110aaa11688886b5aa8321554442222a494a0a91552288894a4294a42115452835ad54a408a2008839014a52a9442a902d4a124929225014a24a514b4894948948211035a514a126284888808884a5145925315488448a8a40a8a148442d64a52529208b488d442104421055908884a62225142151445514a0c8422084220a92a103548895088901262aa514452625a2a518c432552841094a24a44248545152988e214d155a244a91082910a2aaa940d2aa942aa942aa52949a24842a4842151449d4a0a4a4a48525292a094a2ad689ad289829528294a505342d14a228a14a821488245110aa482850a012d5520d2494c894942494a9421162a2089491a94a254a5494a528721512442a42aa612aa212aa202196aa9068aac9284244a52921555525554a290841a555904aaa9035a552a52a4a52943ac909916b224144116b2222802150a90a8a511440a451aa9482108252aa40d5202542022a9548e4854a08549522105221050010b1925311050a5094a508458a8a5080250c92a906345294a45125294744445290a09a54a9a10a44d1490a94a404a280935094294a524228a25514a294a5155012aab542ab440d2aac83215509a84a9a42a44aa4452aa54d5482d2021d4829494a4282528e2a54948095400146a5010425642551520d6b44294a9000028d08420294aa4122aa50d28a9428a92950a84a52128a51544021400204022840028b1294b1094aa5290a5210420a4594a422d0b51522948641900b4a544a2aaa5a5142914884a942242b5242352550aaa492522a5020905125552a55509284112840092949412952a0953050688412084120840074a52aa9254948843ad4a4ad4a0156555294aa094a52931a504422542a8242949255254a129444268a5268a11094a1152aa92a554494084840842a91550a0821051428452aa85228872211058d2858c283520120a88aaa88aa0a9450a5452a5450944a512949529485290948a2210a8a52a4c14529043a15545292914a52106922094a550a48284529492291258c682ad6b55492a420421953050544a5142a5529494aa2248a9514952a825294a2108914a5252145294aaa0e29496294851452884a504a224a82494824142910439554a95542512b450ab4502b42a88935294a2a4948a94296942864192952a288a52944211228c9545220a1290a526a448944550349515491042214a391089429422c6341d529515295092528435288aa95282210820c44a516a180ab29294445055a2152052a25124a1488214a525292528ab220a92a2a92a0a92209494d4a4928ca52845288a495283a2285095252868492952a2952a09294d49294945926a2a512a9069514a49aaa49aa652514841122252949a1049252a90d2a254a9254a821450a106524d43292892908825512a2129515529aa89250a5290949a10b5254759565595555914435550a292b514a49aca48aa6525264a4120950952ad4a42206a9564a955494a6a3902b50a5321252210a52521284d44a2a6aa222a2412b5402b5220881c88444084540844294a11108428885084a2c941ad12a524a914a52506844508929445495454952549503a104554a944a52a1964948545451292104a52841aa5290aa518a508a2108a0e9252652928b24506a490818a14254ab5214881d108a46518a8b2528a25108420a4511a5251252110529484a4d48294914549144ca4a4c94a4c9494c948294a23d4a8a0692289484500421072929329228842283a10852c9341554a506b2a46b2a26b2a05094d082a8a2194934549344464a4264a4064a21085210841493444484510a22094a144349494a490aa49083a924a09544511445094421544210a9928752888a0114294a4a4a48415111aa6a450aa94d1049290412852a248a51141aa6159494490944454aa228842153250931880359494a4908a2a6a92a6a82a6a55294252940242951a20850684929494d455210928c9422a8aa0ca31042310422100e52929292104a50a2482942a25351488012881106524d55252929928842108a556a04214254a4a2208012529a909250aa51142a50a258a942a48a1092828855252928928a52946952941949459094512944506b4144319294a294a4449438108a0a9052a088a16b440c52a2035294b492942949344c24a294a41d55420a828894a0894a08455951284268251422104211424a528a520a0a5002a50a212288a0d24a51249a0a941454aa504aa10752a68852944410838c555825554c555214a2210a22c5294a48aa92b450e09048a5a944a52aa424102284235514a551421554a408409084010e515552528849514418c4058c005140104294aa8a924a644288b155472211294a84220023a2ab5a2aa5295481d14aaa8904281040a145129450a145094a0148822095a1495a144a52aa32cab50d54a4c635aaab2108419084111651555252884a552a1491552528a1554aaa2851209140a241124950831945058aaa2211550a948224b5a910440e902094a5544a9450184a420d08aa914420954528a5ad45555695554a294629846294a8a21a54aa109148955508a4a5055921322944482a838ca420a6314a5084914511144208451154a550252944112aa50d1084c108489542a4425084a92921a295451229140a21a094a2014a152548e8a52631ad04204842008929212929442921428214254a94294a914a942d14aa28b14a8314a6a41129550a1552a155094a4914a09124a54d20a93194842845548255454a2929082248a549654a890a208318a491884822862921629110841ca494a0841095252484a10494a52551082a294910832108221d6aa54814a96aa10e924a64420a128a4b155084929218a529411542528a19628a064422a4222a4022909484b2a50b2950b2850f58102a526842c943945349451492534925149051444a4a4494a4484a2948129081511440864948522228552c941aa6545508a229210092124a4a52529a2528a24a42a084094944842822285ad5222d1010c8455250809252a0d2a510882a8545228a2c949a9003a94445252914a4a52484224840111149288955552a8aa4046822281520aa45129451011a2085054a4503442941522292c514129442214400954228224845292949426a829428214a54c1055248a45128146104064948422108a12a8a52a8a112482086484d4a5284492a6a4a51029108a9088a9008a4a52124a552a8925062508a45280b04d449222a4a51224d20049440154925265448a504d532928a52808528095522aa24948a9403429442a4aa2a08a1ca4a524a502108a8e00800245148451402aa655550aa009001a948a909250a28a5434406aa548a98a1432294a11445125421100528924128312294a55042a024a94842554a51a934a96425164210e20296002944a4a44210842929144824a2d4a51d62852901a8a145282948844a52a2a294a500a51108251042109129151011455a94aa5228410843108420c524244242294a50d4a4d482108419287442052ad6a2ad6a352a8821084114825144210a4aaca4aa8a0aa88755294a4908a09083826b5822b515520aa95220aa192954210494084842048408434104a0c4aa5295511284a8ca54d4322254a456a5aa0439293525084129081290210942255420548a52874a294a210894a6a455104504840d52815522109280d4b5a48480c94808944a1083a51028a295125421050910908129081086a406a1a50851064a1288420548a54b4408b2128b2108899488880882884858848415101aa62850aa192954215542107528880116a281042210841408a5295492954116a5a925242a524212912929108928254152ab252aa22d0941c1042c10028908420350c94152a454412a109484068a5294821548015044509222144909449084394842554a41168910684110318a62a2108842682288449492a949294a5222d294241541265220a854d530a204a1086a4a442108425292252522129221a4a9a92944894a4d54a4c48210874a2441ad6828d682110441ca94a0654a250a108a54d080210854a541a9555928844c2a8128842110849108408a250c94a083252852456a9909452a4052a004a568295682510352a94a24a484ca48414b5a8e44522329114aa08952d48a2aaa1a144a529202d2951d22a52941a953220e210090855454909522a009456a22a4045294a2d682080351a484206b242545ad44a508452aaa12aaa3452952944a15141a8a9410914800840d4800d46422941aa8350d45150494a88412d0210d47292525252822888521154011541d48251294a084210d4a0d4325285052a8a14542926944a52915025ad025a269511081a9021a952428524214559252a25281489432914a0d48aa25295050a90c84128348294a506a54c8a3529542844212534a124250a94a0a54a89440d5212d5212d1210d4d2a4552a2552a054492a84aa442549291488a5425229621a8d44550254a522209429269592694291011cab05124aa0a4a295084284a2940954888ad44252902a8a0a554a5421541a134a964251642108880914910929129291090910894a5484a50c54c8a1a210a515541088250500250aa5285152a9042a8a1414a0084a00045a4a459114a9114852ab252aa242aa22d4943a08528544a502912852a5152a5110a510a508452aa84114a12aa875290125294108421d6a52a94aa10021000011229555428a9411094108894488412954a2154814a89521344164aa8eb05294a0d4899106a22aa1a484a2c84a1294a5129410825a8ca11082108852925129210a488439154a915488ca4452a8242a8229082506aa0d52991055a086522aa1a04b54d282129481d0515054a55504210a9a206220941a1155928844a52a44288128842a108406b24a408128490928452922288a52115411529484855243450292ad649448a2ad444ad10a52954414a518824a0020a0a4a2944a29428548742894a52025a5683aca459154a9154952ab252aa24aaa225094240144294aa04a44042a50285ad6429510a0ca494a90212102521021104a5242a22a812944a0a940a111228a85aaa52108528a9518a944a52a4252a42210a0d2b4acab4ac2b4aa8814954a514a542828410818884a52a95255202542024a4854a08544522445000a4850a0851932109221084a5240a50409252a32d28009555504b5a54322a141ac90a22a44151490514104a94aa62a50a94a9514a004a528552908a555425294a21029156a904954a894a9111042851a51518d14a52a2a5292a5282580a450a04210421084324948a8d1495292152a244a5510a94a52694a108148d45290aaa284490a814a4a54a4a44a4252528a22095a854a9103404941a529451029115295088220a441094aa28a5290701094a552858852588424ac92a22a45149252a14a40a81928255514455142080218d6b10a5252852aad090020490c9412910a0d0a5290a528a524a8b5ac4518d14a529021294a0d084248a2129555108421214ac54a910524908a855495292152a24529200a6421244210821084294d62590a8252ab42c4292c42125520244522068a52545451292107550432ad68882942ad2841294a0a50a89042088b5508421114a52934a504a210845554128843852aa842aa5295152949295142ca0a5420a529414a941096b5a144411025225414a5544a154208401084224822529404294000e451094aa284a52948ad6852010500004a08940c694546145294a8294a41088a102529a444a909a4109a00b21549504941529010ca4954a29544510a922aa522aa122a929480a4950a2950a095294402100000aa528654a542208a2a9114924a55428a0a9502404252955aa155a16a8092924a824551412d6b40000010844a052915495ac895a886920aa44a10248842092b5a8695ad615ad542008655488514842a2552a254a495351c48802955a9688112225048810488019494a5494a0421546852a422d1024a5020aa52204220082a1484854882952894a552208a41d4b44094a90aa940a35ad452221102210490aa3494a4494a0222881c948126b5a8a8948a8908a8848a8808a34ad54a1213142434a55114524195288288a51154a484a2908829084952a422d1028914952a952c04a1a482a91294048228e454a149a08b215472114a1088220a2852894a90a94909494a0421546445101ac509520224a5221d10a506524a12915494a4894a0895aa4418a52855242210552085524882105494a5484a442154752553290849a108352402421022a8491c8a210655ac9429092a91055a889542a554294822284ad52492ab482ab582ab41aab2106a90094a124504d6504544a9488a90885221254a0550cab54a942125421210a9210a5144421088a1e255254aad54aad09012894a108225522421022d6b415242248894c0884a91511104210a9aa444529215205522a4420a421c944248442210a5090a912494d112109021086110441490842a289156a91292a48a524a4b4a48b4a0872ad52a508485084522284ad24252529108941085422529a06518a64510908a24842108514841928849088515444a2a9210a521093521455ad291ad28a104445292454a440ca9490504450348212a252894a443508942a529148aa5052989035aa534aa52a21083528410a54a50844a0a54a2a52a2a50a2929085094a4a221084550f2089295280208823926b5926b4148312064a21132a28490847045028944852a943208211128a008211a535a12424888a00e8a104354a52a5108822a83129410c135094aa50a52aa928004455506208821a8894556a1556211d2894a8a42911550eaa506aa10551428722a941a1554928854caaa1200121031084a200445aa854ad430ad42a112854294495129522aa249541a942085255510455049289214a6b40d6b10a14a516b508844a1044a28324d6b2456a52a8042a804282000c081029345164aa8d0a5283422aa995142210490a535a964248908811008004a5280252802490490c010006b54a434528012214a0ca9454a5454a14525210108aa888aa808aa9d0a50032229414caaa124211112a504a4528300c021a2508491551452aaa6010860108e4452908a0454a210a284254d5432c8480aa940aa90088820840208445289010890289421249551494a420299169150e90495342a852552125421244212440852a9442a946a29505064a10aaa28545a4088a948829462110a1aa1455088a4d252214a4014a82a9242865421435aa8a1ad6104a0a5420a52d6042528a8528a4244428e9494a9484945290a22289084201a953242948220851a84a286219284a5404441501908854a632151501c8445214a2a10a294a520a12916528108a52855aaa35aa934aaa29114a9114884a64651085288aa156918d2918a53422524212844c9558292a5242a5448452941954a4529514a9512024a2020a28aaa886422aa022a92a514519489252a3252925ac143ac5050d6a52c412540105094a89252948324c6324c4a422943108a5108a41510a228455008548ca921035ac14a414a222643a29515024a129442925290a8a20e552954a5450a544a182881824a1908a542232155511a2aa206498c64989532a14a45289252901ad212514a52088a1a8948860192a01829528c872944a1a22324d551455511d0845294528aaa20d48214295288284a42a52314a6854a6844a4854a48425225306a4206b55450229455aa888514a25520a22085029511a844522929229090e95296219294a4404a54081128a1a251245150108a51a944216529145080a8a2928444a80440544a8aa1154294a24842241554a855488283250e498908452854a2a09114a2ad1454a884121042864a54120449004406a2108411542950a5429502864a1d10424a529252550c4444840440422a6420a622a51444a10415684244325443152a5192949896422292a5105194874a422941082ad15152632408841c230886a14c6854c9548a92a5242a544b55262a0c948a108390884426321494a8c94a4a52421291510929485451052552325422895488854852a945950842864a1288528544a44354c6554a648a2a28a292211085509440d1088455140a9422828296044a9422d6280d4529212528950a1435a94aa8420152a435088a1525212508821108210880951412558a128295282146a494aa14a428c2850c61082aa528ab494949494a2228822284a510a45108152a280d552152492c53282a845052a2124852912914a52c064410a1aa4a5a212594a504a48a4510814a5010a523d28424a8480a108414a548494a4a4a4a42ac925a89258a6515508a250898854929129494514c64a8d0a252a41a5252525252888a1ca4a515542954428eb4549294c5012944a82095a114a4ca22924a2124a49254a44a4544a44294b1249242068949689296892925294452944b1a10b18d0a24a5252d252129442868a90652911042c4a9528694908222622a108a4a4a4152842ca858a53592531912142954a5484a11142a4a42924842d209114455094a28929a4831a10a1526511090512945286822154a8245542095410884954294a24424851113112529292b290a49a4950a9454a10aa8c6222a5450c5504884428a4852932910852c465490a549082508aa0c2952c2852c21528d5421454214514ca2aa15429494a228a51252988548211084105294885294a4429434ca4521090116b2912b280a55240244a881111100d688228529092424032aca4a11142aca43ac925a2a508225019144206a4442a044088214744a4b4494b4484b294a0294a05a2910550a5110445094a20948940524944a51081aa9318c611554a40c60922524212528905288e52528aa2945154122114824a10442104256511c92a526522108588ca92903454a2aa9541428a3854a48461112924221282094a29434aaa484a62254123a210495652508aa1ca52224858952a50eb52a94894442410684524844242ad4a4029521552824a5288a5288d4a824355484a4208a210882108411542528a552a510c110906308954a52054a10b4210b11450a4aa498ca424a626a02124a8a94a8a54a8a1155442a235206aa94aaa54aaa149544c5544a48521401214e5ac241a562852885089521c44a229509291090e89549428a0942106804241ad131ad129ad111ad109ad1015048550484429524514a24ab090ab090c8a2144a44452a952195085950844a55220a28110852d1452a6aa2114548810912212154a94855ac24a52888214a252884509520c110906b48ca948ca918c94a5112429524214d292921950844a552425521a951906944a5412112a54875a288192a51446a41554421544208948c884294842146a4aa4894a42954a92aa32128849062421028a28820c642956a4954a41284a9068a511548c884214442a4954aa44a1082210920d14a92a894908420ea18c8545104a5108012a42a2a52a29525553055508080a52caa54a84a2955190d0a21055514458c8852124421243954a54a1521294a2a4842094a28d4a9114a81055aa60a014a24d4a90d6aa2d2aa2888424835a94a994a42529452d212210841a952906025154a8c8005146825241129300d144226aa289442483442a45a94a2a294521084110881c952806942103144248a1522524844268412851486a520940210355288aa4242528a40a950906552925521129444a28a4a28a0b5514a5515228c2458c205514b21c4842295290ab484ab08494a511052944a510b2a5092a1092850912a92a548aa544aa540a7228a41291114a854a42a2115090e5252435a9492145301450894a4884a45428a9428a5151441a94a4a94a414a5912122928a94a8a54a8a149544455442554405298a0842110a52885294a2aa8a52a8a52a8a41a94a2969190a31912318104a4aa41a05450d28528605292012945451084511020c6439494849292226a5224a5212b0486aa515548c90122045220848c881a2552254a5152844444a2a9319082a2842a29530a94855205552a4aaa50844121094a4a863215145129252a13528ab58254a2950a2900254894a46548464a528a82108509102528a6950884854514a952ca852ca152c4aa429522295021a94515218c84a510840a642ac924a892452529129252552922a894aa8928452912aa548842104a210884a4814a4a3215290aab248452490424905414a4414a4244a440d2a99294a90949494b494845ac921529320d2894d2892a852925292125291125248522108854a2854923aa524852521094a406b544901294454ca41a9152a8952a815255649228a5228a4354529292421452906a928289296525208821455a94a8422428888852525252521d4252d211444252a5528a5524a55208aa891e2a2914254940448b592495a2534a2534a24b4a242a14a484a086aa912554a51469292844408524104249450a1621528a5528a42011201152001520011235528255242552022a894aa892aa890805291c925202a5224a4224129483a5252510840a5251d6a8456a82568822852912aa5488429454a4a41420828a88550532252491a949904a528a8849555421554102294892948a44a522a513252952116b2912b290a95292152c055a492a510a50a64122a410a6452a90422252110529028820a4429032214a854a02a2643a11525524912908409482094a4c9494c9484c8a2924a28a4a282404210f0aca4a11122a50a58d0b1148a424884225528a5524a55208a89918424902aa49255108228a520d525110a5886b4212a4212428a5294c911944294c8c42a521294842908409484195284860a211414c8b492474aa4aa14a494a48394a4422529129481aa842285148a0222602221484954849108490b5948d4a26414d4894d488129251924a4054a210a14c8214c8754a48aa212014a43894b14a529429481c4454c445429292292821292916452110a52451514aa12a45ac903ac905521284d4a91292422948914524145040eb441142949084150821489510894508941083aa504a2505508a81892840695922958214a294a14482454820548d4a9534a95094ca42920a2120a5a54a5a10a590a081d5042aaa94045290cb25242954901a5252510854a505208a80a5240a504314a4211084094a48e8454a825488a294645248442502a291250a0815052929042905290288212525265252088a10882109452a45294a2108840d549206042494a4a4b2948842488aa9121911290d2a5252842265290e954a29549295481229482a224b08a5255124551083a5532094044894920a4a4a4a42485249481ad489905241052410504246a4906894c82214a41ad2520a95290640226002254a490b59488a212414a4a40a95292428208844a432a10894a64129483528922c529252922525221292294a84948848a012a54a410b59487182121ad532ad5124aa524a152252854c8282255291284408282164a424355109084a4aaa52214a44915090a1099210890a5594834aca4152a520c68442952924282202821129495452c8aa4244a5110a5108a5100584a444211212132109482054a2c8904245442a49aa50292a52550a912948494a59125290d292902814a41854a92a108142859069429532949294c875aa08051522a52520a9529044a410312964a525224a4a50a1084010820a894c93429445a4a458a524a524425244aa15245109148254a5482129290e4a4a42854a41950a54a532106a820544a488a2104854a4852a4842a43554a80d6b290655295294484a5150a514848ca4352929529092ca521d12a9510a9268892688408452954a414b494852020a954a42024a2020a4528b225652152a52a6529092890c2a2a02142521a51124aa524a9524a552488a52d5482ca92910a5200a5412352a14a94900495004148aa2121510b222929229091d292924a521004489482904a44835a9081920840d144205352102211081 (fun i => tight 12 0x8440000000084300010000843000000008422000000084200000000841000002008400080000083e0010001083e0000000083e0000000083d0000010083b00c0000083b0000000083900800020836080002108340004004083120100004830020000008300000000082a20301808826040200a08241008000081d300980c0818640002018120402814480d1008041880a04048000805100144107fd106130887f8411008047f10140024d7ed008040127e489048c067de0f2000087d9406010047d061108a607c7c02116c07bb683207437b101a2838c7a7836020b27a140120026797490a022d790a40a40207874601580c78004980043778c1442090771c200084376b80822880763922e020075a908b211074fca20c06c7452098412773c01a643047344020904d72b60973000720cd0f102071b40281008710031649a470801c780086ff1320910c6f702c844306e91a36344d6dd18192c3a6d5240740096c59ccb7c816b7c5a769046a8b006d56d699bb0086f968d75034903686c232100067a62c9c4826730f408200664436c58cb6565032597364c411e9202641942099316344258d649628404b9c9261d46404a366126b469001609322806905fce18c43895f63c8010005e748a7c25b5d7db0a5e8c5c819b2b9705bc42ea83225b21a5090615a82a01031e5998f8c186e58ed003934457eacabc4b257609309081569a584586555ab9a064dc54fb2051f005470445001b539e09928b652b512ca36951e6c4cb68050f4de70c45500904b379a4f0c935e9344df16d84df34cdd2711f6b4c0349092374ae5314b7ee4a08a1e274a4901b8e4be2484c347801a4747d7413194658855b29d45c8791240044c69127c9b43cc92437cd426b75f3db641771667a48406537156973f4cd38cf663e39a5f35923cdff9f696a3beb08a4db53ad20b6f66d3a082a26cb238f0d74cfc33785df4dfe7362bfc5e7b635398206a7f340f053addb328ff72757f30ffffd2e7e2f7edf7f7662dfdf37ff8b2c8bff979ae2b4135ff64f29fada1777f28c4e1def78274f4e7fb9f25dff3aeaee244bd9dff7b2302de7a7e621c2e578fb720867ee691f1f6d49971d71ddfa7fb7f61c66dfccdfd1afde6cdbdf19da2b7b24f181f7fa7fff1667ffbbf3f14ddf5ffdae1369eccff7e11ef67fb6db1056fdf7fae0ebe7f3dffb0cf9b7fffff0b8ffe6b2f90a2e9f77d3608c7f2d3fce0717f7bbeff056ddeff7f7039ffffdbef01ff5fe7feb008d7bf9fc9000a80041a4 ((z4 27) i)))
def g34 := (vault 28 8 8 4 0x4210a58765432109d876543210959765432108ccba98431080987543210778765432106f987653210669876543105d876543210558765432104d876543210458765432103d876543210359765432102c987654320239876432101a987643210119876543100887654321000 0x4e98f02489890002009a64c9000112013234e9858702004a5122091e4c78800122002600205203c9c68000245231018f9e1204a1e3c853004098a0840793803c9870800091263c98e844c7840612105260e2131e4c90f0910240260020f261000f2448985083c9c4000024fa40020f2702012a64c780884078208100131e3c8d300101939e0020b1f00089271000aa6080441e3c7ce063c80e004c90a0812013200004e9e4e98f08407930044793003c9cd800020f264c9c0803e980874898100040041e4c785084078e804c88f884079380040441f0c2119e3c9d3013e793013c80e803e79301000841e3c8530040782893e91300101802542793003c7d301122111f0c2121f10006a710180a6407808908200264c784843c985054c78a08000442440780083c98002407930110180240020b264898f884c786003c7c4093c7c0083c80e063c8000912200213c813004e9900102213243c7d3004c9cd014698f083e780093c813040400f2644793004e98d014c78c011018a20002089f0020a1e100132444793010c205204898f08101d31e3c813023c805084c7ca840600f2602013274279300002092242780880c2011f101c0a4042131e0020e263e789004c789803c8538140793011200f26082002608200261200d1e3e98006100531e100131e10180264c849001004a1e3c80c081000a263c7d30004007a610005273c800083e9cd001000ea20200f2600091a64898f083c8130008200a606004a43e7800912200270024a223c7c7093c80e091220e1f4c902004c942004c7800412200243e7890948984803c980084e98480 (fun i => tight 8 0x9b000000009b000000009b000000009b000000009b000000009b000000009b000000009b000000009b000000009b000000009b000000009b000000009b000000009b000000009b000000009b000000009a000000049a000000009a000000009a000000009a000000009a000000009a000000009a000000009a000000009a00000000990400000098000004009800000000980000000097000002009600400000950000000295000000009400000004940000000091000110408f200002008d008000048d000000008c400000008b400000008b000000008b000000008b000000008b000000008b000000008a008000008a00000000898000000089000000008800000001880000000088000000008800000000870008000086000000088500040000848000000084000000008400000000840000000083000000208204000000800040000880000000007f000001007f000000007f000000007f000000007f000000007f000000007e000000407d000200007d000000007d000000007c000002007800420012780000000077080000007700000000762000000075000010007400000002731000000071100001007100000000710000000070000002006f001000006f000000006e008000006e000000006e000000006e000000006d000100006c00000001681000088466440000006400008080640000000063000000026181000000610000000060000002005f080000005f000000005e000000405e000000005c410000005c000000005c000000005c0000000059200011005800200000560410000055000000405218000004510000004050000001004d000000834c0000010049600000204800000080470000800045000004024400400000440000000044000000004400000000412080080041000000003d000214803a800008103901000000390000000039000000003700080080350400004034040000003300002000320002000030040040002f000000042d020000022a4000802028010800002702000000260000100024004001002240008000210000000221000000001e410004001c00001800163402012016000000001308000024110000280011000000000f800000200c000021100900084080033200020500010000c0 ((z4 27) i)))
def r34_24 := bids 6 (vault 3 16 11 6 0x11bed30baa89c61030a18127f2c2caa68a075b6554ce3460808db5cd24703ad32aa671840e30604429e69227d95d54cf34c287182020dd33cb1c0fbceb6cb0aa2710200fcb5c6eb2a9a279d65240f2c91c077b4cf34303ce34b2481c4902840394c2eb299e486075961544d14201b25b5512c503ef34b2471a58a180cde89638995d54d13ce34920404061f8db5d33cb143036d2c91428802dee32c2b8e181e7164d140e2c501535f74f3491c0daeaa691c6903009df2b2a9e281c6d959448914404048b75754b0becaaa1e7185923840217a2692281c61649140e34918100f7d33cb1c503eeb8d2c91849020071ad9e48a16d9616550348183080333ce3753347038cb0b2460e2860160d33baba269226d955240d24400964b1bee34c2c99c61648e28610041eaa689a489d6da61440a1c40801bbb6175744b1c0f34aa268c28200a79e385d6d959549138b1c610200404b2450bedb4c2ca1e69648a18016e89a591d6d95523cd2861030800679df7551c2e30b2a99e7142840000 0xb2cb12168f34f76b1618b499e061e04a48b130aa4ea6b8160260f10c303c04a703862980d18a6714b241c3cb079902819482f0c08023852298fe710b6d098660e503eb21ca14848c32cd26478822018905b1c1e8218105a0b0c33246a063154c149910c1873fc7b021e00f3131e658615249c6194b0285601a3f67c8070230c104482448104b242df304a24e241c4e28b1c9c090a83b9c10a0cb2838a31a2c1d814569800e78895c0c5241d3042066082142c352815450a49450140901c6682acb24c0b9cb463cf146022950db3614a0a80ec5223294b354105d012d8e0578703803e1e5f2f06928704041180b7c1403140838623060370d5601226b0c160538c19310681c313301f87a3163018164530b2b1e19248930c61825c0c833850c8484441088074ba0a069a1904010e0a61c3803e14b07b416048b07f0323851e083f808d114f2583120c0f103d1cb164687383862e07335372480f0192a1ec1c110a290e60ed22899c4b1814389a1c6f0048e1a865819e38300a221c160e29ec1c720c058b3c758143746c653c6580604b81a61a0c86d0cdca30c7d44c1bd06186818e320f2c619a41592c04538286704838431e89ca136038f0e4011c631432cd32265864f470181058 (fun i => tight 9 0x6b4000000035a00000001ad00000000d6800000006b4000000035a00000001ad00000000d6002000006b0000000035600020001a900000084d480000000698001010434808000003a104003000cf01004100660810202272d000200018e9040a418c58030020061430060406f98c2140617610320012b8031840025a828402092b80e03a72f530d1200d1a4c3100583cf4e108c64e5fe304075d2720042c268cf9281b8a44010b0e112065c51261cf92008571c77a3048a8638c0932d0d9b40562880ccbd1d0f1515dc69cb49cac00d61c611428551b2e69928022886463d06022da0681b21428ed070081d666c66d68532e2088840f938819d1f8486454058c6376845510d138a7f3615070898019b4204510d54a00be83c661 ((z4 9) i))) d24
def r34_33 := bids 6 (vault 2 12 10 6 0xcf0aa67d651138a2050244e31ba875a59340d1c4020cae89627dd5113091c201e1ae996079754f24614301b6b2889c698511388101018acafa2681b65438c28601589a385e71848e30a18401328e079855344f3091c2010faa87da6575113cc1c300e59e17dd6d95d538918300be81d71a61755130a203009e92075651340e248183007a9217db65548e34920600569a385c65640b1c50810030c2b9227dd6143881020000 0x1e726e8792120d37556f8ee110e682451ba3892d850792b1c1d4c9718920c501230b256a4829d2d30e7851922fc197efc988a6a147684790f02689b9161c9f24f3ff164c19b5c79e71b47d088ab85698c687b1602c4774bce805ee448544e5ad454a80a04fc47b1191d20771e4c15a2a87341a0755838d099a3cb945f3fbb34b1923932858d03882c4f3409167148b2d3fca411208653b8668baa5a6a05a (fun i => tight 8 0xb400000000b400000000b310000000b200000001b180000000b000004000ad40100800ac20000000a700810098a5020000409d200c42519a201040009810000004952000201090c94000008a0014190485400401287f012071007a00810421754151000070406000906c00000832670004320261020481905f000100105704067802520d8004004b84010191402ed940023c080203003113310c942a6400489021183025441c0121002815a41080420d250209500550429204000020010e ((z3 27) i))) d33
def t34 := early 3 4 (test 3 4 (checkG 3 3 (pull 3 3 d33) (zipF 2 4 (pull 2 4 d24))) (probe 2 3 r34_24 r34_33 d34) g34)
def b44 : Rack := ⟨498,slot 0x47b430f048118415585d6195ecd080f1284cca38374dc06684025bc24bb209e38cc454ec1a1d18dae684076fe107418ec03e6425b19a10203208c607f20903e0cbb841e080de27201a8703e982400153f48a20e78854d81625153d87bbd22182a6a1757886453724233213330c71d6672161c13a60bd70332e2f6b0e52e6840417f9a100cab8462c1a5e0cbe0fc58c3f8394619760e59108a463a0330a0f320c41c4cf03e1448f5e68406a163b94cd080794034ee12fe5aea841c425db9a10107d04be8466a2b6a133e8eee9822e218b0cbc2e46434761ff9cd08099ec333810a8182b079a022e0c6db102666841a4782b62692724b819fc420d107d983f2c82c213110ccc856403152164518a8a64e05d701cf709e8a4b7027c010900ac88427c402c29d008b7a739d85b41788063d87cf4335c31f211a8052c4792a13f05ae904d2827b01e7446f803f1453ec157809e9077d0437c3e32692a86014700225d3176aa7c5c41d82d3a15c50944c7444250a13b9ae4884370ddb415d69093c193410a54f9335654230a388b4eb10e8cdc5f8b5ea183c04a942ca634890c040667428520c7c09fa8428446b0997a12f18f8c53d449e531c4b0c56c5a622ec64912073f43d1e29f01281842b91738251a1d1c2e5587954c4e80f458efec3d3432ef0bd2853686fe80cb3085506069894619a014fc850782b5e9d7d101589438610225170b342d4907ca0d5ca0e750dc6c194030830a0c87ab829c033cc0ef007e7c233e0bd715d00a82c83363e6b093106a206938956d08d2a55f0236810c90fb58ab283b943a4208d422ef429ce18266a1009c11a0300cbd0f5888de03f0a91720c0e0e97026ae14d415092d51c3baa1eb60f6c0c26c3efe20631294ab7e92b1e37f847158b1dc542615ca4988235f821943c07184be684083629b41471c3575823de11d25bd5a4c6c3d64204915d60f0306634d1d915e50305589822c8d086f0744c3a4033350fc6895106366b7b810aa84a3d58c820870c1c8612981c840190f633034861ba8fdf47a4a6a2828761ecc627107e6033b615e01c010af343bf420770c28b5dec64b0102708790f0881eb2959f11770dced1c8e2bd610a38749454880cd910a707bd819d423b757fe09f04805a2ca615f50678049ac3814499e8cc80223ad1d44f50668406e6226f6cd0866840594040360c448c9a117119a100a820ca9047822a570a8f27aec4c942be60afd30341a3c82ea9060b87858253c1a17061d0a91460d04040183b89f60806e2ce21fb3e68403de2326507bd0c9ac187cc0ff1a07841342236dd6510c1072082552902acd080751c237613c70682033f419f23dd3104889618209423d048078eefc3e0a9ead0bd20b9753dbc138b0688e6840828a34210b05831041f182e641ba88f828344e31ca11b0b141c2c18c0e559930d38882881607571f88f4442d09ec917a807c5447e81f0218896684025880f92 17,(hashN 660752767 1206674460 130 498 9 0x2403382172116e0ec44ad2d8245a595300120d919cc05c17790240015029f8020d328009a510c10c7ca2c98a03805060380400000bc0209001f034000283402000980c4c6e548fc0638308101003028789e06028256a00050546017008041c002390cba08029286a012001578000201c2e008d06cf41000000000a0d80004080280810180a8581600010803a00000380600)⟩
def d44 := fromU 25 b44 (vault 10 16 11 6 0x18303005b54f2430b6c2a92479848c18174ea9e792179b6185523cc2460c0b53b676d53c90bcdb0aa46123060573b6a9e485e6d855248f3cc24602a3616d53c91c0c2a91e61230c18145aaaa792179b6185523cc2460c09d954f242f3cdb0aa479848c30604c2c2daa792179b61548f30918302497bd6f7d94cd1c0c2a91e6121811573c2daa79216d85523cc2460c084585b54f242f36c2a91e61230603f2fbbe35b6a9216d848f30918301da616d53c90bcdb0aa479848c180e138d729e485e6d85523cc2460c06999e16d53c90b6c2a91e6123060319cf0aa792179b61548f3091830173616d53c90bcdb0aa479848c180adb0b6a9e485e6d85523cc2460c050dc6b95f653346daa91e612306024eb6a9e485e79b61548f3091830110ed9e16d94cd1c0d2ea2248c1807af5caa9e485e6d85523cc2460c036d85b54f242f36c2a91e6123060186c2daa792179b61548f30918300ab4f242f36c2a91e61848c30c1804bf5cafb2ca668e075a5d444e0c01f56d53c90bcdb0aa479848c30600cdc2daa792179b61548f30c246004eeb95f65334703ad2ea2270c1801a33c30b6785e6d85523cc2460c006bae57d94cd1c0eb4ba889c7060000 0x102040842211101ac45290689948a154a85484042108105284295518c54249104205494a4a18094808489515212084190654210a1096b4805294a6a111642a854aa5081948845054a210811200120694a14a1aa9509045294a21954925045294a01944529044514841a2945286b4210a1ad4a22852a950a1056954954a14a428295020529114a129554a064a5252152095a8529114a152a55a8454145415288a5040a2493551248a89328a8a1ad62850695ac501450820844a552811429420494a252190aaa88554004012c854486a94a6819248420552225418ca28a054452921420a5284aa51241056b54cab5aa242142522852294a211294808652510810068252941aa1495548a4aaa052543922944848455441aaaaa40482a0a215510940652ad5214a532904a525281242b5505294a9414a5252054529481556882053452881a4a5220614a10a1229300854a288a155509a06a9ad0a1208a440608808a152954a054a552815048228604452a1ad42108655aa44152025286529294124a49484b5a42418294a506b5ad0412d294a04a524941425212855252541a504210494a2941148a4205055108150aa85052994881a51291064a514a1425312044441501a8955806a9ad64114649484a88aa210a5349069228a814964a524b152925829432a948905144464192552484b4506a194a4a2054a548aa52a255295028d288d6a14a428484852890121292905414894102209ac910454425254a2054a0c021a2252286a9821014120a505448a52194a4a5040a8a6510aa8550a1290941ac081a852529081ad5294855552201114455052a552814a62850532949214c88990549951412a529285328aaa12114a485524c541a0842104aa2aaa19444a5065292921255249054a9292144a0a504a5552819448a506b41294150885286aa44101551299069522a54a8952a540a90d288a64102944528b5ad68228a8a20404ad488056a0408b4924a1052842954954942556b5506aaaaaa18a64a50514a2521948a52854aa25210408100545451215528428628a2121aa5242051111101492944054494921551552860951101146b520528956a1ad42a50689488a14ca5250509a54a1146529065249081048a9ad2254d6902a6b42ca425115292521404411054a514a1a2aa5104a5252814210a504a820a812108a2854a52a0108020a065229541924aa4850a50a21a2a900854a84201416492068a29641aa88420402400210493454552949222c929a05459252121444504300c1412a884504842294151080206529294194a54a06b5ac2010413590608a8822ad6529065222a815294108648a50812a952906b5954a12c924206a5114a1145514062452a414a52528684214a1914a59051451081828a22863292521528442852954a414514a206aa556a149494904828a08194a942068a510810a13420554a25214a534a054a528414a694a054424921528a59065155441294aa5050845541510845044a50a212a9484852954a414a425a8688a202108421a845094a41ad54a0852922081ad40880689414a15294a1048a5252194052284882108142532205108064152941a86452a685952892100420c042100411654a09242152152525204a2294a14510110615ad6a192524206100c94129294a048a282012294990652a252152ab55060152821114a520545ad1414a94aa0534528a122aa8406a5a55214a4849054842101911541065221121528a58865290a21006b5aa9414a652906b58a1414a52928415ac924ad44920aa590a812094a5053290a21aca91556544aab2a0543948a548542a56a14ca4a4854a112a18a94a2254a5102a5288352929484a4a512152ab5086a492a814a534a04a142841911322064a2100152a95285094d281ac889a8600828a11453190694a504152844a86524d281aa91510410041412114a90489a912152095a84b292521948aa504849492129448a0642a2641a10a94854421141a253290489548815114500649a514142082104a14294144115a8444294a19288228515aa241a2949a86522a9412a95290489528815520180534210a14a53288454a29415544210552ad521ad14a4868a0d5412924a50425a40415529190642529014253128524924815294450635a9101ac44a506a20882194a4280645ad1219252420492954a151084506b29494128a8a206494c4a14214a504aa22a8154a52906b24252104aa5aa2552d492a96a04a14aa92454a5214a552905145040191551906a210aa14d6b2906884a2814a5014850a51641286018054a446a1116b5886528d281529529063290941ad6529054a14a415252950534a4a4192534a0608ad5018aaa8405294aa414c88990441102a142955a869292921148a2a0511ad62152884904155463145284289544a641229529054a512415252948529948810c20820485aca415284908444212418a632886252aa814a0a55068410421ad2a45569512ab4a81432214a404b2948a12965290529210a104ab5aa455ad50202644529122294222a8848525a49219112a9051554621a4949285544a4418a0828854551421542108044494a415555550548096812294a4052994a4112ab05054882001ad60408652ad6a1ad6b050545451212094a4064a4ca81a294aa05294a94102a942150a4aa44525520292a91135a1081 (·+1))
def g44 := (vault 28 6 7 3 0x470d63446ad634464d63445ed634458f634451f63444ad634444d63443ed634438d634432fac682bd634425d63441fd634419d634413d63440dd634407f634400 0x60b9488122002e60b8a080014428101982850c0a0050a4e0160a040450c048050aca0856a188062a0005102572906004a860a0e8412011280c20a3060b9408020163150a430850a980160a080056a18000a20031100453150a538452a0e021200e2c58c148860a108154a180062c03000e2003050a988060a44060c2003050c4e0460a0e81002092852c098410240300220f311210f3050a82091025729041d82850a4a08100132c101982858a1801100d328040c428000932c020042c50c0c88080042854a020850ad8000e2002c10050b150a930650c0007002142c50a490260c42005ea180050c008450c408652a0508122132860a4e0602004a850a98841011828102562860a4b0850c4500000842960a940852a05890201630101803160a8a090220a3060c42805cc050460a4f06101d8a80200eb0020143154a180160c448050a490110180b0100073050a8f0954a0c891000e2c52b18000e2053058c530060c40800e215285aa180060a000654a130950ad8005ca180050c0f015ca180162b840054a18000200429 (fun i => tight 7 0x36800000006d00000000da00000001b4000000036800000006d00000000da00000001b4000000036800000006d00000000da00000001b4000000036800000006d00000000da00000001b4000000036800000006d00000000da00000001b4000000036800000006d00000000da00000001b4000000036800000006d00000000da00000001b4000000036800000006d00000000da00000001b4000000036800000006d00000000da00000001b4000000036800000006d00000000da00000001b4000000036800000006d00000000d800100001b0000000036000000006c00000000d800000001b0000000036000000006c00000000d800000001b0000000036000000006c00000000d800000001b0000000036000000006c00000000d800000001b0000000036000000006c00000000d800000001b0000000036000000006c00000000d800000001b0000000036000000006c00000000d800000001b0000000036000000006b00000080d600000001a8000080035000000006a00000000d400000001a4010000034800000006900000000d200000001a4000000034800000006900000000d200000001a4000000034800000006900000000d200000001a4000000034800000006900000000d200000001a4000000034800000006900000000d200000001a4000000034800000006800020000d000000001a0000000033804000006700000000ce000000019c000000033800000006600000100cc0000000198000000033000000006600000000cc0000000198000000033000000006600000000cc0000000198000000033000000006600000000cc0000000198000000033000000006600000000cc0000000198000000033000000006600000000cc0000000198000000033000000006600000000cc0000000198000000033000000006600000000cc0000000198000000033000000006600000000cc0000000198000000033000000006408200000c80000000190000000032000000006400000000c80000000190000000032000000006400000000c80000000190000000032000000006400000000c80000000190000000032000000006400000000c6000100018c000000031800000006300000000c6000000018c000000031800000006300000000c6000000018c000000031800000006300000000c6000000018c000000031800000006300000000c60000000188000800031000000006200000000c40000000188000000031000000006200000000c40000000188000000031000000006200000000c40000000184200000030000040006000000000c00000000180000000030000000006000000000c0000000017c00800002f800000005f00000000be000000017c00000002f800000005f00000000bc000080017800000002f000000005e00000000bc000000017800000002f000000005e00000000bc000000017800000002f000000005e00000000bc000000017800000002f000000005e00000000bc000000017800000002f000000005e00000000bc000000017400800002e800000005d00000000ba000000017400000002e000000025b00000100b6000000016c00000002d400000005801800000b0000000016000000002b800800005700000000ae000000015c00000002b800000005700000000ae000000015800000202a808000005500000000aa000000015200000002a000000005300000002a60000000148000008029000000005200000000a40000000144001000028800000005100000000a20000000144000000028800000005100000000a20000000144000000028800000005100000000a20000000140000000128000000005000000000a00000000140000000028000000005000000000a00000000140000000028000000005000000000a0000000013e000000026840040004d000000009a0000000134000000026800000004d000000009a0000000134000000026800000004b040000089600000001250020000248000000048080000009000000001200000000240000000048000000009000000001200000000238400000047000000008e000000011c0000000238000000046040000008c00000001180000000230000000046000000008c000000011800000002280000080450000000088800000011000000002200000000440000000088000000011000000002180000020430000000086000000010c0000000210000800041400000008000000008f800000601f000000003d000000047a00000000f400000001e800000003d000000007a00000000f400000001e800000003d000000007800000200f000000001e000000003c000000007800000000f000000001d900000003b000000007600000000e800400001d0000000038008000047000000000e000000001c0000000037000008006c08000000d800000001b0000000036000000006c00000000d800000001b0000000036000000006c00000000d800000001b0000000036000000006c00000000d800000001b0000000036000000006c00000000d800000001b0000000036000000006c00000000d800000001b0000000036000000006c00000000d800000001b0000000036000000006c00000000d800000001a8000000435000000006820000000cc00000011880000020b1000000006200000000c40000000188000000030000000016000000000c0000000018000000002f100000005e00000000b8000000097000000002e000000005a00000008b40000000158000082029100400005200000000a02000000140000000028000000004c004000409000200101200000000240000000048000000009000000001180000000a102040000420000000084000000010000000401f400000003e000000007c00000000f800000001f000000003e000000007c00000000f800000001f000000003e000000007420000004e800000001c0200000038000000006c00000100d80000000194000008030002000005800004040b0000000016000000002b0000000050002000009800000801300000000220000040840000000207800400000d000800041a0000000034000000006800000000d00000000181000000030000000006000000000c00000000180000000030000000005100000020a000000001220000000240000000048000000009000000001000400000200000000040000000008000000001000000000200000000038000002006040000000a000040000c40001000180000000030000000006000000000c000000001800000000200020000040000000004008000000800000000000000004000000000000000000000000000000000000000 ((z4 81) i)))
def r44_34 := bids 9 (vault 3 32 14 8 0xb3aba6a09b9691877e7573706d645551463d312c26241d1b1206030100b17e2a221209f5ede5d9cdad99918d69655149352914f8d8c0907c6860504420180c02bd5b7aeaba49593908a827a7168665d544f4d4845423a383735321d1512100f090600ac7b22faeedac2966a463a220df5f1c5ad9579756945351100d8d0ac94786c50281002a5694908481766a6862605d5852504b48474239312c2927261d19171514120f0c0600a709f1ddd9d1bda9a181514931292118f8ecd0bcb8b0a49c9890848068403428200802946cbc5c1baafada39b9289807d7776736d6b675855524c4a383226231e1b19100b00a1ef6f63331f12faeeded6b6aa867e5a11d1959189655d452108fcdcd0a080744834027a0a7a5a39b8d8782807776726967625d54524c43423d3b382d2c2b251715100e02009be6f2e2dad6beaa96665a36321a05f9edc5b18d4d412d0d04e4bc988c8464403c240263d9c9a9998928678736e685957544e4d48433a393732312e2b231d1b180f0d0b060096869a92564e46221a0de9d1c1b9ad89613d252108e4d8d4b09078645c302014100c024fb8e8b8a84817b79717064584946403e3c39372e2d2c272523221a150f0d0b0a020091b6c6c29a8e867e765e46321e05edd9b57d715d493d2500f4d0aca49888705c5018023bcbfb6b3b0ada89f938581727065635f5a4b3f39302422201a1917120b09060403008bf6d2cab6b28a82765e52362a21cd9d91898169392d14fce8d0c8b0a89c84783c3002249958f82797671695d5a5553514f4d44423f38302a28262321201a16140e0c04030086d2dac6aa9e92867662422a1611e1bdb5ada1855504ecd4ccc4bc9c9078705c3814020fec8c3c0baada5a29d948c8681756f63605b55504e49463e35322b29211a1411020080dad2cac2a27e665e5a4e3a321201e5d9b5a15d5549290900f4b87c5844301c180c01f82a9a4a09d96948e868478726c6a6462605b54504b49403f34302b25201c160c06007b66967e76522a11f9f1c9bda581794941290900ecccc4b4ac9c84645048342c200801e34e0ded0ceccc6baaba2a192908c8883807e6c6a66625b554c48462e1a0f0b050200755306f6e2beb29e866e3629f5ede5d1cda5652d29150cf4d4a4989084644830280c01c93d5d2cbc1c0b5b1aba9a397928f8c89848179766d6155534439302c221f191607006efb1efef2ded29a826a360601f9f5b99589655d4d41211d18f4ccb8a094906c300c01af7afada59e9b9694908b8280797067625d5b52504e4b423627221f1a18100702010069236743230af6e2deca9a8272665e3a160df5a9897169413120f8e0d0b8805c34280196fafaaa4a29d9791908a87857f7a76706158575549444239332d2724201a160e060063030eead2beb29a826e623a221601e9c5b5a58179591d1500c0b8b0988c88842c14017fdc1bfb9b1aba6a0949286817e6f66645e58554c46413b382d27221c1913110b08005cf2aea6867a6642361e11fde5ddd1c9bdada5856555352d08fcf4dcc8ac886c3c1801691b7b4a59f9d9a92918e8d847f7d7b7772706965605452504e4a453c342924150900576b7767371f16fee2cebaa69a764a422e29e9d159514514d8d4c0b4988c685c2c08014fda7a19e9b9995918c7f797774726f615c5b554f4c40372e2826221b15130d080300515acec2a27e66524a46321e05f5e1d5b19d9179614d291900ecc8bc98906c58402c013a3a2a19c978e8a8882807d7b6f69676158524d4438373532312f2a291d140f0d0b004c070ae2c2b2aa928672665a4e1e01e9b98965392d2500f4c4a0947c644c48281c180123fc3bdb4afaca9a89c99918f87857c787263605b56534d47423632291d0e0b06050045f3935702feb6926e3e3a2209f1e9d1b59d794d492d20fce8e0a48c7470645c300c01098c3bab49d9c9a95948b888684807b706e605f5d513f39302f2c292621140e0b06003f5666523e3a3201f1d9cda9a59d89795939250d04f0e4d8c0b8ac9c88644c28200800f3ce3e1d5d3cdc1bfb6b0a99a92908e827a756b5c53513d3733271e1b180f0d0b08003966d6c29e6642362e260df9e1d5b5917d31291508f4ecccb8a0948c7c646040380c00da4d6cbc8bfb6b1afa59996938e85837367645f56524f473c3735322f261b10080600333ac6ba9a8e827a5a52462a2211ddc1a99d8d6d51352d0cf8d4ccb08c785048301000c1d827f7a79766b69625f595854514b4543403e3c392c2a2523201a14110c090704002e6f8b6b5f1706fad6ca8e8a82765a3605fdddd9d5b1816d2d18e8c4c08c5c4c402000ab9b7b1a8a7a19b9589867d7c716f68666462605f5c5a4846403a312a1f1c140b0600280aeadec2ae968e7a624a321e09fdc1a1916d652908f0d8cca49c9084484030240c00948d5d0cfc9c5bbb6b1afa99a989286807e6f69645e524f49484741382d221a0b050021ce6a6256322619f5ddc5b5a9998d7949351d0904e0d0c4aca08c846c48301c140c007d9cdc5bcb9b4a5a19b95948983807b726b685f5954514b443b322c271e180a0705001c333f0ef6eaaaa27e6a4e45e5d1bdb17d4d3d0d04fcc8a49c847c68504c382c20140063d9b97958c87847d7872655f5a514b43403a3733312b2220191715100f0907050100168b270f06eee2d6aa927a6a4a220df9f1b59d81351d00e8d4c8c0b4a080504c1c10004d9decfc9bfbab5a99b9584807a746c665e5d5752504b454239352c2826231a0c06000fefb39b6b3efee6d2bab2763a3219fdd5bdb9957d594129250cd4c0b8a088701c080030ff6e9e7e4dedbcdcbc6c5c0bdb5af9f9c9390877e756661584c433b342b281609000866e2beb2aa7656322a21f5c5b1a9a17d79551cf8ecd4bcb08078706458281c140c00161aba69a948c8a8478766d6a6463615e53504541403b35302724211c1a110b08060002dadaceb6aa7a76625a4e362e1e01fdedc9a5716541290d04c89c74502c2418140c00000 0x130881c905e0d8e78ed105a2392b5ea132bead769040e1d94d64f5094462bf238cc0e05207f934c28b62c17616fb76331bb4169d15a342b65ed04430d9ac6a071b9dd3efd0b9568849fe169d9d2621e40269f90f5de595eaacb8dbce80fafef7f80d3e4bc5b0d3f075c9a07556a9d339ac8d0a08a34b6a514de099f64f04cfc5701a040e55eec23b3daadf660b813db7c8551038de342bad977d128def4daaa814e6f15c2a0557aa457546a1cea329fc73b9b46e8bed264cf6faaa6490a060d20d60d79834f5483413099da211438dc067bb6806701c2413cf2b94c1a6e3912c024075737f2581c024bd730101da64e3430d73eaa4fbfa4c6345e1f5cb1985585d8e0963616d2680e4ab37b89e9708842af93a83416bb5952e36c8e487f0eee473bbabac3416faa557a8edb2a855325d2383543436ff69d249988e4d3290cd15d567729e0f4760f05ada070f804939865dbcbb4da21a895e2af106b3db35f64e7d423db01bba7676b3ae023f8cc6d5af927d199e2900ea4d2a627258e1592cc6215adf57a6733ab5d6b97f87ed9562437ca87162b388445253c9fd844998c2b63aec3e1ea507ce446b94790751499eb970f416708e31cb64b303bfde6f235c40b072c8acd6c428ea070fddd2c4e79368d1fdc5660b3f90d364f295da98a625764ccc2acfbdd3cdd3a03725101c18462bafd55bccafc6e634bc3c22292a243571ee8d75a057149451091d026ff84425de40e0761b3794065c42bddf1e1ffc82fea305d26d3e5804822b40fa9f11a16f74fe90589b39e2f118ff14b80db1282c062f2ef5e9cc76285c2eeb66c75badf5446f87e6221498acda421b1489d9e4bd2ede9d5ec0e09b72ed4c0e2335110985275750be41dc1e0d77f3cd46846d33556d948eb2455bfa16ea930bd2391f0e17bea2be0cbc9d0984c1271381e0192921db91d6102cf6a29b2c86df91a180e7f25d20f24a6d437e2c1bca77b74132131835362b682c12e4b4cea5f0ba2c11eb1e76d794d798fc230af6176d60de7164cde929260125bd6e62d0a504864bea62432f96f3ebde578d86c0fe81c2b4701a61926b4fdfc2e407497f0fb327fca9ba26658673881cde8440502c048e5f0da551777a9a161b070a96592cb517d8736c75775f6a8cdd7283cca278dd2e94dcf1b45dc60fb1afc71b249e5742922f343ea30bd562ea856def902d27305abd5e6e8be496ca186102dcece0537e1c0e077edc486cafd8fcc661a42efb268e0b0b814baf7288de565251df7728acc32094393d923bbc1e5308a7481e3ed5b8c0efe9ed732c9bd72485496631483f0a89409cc16373385ea6070593a865a02adfd8ccee96d5bc0ed778be7b3d967a4f17f85823118af78984b0488e8aea6cb6932ca0506992c93d2a1bacb6ffd866951680c3e8f3188e5e5924df5f5efcd99abf094f92486eb05866de1d48af60a4304c7012a59642a07ccac309be75049b0d5cd74b60d06da531dbc542fb46feb19ef64f4d1dc267965c1fd2df6cd37dcd88593098c954361fa8a3c0e65987999f947c63782df0789ca47e240b49a0b03835025b889f9d5ca7856ed1081c0fdcb54e9f03adcab2b7d274729ea8ba6758deeba132d703d6e0d454105c87dda4d82bbcf22160f15e5c1b701d3db7c40eb7489053108f52eb7ec1281d1aec12c1a0a2556e925985319a5482f5a54657f126502a55189c8b562fb0de6783edaeba0d5e83de6a9b880c0205d4d6f5b7a05460d2797eff9b4ccb218dd3d81481c8681fee2aa4427aa8d725867029b0bce7b6d4f0364c783f72a828d449c2416098d1e5716906c60b24724836712f359bcd04d069b48c6064b3c0e51581d3978370609e8f0e5b3bcf3da792cbc922950397b1407e88ea31cb6426310bf51960b49b0ca0ff03a760260f027b9240f375f9dc02de484c952e202bdef6c559814f21e0283fa587bea0d4e139ca20503e253298567af81dd4d1e582ee25350f7dae76172b8341a6035ef0bd2cb2e97575fb63a24a2377eba32390e170895c967b358247f1d7084eaa952f11c94ff611203340e5be54e35a48341299d7d74ac983456a195ca60a4fa23b6de0a4f3ca0c2e258166b2bbc4efb26b6de0180c865ad1707d2dfe6b3c1a730283e2d901d3e01b788c91dd24db5da8921589f4026cbb41b65c310db4edda0d4d95c344fa71684496a74de2237c2a27c2c248a51225e59e4021124b075842a496d0f5354c2130aa0d498027704845bfae34576ae774e910481613160fcf906dfb814ae7004034db183c17517ea5407426fd8616f9b48e9b0c80579187dce77af80686cacb0b2dc09940e455f83c1f950c90c8a6705d3d75b8c562ecd0da6c6a5e42e4f029a1c086c0fb7a3cae173393b03a645903a157639799a4b65b26896ee493c076ac4d21d31502d86b5eb14a663a932d8c66f631fd745a62193adae89ea51de3723c83fa45378d8c0693bcd54d5dc26196c271478640bb06d70b930b41a36d2ecb6eff098de113784ccb556381c9338468318c759a44076f865267129b518d54b882d6a610cfeb9bc27a90ead4226718d9cd241b6374eb6503d9e27596c861fd563f41dac4107c2bb10dfd2f1b7b8658bd3bc5643c8eb8df70ed87327d763b8383e165b07c1562f912b219548741f691c8613d9e4d43c167f01f3b804c29d8c07086d8deae094d2592c9acb3dd9613a4ac5060767af696e549b0ba6402971595c0a43625b2a65817700905906d3dca09950fa6cda51e40e5d94412bb09ee01219354d5eefd2fdadb0ca7ca6fd0c82542a8eed20337cfe8c43a760bb1803972e704b0a69cde1ebfff35d8076374af814220b038cc66978a6249b2430eba0508adc0e886d2a31b9afc126b864e0904bec957e26d297098ac26dda7816331ad6b20921d0f03718182c923ad6f6a7ac8f3d18924aba89d6a356e9482ea99cce6b6c021527d6ea7cb2a8a702f71896a6b69a122d153824f3bce6e4c930a2702cd9480c807f01a5ce278554291d6736d6506553414dd945661431aa974260557bac1abfb5d24e25516aad57a773a3868c2613eeba6d1b82cbbbfab96566092883487493306c94060483f7ccb38f5c0f5b4c84f37286e300e05731d4efe053ed540f8f4784edee14a97d826638b0f92f03834e7b3d7650396fbfc1a5e6716f90ba64963dc64f5ae3d6af86c5540e0d1109c76ae9b9182eaadf3b97c665c6e0763129ce8a69af8047f5b1d904a98fe4795bfc3f122a80c02054ad34165decccdba9df40fc13e91e80e1e1506a2ef351ae53f761f078a40eb81593d4ad92d93de387198cebe892aa8426078321a12fa207274265b992825385d1bfb757668253ec3bd986776f480d397c2abbbdfb012666c9aff9cce42299c5b9930390c4f70b9ea510291d2dc07fa7c9e050196d037f069ed95387fb049b4d71b1ffca814366b4bf6514a97412d368a78373a3ddb99340e07208b57468e6b60b05b74cf08158c0926dd433750cf49474b255fdda5d0383cb70b04920f6d5240b930793531ef6d81c1662591386e6bec2ab1222ddfe059281792c168774bdc0a0f0794cde11cfd064b4d3556110591da7194cdbda52a76fe0f569ac4e6547c6765fe5086eda03079a4a6e156782aee6603843e8fa5379becda154bef4d3ba3989c425afc0a2be1b5ddec8426115ecb2c32407102c865502d64029c04e2352988c839fa391bdb4d61f04b8d6ce2712f8ee7adcfa3dbd8ac367309996e61503c14ca254df73518cd6f309ac46274f424275b4acded6f5a119d32da4d6acbe036c30ae2e0f379b8651bbd0e4acb39d37badde69b901c97e8144e174dcacbf7b03d5da2fbad3eeb518447342359ac4a9f21fe895181e872301924cfc897d66b71342c2eb2c9a2b2e120d02a65ad40a077ebc53a3fac95e6b5fb08c57eff31ac706530298292d825814bc81b0506e0432fbb41e9f1afa23e991db39b262a4d4b93fce6d29d1da7eb7f94f80e167b04e0582d5249c552da6216a9adca697cd7cd258bf26af00a04df610f9ad99dcee738ee5f688675995dc97a524e159b981702494498985ef6174ca46ebe06b1efce75278658b39c41e5ad4c1e1e0f7dbdc636b4fa64cb736cc8c8b7691da8816d5a2e07a4895720b33565fe434f52652af38db6f75f039ea15aa142ad0541a0f079e4239b6536bbc4c6507886992b920921a1552152e8ad76fd6d94ecb512d7c290490fcc4c841a72c9f58a53bf4227a597444e377497a8341a958c7b31b2926da491090c7603ec04c91bbcb5c4d7091c026f39ba992090c17090884c0791c9ddf169d0693afb7e18fdeaa315b920b8397077c9afd0ab25629b46faafb40e110ce69970b6de3d1f8d7087c8c5b28649b35b288144ed57483c965b18d1612830fe2563d2757327c7a452f5da390295d008b7c8a4755ef252a87f923a049040a4f940e49c0725526771cc0b47b6343d705fb0922514c75539d261951b1fa59c5d67a6d5265b8bbdfa8996e1c510045e2712ea655019594f1e28877b89464225a74ba467a94daa15b5bbcbea7b797e804cecd4d9ec6205abacc87cda694eb0eda3f42acdddce605b6ab5345b88d22b00f60127e039494e012d66a15081612b273b94b0f9aeee5548974e63960136af0284923b2196c1b0783814a24db03abd3816e9078044e6d7481f46791db74365f7c84f397b89a3df2580c06035f8e4b7682eca055480dcbcf69f26422b12b7e5088d5144a5bca6181ca4c442d21ec5b4902af28b4a2b39301e148354c27bf50c77b8e041e1d4c1a39e0394dbdf31dd5bb2383ded1c58a58ef17f30d4c6083ee61eddba92c0f2fc4934f31ab9bac427d6557ecc45e0727f6dbe9661f763b59a7b49ad42ee1209e95aea96e6533dc68171cba6d3cf2099821dac8a770fb851b9301956de43fea4124684c5e68ec12175f425d5bccbb76e3c1b0b6392dae652503291d4e4745b757e651389d32454d82cbc4dbc2aa17d7abb0080c2728153205bccacf76ba4b06e0f0e557b56477f1e0b288741f6319960b2497d362300a14b25323a43da6b8d020100f15914d3152ef2f0e75bb939eedd2c5a510091cbe98303b5a7c124315af7554cfc12c06f7a8df4fb734abf4bb01ac4277b492f0e154c0b93cb905778a747250189e513c171427ad0cf24e8b7edacee1f5a27ed6278e3603abd841e0b2083d70ac221aa93d11cec2995c9c1e53353728863203275302074edae9f3f926b6ec67346c36b1ef4c4b4e2f90e72b9049673bfb0ef11af497c2c78bd821d312850288b26ba9f076d82c1f6f30a339a9c79de3556917a66f4292d3e132cdd48bcc308074eedf3d260e9260dd5e68123aae917a3c0e7102b383d41714f80a991fb147aa1944e5cd48a9530d648c2ec065d916533d86406019761363d02dac27d84dfeebfd388da0b21b14628b29dc2dc4262331f0baed375516a3702996054588cfcda607acbcc0e0175ee094c806a62d75c77b8eb66ea4c2c1bab3707311812491fe24b0592d82cf5a936865769dadcc6eedde03ac81e76c4ffa49fe05929f5ba68350b6b10984133b9eae5440376ae150da4cae82cc6a6a5eba616e9e6f0db35f37aec2ed72f435fd0a2cfe6f00933444b2cc457548c7956ea1b29804ec3326bf40b7d1d94c8b53b9dd4a65f2c4af96bdc7d52bfdf657479fc0e15018c675db6c1e0f01d85b27174266b94665d4bd6e5c486ceaf1f570a83c969d617339343b6fafa64623946bdeea0d9588cb6470d83ed6212093d665a56f21550c7dc71b6c90d2e635b0f6de090cdac0f2534aec17990598c1a51cba6d86dfa0505e26ba29b0a6a58060b095d019961241c7a75b6ed5e86d76590884670ab25ecccc472930d85d71481c06012d8cc5767bc8cd066db1dccca5f2fb35aad3b712f995676ffd95ce4e2becd58f8331ae67b7bbcd68dfe86da0798dd3d13825672b81c9ecfb8020b04dd610982c1249e7706bc42a680efabd7096c8f79dd9c1b0d82e50fb85134a956ad772de71ec905dc52416753a8715b65ac62c013456e10792d7e43649670dc0a3f49ac8be59c4c3ca09aafe0dab3b6be04b04b6dc2c4f7d5ac0cf69b3da8402ecbd965f (fun i => tight 11 0x7bc00000000f7600020001eec00000003dd100000007ba00000000f7200000401ee002000003db000800087b600000000f6c00000001ed400000403da002000007b400000000f6601000001ec420000803d7800200207ac20100004f5800000001eb000000003d310180c047a2040200a0f4020100001e64c0260303ca92000100f8f04028144f1420100831e2010100003c18800a20877b10613088eec82201009dc405000907b70000200976689048c02ec216400011d7101804013aa2088453074bc02116c0e84c0640887ce0068a0e3397c0b0105972940120026e3e9214045bc62902900838823002c0670904980043e0382884121beb0800210f7b000114406ef920e0200dcd21164221b73288300b369104c2093ecb00a64204d868041209bae9825cc00358668388106ad00201008d44062c9349a68071e0023488990488668902c84430cfa3468289b9c86064b0e3360201a004e5c9ccb7c81ca38a0e5209912c01b15371add80437ce2c71024803c4b846420018658b27120b0907a04100603436c58cbbeaa064b2e77ad047a480af0c8104c98dd64250d609b9680963925709110128cadc25a34800daf32280690b47c2188713674f2004002c7a453e129d80db0a5c8cae2336572e159d0ba2048aae8d284830d542a010316a8d1f1830d54ef400e4d1295d655e25952309309081a2d4b08b0cb42ae081837280590287804f80445001b9d5c132516d37944a28d8668b6265b404c445c70c4596d20966d3529b24d7a4d24a8b6c26f9c83d2711f6b8ec6921246f1914c52dfba2bc40f13a54481b8e4bc287b868f00310b5f5d04c660fc42ac94ec1687912400816c2240936ff724909d35f3dbaf9edb3dc41263a48796a6e2ad2eee734e33d99d54d2f9249395ef9f696a70f61148b6addc82dbd9b1b60051365935c0d74cfc268abbe9bfcecbeff179ed9904c10353fb0fa053addb5f1fee46afeb7ffff4b9f964d6fbfba32b29f37ff8b5397ff2f34ca2c456fd9353c54c0bbbfa674e1dad784a4c9cff33e8effcebabb911deceffbd21125e7a3e63fe5ca71d6e7b19fb9a43ceeaa44b8cb9c5fa7fa7f63605af99bfa66b79b36f5cc4515bd92796cf7fa7fff2a8ffb77e66503717df63094cf667fbf111f67fb6db1f2ddbeff5c3839fcf7dec624dbfffff8aeffe6b2d9135d1ecfa6c215fcb4fe38353fbddf7f850ddeff7f5069feffb7de06fd7f9f7ac03ebd7cf64000a8004124 ((z4 27) i))) d34
def r44_43 := bids 9 (vault 3 32 13 8 0xc6c0bab5b3ada7a296948b87857f7d6e6c6a65625947442d271c0c06030100f3c5fdedc59d956534f4c47c4c33eb9b8b12e2d2c2623219e9c1a9614930e8884828076e69e7a56460df9e5d9d1bda5a189715d450cf8ecd8d4ccc8b4aca098745844301403a25514b45393523191300f4e4d8ccbab6b4a8a290847266605a504c3428221c100a01c6abcb9b7b1aba5a1a09e9b93918478766d67655c5b56534d413a3331281c16130200dd76f6d6763e25bda56534ecd4643c340bf3c37aeabaa25a4a3219d1b168f0b0703006b42fee6baa29e726a623e362e1e1a11f9ad957d7569553528ecdcc0a88c68442c140342387756d5b59534f432514fcf8e8e0ccc0bcb0a09c908a786a64403c382c260e020194ecbbfbcb4a89c9a979493908a888377746e695e554c453a372f22201b150f070300c41f8f3706be8e5e4e25f5ad6544cc8413bbab6322caba9a5211e1d1a9911878604805e4b02e2c69a5e4a2601fdddbda5816155311d1904f8f0e4d0c8bc8c7c746c58100802da5817d776d5b574b311908fcf0eee2ded2c8c4b29a8886806a665a3c363022180c01612bbb2a49e968684797674716e6a686657514d4b4a47413b2f2622211a110b050300aabd44fcdcc494846c5c4c3c2bfbb3332b2302eae2b23a2a19d199491108f8d0a090052bf6b63371eeadab6b29a92865625fdd1c9b5916d694528f8e0d4cc9c846c5c2c18027abb1ada39f958f89735d534f3d373124faf8daa892746a645044403e3a3624160a012fddaceccc9bdac94918c897c767366574e4b4a48464442312b281f1c1815120a0900911d7d652d149c8c8453f3b39b8b837b53432b12d2ba8a59c199694128f8d0705810045d2ceb66e52463a1a0e01e9e1c9a9856d491d1104f0e4d8c0b4ac9c8460584c1008021835755534b49453927211500fcf6eadedad6cac4c0b4b0aa928c8a6c604e3c1e1201016cac4c1bcbab4a79f9b958f8984786f68625c58564d44433d2c2a23201d1a0c06007a66deae864e1dbd8d5d24ac845c2c13d342fada6251f9d1a1694110f8e8d0a05810039c712eecac2ba927e5a563a1a05e5c1a995755d312918d0b08c8068544c403c341c01b5b9f756f5f594d413b2b2521110cfef4decec4b2a0948a7a66625c443a302e100a00cdebfbdbaaba8a299928d87827c75736c6662605448434136302a241e18120f06030060feb686463e25f5eda57514e4ccbcac7c4c037362d25a5219d1a9817138f0d8c09002d270eead2baa27e666252462e1a11edd1c5a59d81755d38f4e4d8b4b094745c48400150d938d87816f635d592f0afcf8f4eee2d4cac6beb88e7c746e60543c2a2416100a009bdcdc8bdb7b4afa9a79f9c908d7e7c766a655c5752504a4135332a2721190e0b02004786b6a64dfdddbd34e4b47433f39b6b5b432b12eaba7229e9d9b98910f0c0a878400206b7b6f573f270b06bea28e826a52421e05f9e1d5a1997d6d5114f0dcd0b8a86c3000e79635f55514b3f35251d0b04faeee0d6ccc6c0b8b4a8968a766c5c5032281812060068bd6cbc8c5bfb0aaa69f908786838077716a63615b534e42413e322d271d170e08002dad7d5514b49c5c4413e3cbbb8b5b330aca9a7229e1b19989594120f0d8a08858300141b9f7b634b3f2aead2cac2ae967256523e2611f1e9d5c1a95528ecd0c4c088602c0083faf957f6f6d5d53433b3725211f1b04f8f4dad6caaca89c9280685652481e100400348d3cdcac4c1bab2adaaa8a5a1969289877e7d77655b554a493e3229251c19130c0013aefecec69e66463625f5bd9534d48c3bdba36b3b02cab26a29d9c1694900c098380065b1f1adad2c2aa9e6a42361e1201f5e9c5ad9981795d492510e0c0a8786c442c140019f9f977b796f5d4b37312d250b04feeceae4d2c0aa9e8c706c5c504434281e120c00000 0x293456eb7e40952aba59bcdb354ac22fbdd7d13689e8246d9c79454c1c82050fda49f6cc1b54d4022762ef2550081d865184460f17884460f1794a4ba8bdba03e6f4b98c62314fad6f36e45315ab5b2ef05cfcb48d3caa490bb7d4ee37ac84d68e23cd8bf84a23253a9b508e406ee032e5dbc0a050cd6d3e454c80cec0d352e9715ac53cd16e86fd49eef0bbd088653b1f0ea4cb60767dec02c0375c41e0905a21dcc66f365b05becede1e13238c4a4112c17ea649a0308e2ef4b3a4f775bc6c5da5164805ebc0e01dd338a749f28c8a951d6257805b67aa5b3b826d2d51a8d59c03b4160b7aa664b6fb982412ddab29ce69b0f9cd2e1f29d5c3701c1a5d2b99b5bae80c3a27209148d1323814c3294c825a0c1e49249bc46856d22cce431abe739344b009d201b9866550ae4aa9d519e737300cb5f651b850b7d07e1c06c1afb69f35a2611a88e255621b76381b3538141a0c81f87858a5869d01b0ec1c224c2e67a8dc76492db2e3408f54cb514a15144946e36fec3f5e41196e3414e03c5a970addc161b4cd5c0f125086412b53d4b0f87a0cd4d12b9cbcc84c361103cb058fed12984bcb80c9685af2bb60985ece9f04d940e2309c291152b7b54be033dd9d2e6970a371b824013f7b9227f38fbb81751e8a4c3476f19c5b2382624314985c65d577a2cbc3b571da56060d2b61b1bda64f637e1f5fad482d9e99d40e5d3ee1f028555ba674d0c9542ee7f01a8cc18b1bc5b687855e34d8d90484ca3589dfca3a28bf85c06f5cdafc1257b898f54c96f2bb24c22573ac7c474ee370983d45e8b5d6a4561d8e4f311e0c62b956a74c67602d2f9b6f67d22a86bb81c1ae13560e05bede4260152b3c224a53a5cbf7b06afd36ab24b5cdc2906e68885222b7ddcf5408148189acde716a5d10f8ee2d84b16dbba01b738d5fc2b529f473732680580e668f38a14066fb9c74b159c9424e242617adc48736825b01d97dac83537b11dd74c29de44e9b33d74f3db6413683c1603adb22ba7cf40b7f459dcbd4b98857d0185496897aa5cba0b89d847a99179a094f80ea6bd0bb64ac6a109227a8ba864d3570fcb04b9ed54f0f86f3c7f6412ddcd24489573b14c120f049aeea5b22dc2dfd3b0f15d8f765b36920f40a945fccdeee6fa01af81d0c83ac93dd0a8653a394110da6c5e8ab9128dfd7b683c42629506c1af90080cc1f7b0d541e69940ec52f8e5165378d578a4073894de6a9ddbdb65305964e0692e4ea1b49c0e331378441f05149ade048a1361d8e950d34c7f9051b7508837520d2139fe2fbc2566b0ffc0e0a81e877f859cc562704aeb54e66581eb77b848de6beabe011fd6f0b9c99f6757c7d8849f757a94c9845e07aebb4ea4df8e45b66ea01469569c96c160897fc289e80e1d70b04afa1b0b741a9dd66ad163bcefb6a32909c25b40327f5180416c1b5f4d846928325d54b72956bd57d36068dd670196a24e36b0fa35054c28903b49469e64da2c84b584eeb018ec766971de66ad9869b3f72c7ed533669209441eb5b812a331bc98c4b74164539a747069ad50084ca648ec99dcf43b4759a780c6d2c834d635178d5dd42fa30be1c99d843146bac331ba8fe3c0e37ab28f2b9a41a97fafa9a313259a6ce6fe4d5259824476234783cd1a99eb24b18a641b8ac42af9951a8b549d50e575b8f47eb501a4c02b7b9fe852b64ad662722acc08a0a9cc22126427790eafd6a1109ca9ae7cccbf6732aaccea9879ec82e53595cf240e7669be311ad2759e66bd2aa25175cc9f818de4f4dbfe1613834b836aa70593e732686d529e16dbfbdf8ca13cbd8425cee6a718d425d28ab03c4ca155fe1c72b84fcca203144ecb90e896365dd52aa702e548649e05c9e0ec3a90c1a655c9153f0b0c373804029b1e93cda6bc4e240a59bcdc3d38a8cb20e1caa6a18a289a2720a85ba1b0592d1bdb259f3385f649bc225bb3a6dfe3114b31cc712922d86fb32acdf35d06def986faa3bacc27fb1b5a0fba8975b6663fd748a4bae9a64b0563dd93667b690506051dcfe7ec3469556ed3229f059e736d2932b01d34d80c2241c4b02b3c3b131ada0149a35c28f7289d7645e115c80706574458eeaf9b3fd95c3344d69ca7f4ea65770754be8b5456dbd4d4adcc0e673300e03253309d67b98b179fa37fd1492c1e4985c824b30207567160518896f02a31d5bdbcbff83c86b14195c0b5901dd646112569b07c1adf7997081c2213fc8267872ce99215be0f0e5e3ef36f1fc744e2569db4c77e6c1207ab9c40ef7bc020d81aa29a751ae3cc1a0ac964aef01490785f1b9706bd866f82ef00c4cc6ffd8fd76b3bd4c75b2c9dd2683039e0b10fe8ae4240c5d3359a5b23b7f65065f4bf60d0f53a08245e5f25db5d6f96d1e0597d3f746cd4964b8cf0d527df970596014c067ba9ca45ced40f3709832971fdc7e40e889b280c125e473795b214fdb42e07a85cd01bd949219c99ec99280f556a8dbb7731947e57b4e95e0e0332202ee0b75ad63315e60ae4432ccaba6d75bb91adf2fc38ecc65f758d436528b9b4137905a45d6d205adc7b09099c88aa706bbefb9c9510ccf6301af7932959a6c83d2e0150b885d31b5d8e5e7924bb4b8e2c055486ccab18492c36050d9743a4a726942039f9a4bb51aed5e1e25ac23c3c140b182543623871079ada44e47a89245f7d4f834f77704bfc76354eb454a1fb306a529b26c0cfef82dc25b09bcceeaaf7f1794d4455a73982da9361fa124d01bd9f6136eee8d08804374575d33b34eb4bb9eeed6d0b0b06a5ee74c58240305895930d4ea64d2072791e7ae96d12ef9bc863f55fb2996daa74a7cb18031ae6d4e8e488dd68835141d269a6e63959a2c5e039d00ada8798334f7f4e6735d2c9b4134b8b944cfc060dc6c5a908fc62c4561526d341e4dbc1edb33bbbc3cbef73c8270f71c5cce66030aa87b4d08b3a597cca6ef331c13698433ba58f41807061903ec8c3694e938b11d7efb6907af490392291184c8243bac35a3bd05804825a5028f30be00a6e61307ad60f2c6e30050eab4c969b356effed3a3fb83e6b697593d141ef4c14e0a4a339053625770994a582607e97e498ad7eba8041e0fa4545bbe924129962972d28d4ed7751da8dbab32b903b1ac3c365971e14fe41d2328344b4581d2f537233bc1e57610b944964533f7085416192c84c0a4ce55c5ec3df66a13c7c0c7f093c370574a55875fa6db88f55f6d96a86da03b78340e3f38903ee6f308bcd3da72bc590e14b0a733d9e6f77bb488e0ddc7b90194e065f5faf42f0e071dba40124b810b6d6d9a6f7f98e2e77033ba6d2ba4af58a61ade50afe1658ecae29a8afefa09e3bb825cf793fc0b5fa4f40ab4be49ed91bff8570ea8dc4a5d821b3191f80d024948686f2319b46313dbedf2b47957d9c8dc7de4fef0098e6738d22029d3614ca44469703ca294192692dce0b65ba502035ca20b1caac8e0989965c33a469a5f7faa3328ac58648b83b9d603b082e12b36f8375e86c9befb2f91e8569a1b7bda9a1e76454ea667c69f5650120e2dfd6f17e4db029915b804122de89dcffe582d7b7db3a6cef70a45310bfed052de78dfc3e79203a41259c2926d64705ade168358af1613298cb5d238d7994227ee98042f7db6aaa0582e456f28fb7d9929464e5bc0b158b4a1909c430bbc6fcf1dda6173ca3b4e91edb4308b5cbfe91d0424e88351e594229909c6ea3b3e26ea110d85794e8ef105d48b48baba5c5e03b4acc3a79e0387c5ac4fa830295c59c23c2104d2793e75174abecb38179a1c22d069725d9f41a38db84264b8571088cf5bc3d1ec8e9d92a1c3a27a0934c185403318c5308a441a5f1caee068700b246b8a61d478c64cbe46d9536ef2f617abe722112ab40ad91b9508f683d12c8f1320d0ab6152dca41b2b65914c357b484c2a514d90ba44b26b09969008bf8d4691091f8449446a9170dfe32bbb6ae5a416251bcba88a51371b470491d40177890ca241a15c5905a4c9770996f3a6b624027dade5ae611b79835b982c56fdbc85ec29b84135d5c322932d84b0dda9fb39be4555a9a5c36457cbb0e3109c1bc80c4a6b0bdc81cb96aa74d340a23818e5fe193a775ab48bc020700bb049b3832ada6e6591672c805637d8649d835aec0ca8be4960b27b950c2507c265ac3352e5f05d7db4e2bee24e04b9c0a1b9f77383d0271be84d3198561a07448f89bdaecea2d (fun i => tight 11 0x27f000000004fe000000009fc000000013f8000000027f000000004fe000000009f8000040413ec000010027d800000004f9021000009f0800000013dc0000000679800410814ef001108409d8046000013a11800001273a00000004e4000801209c080002811370002a04026c00a000814d5800020109a3000880213400001000267000000a04cb0100000c9888c000a152ef100286625d200000004b700050002966500a00012c000020a0256800820404a3906070689380015860325607120006490010200448e0820410090421a1b4c51e8c04815123a01404248469cd5282108bc1130854f170820000022b00000623c500124c00188a815299510f86060240a1949229113c2b5188022084098741c030484af540ea03b094a415403220000057fe05000022fe0100901b1f453ec523c3db225584c779947906ad8efa054c91ddd81d0a646aba66851813073825919802e5d40808011c89110021138329a758a46e88748ba56da332425071ad33c2012fb4cb19920d5679e5e39148ca7ce5f381d8d1085f578b1238a20005612011020bebea8805776d74c52693fe2d3de7da9ee57bf4e7ed36aa5fddab44d4b74e9e996a825fe7358b4eab20dce2097f56edcfad22f7b7bbfea311ceef53b455f000400288ca0005321087954fb499fe63add2cd3d8f99dae0c766b2577b4ce1fef2ec9e9ad37ee9fa7333ae21fef260fc3b5b7bcb65deb9dcf954fc76f79f281df6e7f004e8501201209814a14189119caafbff62039befef963afe3edee3466fffdefff8b2f7d5fffd133d3e77f7e203fed7df3431fffeefef848dfeff7fa05f8bf7f7fc083fff800000b4030c294800b374daff ((z3 81) i))) d43
def t44 := early 4 4 (test 4 4 (checkG 4 3 (pull 4 3 d43) (zipF 3 4 (pull 3 4 d34))) (probe 3 3 r44_34 r44_43 d44) g44)
def b54 : Rack := ⟨440,slot 0x43e8868e701c2c855de0b8fe1a51832b74ce3099c601bccc18f39cfa1180b61594cd5268465c4ed481d5b8198502ef91762a6c0e412e585cb506b8284348263402e9b37e3c1a8c01a2b038e5123b02c9e01aaf868f916c0e0d29108842389a187e40e0b904b2242fa174221250c37920ae01553cc10a7c210ba09490c2ee753f04c2b04c76343c40ba50d1a807ed7407061a4141ccc0c73335be61d998da1c8c08f123ea20f0c571c03159061c816d3c396e4ce301331c1380667184ce3011582744fc3825cce3099c61338c04e1d031c90b2ec265f857278430515da80ec70197a83b0399c6072fba6718035cd0df8287c70437d4ce3099c600f07c12bd9b99799c60747dc1d12cce30092c61aa5ceac0890510dde07492020ed8730a99c60969e432a08b3000ab4c0f2ecd7bacce300c57815b78433e07e6f0687a10a3813c883885181ca29fe8ed6d8c15836cf8184281ddb092cc175521397063a3a10763a46c1864424ca065740fbd617288127625f0a10b62905d01fa6831fe0b9481cbe81cf20a98b10ec81c2d02e0a095af13686a8d94261e085bb04f1a208842acb87dec07f0887ec82c1089706070a0295c824700688a09f3e09dc81c3586b941158816e80265d048d40c28017328386605cb10ffb424f08eaaf87f980673415a6c30d286f560812a09ac0ee901c114046c827c28dc400b50a4570889c10d1e01a1f80659a0b6e4233c899a40fedc19060173e02f4a0fba4105b4378a1b05a17d322a4bcd83e03e980ac7a1348852cf034421333c0fda8d43d873af182ca8870023fa06f210fb6c097a8133d1cfb5064a827cfc191a04c390793268c801d870318707d3c2036835d6860d8463fc0dfd01f1205a3417d50247b04f7e869e7097ee82a7027ad082de10bc01dae853de83ba50e2620dc5827870427142066182182f3b0a5f9116166b510e6830b5d93962e0dd642bae84333063c26cb18d84e03398160f827af0ed8604d1d04a522563c53fb0b9bc06ffe6e568239388e4812b8624c50d85982f1e0709e705a820f086f1d0ef282d5801c7b064110ad000fd301a1f254c3174160c43c3a6d0866d08e666e5741301890e9159bc6bc202af286f9f126141a904d23e1bf98159d4908f4d970061bf116260c26c127403c75106de0c62441a884257442ee2bac8241a02edf04cbc97c70173b0babe063bc7602c205b8b4f8160d2132442b1d88c5704842247ac3fc98c70d3b5fc2a19c4deba04e20c88a1094c4ba385dbb072b40ea4d2a0d0254e081006a96837478861c0bcf816ca01c0d057a906a841f86859d305d92165900f2a419a48574b07c04262003acc04bfe166e00d16423bf05bbf44c2a27228327b05abf08f981c5ec1d8a22636065726b63048fb885bf0697c0908d217905b3499c6020fb42e1a055c70c85620d48dcfb82754092086d66c3ef2093e10bfc6312b05d2b826f6 19,(hashN 984365292 883245851 115 440 9 0x568ce623381414047a9511b54048142a006d80180051e9e8162209060de5d0019806291cd3010735f0180400110ae103b5080d7c1b07a90001214c5400051638804060f05c4a5f0183464000289040020000410021880230000e004060e2800806001b00c220e1c03c000706024001a0083c440f0683800070003c0002001101403)⟩
def d54 := fromU 30 b54 (vault 18 8 10 5 0x107290620800e05ce629062081b9ca0e520c4103618398a4188206a307314831040d06b38bdab49c19641cc520c41031c8398a41882061907314831040bf14831082000179390621084102e4a4a0e6288205a0a5210620800b194a4188410015e41cc520c4102ac5ad272904005434941cc31040a360e6290620813ec1cc520c41026d8398a4188204bb07314831040936d49418620811bc1cc520c410227c5a8e62882041f273148310407f6d4941cc4180f3ca0e620c4101d5ace2f6ad27038128398a410406ba0e629062080cf41cc520c41018e8398a4188202fd073148310405ba0e629062080af566c520c4101497b569394820275073148310404aa0e6290620808d41cc520c41010a8398a4188201f5073148310403aa0e6290620806d41cc520c4100ca941cc520c40171073148310402a28e6290620804a41cc520c4100848398a4188200e9073148310401920e6290620802a41cc520c410044941cc5208200650731483104008a526290620800841cc520c410000 0x14a514a504028924d6aa24915a891410514052552495045a529410448004800529448a505411654a045529452849249249055ac44a5045292948054451011052214a240455108aa04852944504056b592495ad44920885285290454a55290529429528452129290484a425a84182950204a416b5a851114521054a5285284a5109290415283008454ca8548494d14a20494a54aa0482414a80494d14a284aaa108a84594a45285228a8a204a9294450504404510524a4842855aa950904949085484a2a2892844229459055a8822084529494a04aa50852a1495494452552501495494450a9950a10a52294a11642aaa214a84215214a4455041052942941129444a412a524a681294a508412535a10812a8aa944156a94a541228a080211255249412929494812aaa4410112b2226a1115400401485094a4150a1428412a52929414889a9121124a492411555a2081462aaa10114b2909412108529414a48a5121504590aa100026b4a9149ad2a2526b4a81434a854aa4114a4a51414a55ad52114aa522412948256a112b520941112a2a64156b5ac201262aaa1210005525929554962a55525829431554a25214914a10a120294a501494a212411084514412208a88215424856a15104829414a28a212129451144114452948114b2948a149094c48150895288151329154129484a6211550aa8412295ac5011410041412082a0a212925a49412208808a12955aa941000045145319050ad6b50854a084210482a22a88488d6a4404aa2128a040004529522914a544a45295028d09214a2844229529055225454849ad0842855288a528494ca4450494294590494d14a105294a94485554532884aaaaaa4049ad652904a5512910558a14a4054552018054809480852914a9a048a882208494a62850415294a10441505150494d292905294851a84a856b5a854a20452844294aa50455288420548ca42504a21249a05294a4a5055ad42a504a1550aa84aad54aa84a52108404a50a95a8528914a9049490929048956a910404924529424914a5080012529449454a512505294490d5ac44a505212948085292524205228a8a204a956a9504a446b5885094a4280428528428494a69450554211550545114500554a52a50422a94490400154292a9548a4aa550292a90ca5108450452a94a284000a91535a2a254d68a81535a0c952954a0500090008401084010822ca9448899113220514c651404aaa134404a52095a84aa252228444a652204552a55a8455529190508420a504a2ca49484a2465210494a54a20404ab5aa642ad6a89092146b5284000a52a454a94a8952a52a0548d21154420524a532904a5494950402a2994541550aa8084129482052a969548494a535a842916b44852a10a94854a2532904aa2a90084809690104882015a84252844a85452852905552852912b4aa4a2ad2a9282b4aa4a4454592521464952881114a92921284210a81154a54a41002256a440815a810256a1084215689414a14a51a51412952ad5214924924811252a9481465290a214a494908129424854156b5084212844ad6214ab548a41155004001525295281248a2a28129544a6414115aa241294a856a1108a5264110a552a4122aa2108152944a44120b249081265155441404511541524954921294a84201054a5284120408102116b5ad041104a528812645546415288948a15114504012949252812a29929414651451012924a51012944529215548820015109451014a51129414854a294154b5952352d6544d4b59502a52129a10aa94440848aaa3188545515528544514a2055aa955a8544a4452855956a9a8489414aa84a52941a8529269450482954a40400015144949212884228a12529948a14914a25212844294a15044415012948094a14a442252124924924129294aa414a4a4a521152a950a12528956a106aa454414884a4a412955a8481250592481154a24901129292921294a50a8129500c02154b2151212850a5081552294a2156b114a415105510810842aa8812694a25210842aaa21525292921094a446a1124a51221152949481568a526a1294a504214a52a108104b5a4241268a516415685acaa11642a2641104a50a2126528d281288422aa1492921241528a296412529405212a94148a14a5014a4110a5529412652295215289488a1554551421202208aa128a8a250152894c8a1008421001294a22941112994881094a404a15289948a12535aca4152a9490812ab5aa9411111111012652211210154c88a55512229422aaaaaaa129442492106b5528214925a4921492954a4104b48094149294ca41115442501000569522a55a544a9569502a435294294a114300c14108a22aa0148aa8c92128b24a68125522254129328a8a1452994a4128a18060129294a6a1568252941252952941168a0d5412208ad5012235ac4412841102a1544aac14110a51228154825290111299488102b5022012a52a10a114aa54a415555522012945ad14116b4529210a528d2812821086a11092925212954a10a1148252941108aaa101255292521294a296212941489415652211412954a10a12954a464152a590a81505154501450a50a2146b5288a1100421081528a296212108294a108102040156a5114a10a529444116954d6a112b58a1410490ad541494995141014a10a512a318aaa2542aa15415684216a10ab512481094aad6a126b5954a126452aa814a4529641252954a412a94a10a15212909410002a4a2568a92855a2a4a05683288455041250a556a14a52ad6a12942214a14a225290108a594a414aa492a8114a52a10152329252128a0802012a04452a14005511412294a110129544a641 (·+1))
def g54 := fun j => (vault 28 3 5 2 0x723b917289544521b907c80 0x66e410870e840012019ba64cdb046cc8c0874d01011009a3264d5a090a21d3464e0d0000192346ec828412217340c20f3602019381011cb466c8008 (·+1)) ((hashN 1745696852 199280650 7 21 4 0x802a0c0) j)
def r54_44 := bids 5 (vault 4 6 7 3 0x234445fa3443efab4437d634431d63442bd634425fac641ed634418d634412d63440cd634406d634400 0xd75571651333b13b95779bb5355fd7d7f9113df51319bbdb133b7333fe79fb391777797b3 (fun i => tight 7 0x230000000046000000008c00000001180000000230000000046000000008c00000001180000000230000000046000000008c00000001180000000230000000046000000008c00000001180000000230000000046000000008c00000001180000000230000000046000000008c00000001180000000230000000046000000008c00000001180000000230000000046000000008c00000001180000000230000000046000000008c00000001180000000230000000046000000008c00000001180000000230000000046000000008c00000001180000000230000000046000000008c00000001180000000230000000046000000008c00000001180000000230000000046000000008c00000001180000000230000000046000000008c00000001180000000230000000046000000008c00000001180000000230000000046000000008c00000001180000000230000000046000000008c00000001180000000230000000046000000008c00000001142000000228000000045000000008a00000001140000000228000000045000000008a0000000110020000021800000084200040000840000000108000000021000000004200000000840000000108000000021000000004200000000840000000108000000021000000004200000000840000000108000000021000000004200000000840000000108000000021000000004200000000840000000108000000021000000004200000000840000000108000000021000000004200000000840000000108000000021000000004180000000802000000100000000020000000004000000000800000000100000000020000000003f000000107e00000000fc00000001f800000003f000000007e00000000fc00000001f800000003f000000007e00000000fc00000001f800000003f000000007e00000000fc00000001f400000003e000000007c00000000f800000001e800001003d000000007a00000000f400000001e800000003d000000007a00000000f400000001e800000003d000000007a00000000f400000001e800000003d000000007a00000000f400000001e800000003d000000007a00000000f400000001e800000003d000000007a00000000f400000001e800000003d000000007a00000000f400000001e800000003d000000007a00000000f400000001e800000003d000000007a00000000f400000001e800000003d000000007a00000000f400000001e800000003d000000007a00000000f400000001e800000003d000000007a00000000f400000001e001000003c000000007800000000f000000001e000000003c000000007610000000e800004001d000000003a000000007400000000e800000001d000000003a000000007201000000e400000001c8000000039000000007200000000e400000001c8000000039000000007200000000e400000001c8000000039000000007200000000e400000001c8000000039000000007200000000e400000001c8000000039000000007200000000e400000001c8000000039000000007080000000e000000001c0000000037000002006e00000000dc00000001b8000000037000000006e00000000dc00000001b8000000036000000016c00000000d800000001b0000000036000000006c00000000d800000001b0000000035000000406a00000000d400000001a8000000034000800006402002000c80000000190000000032000000006400000000c80000000190000000032000000006200010000c40000000188000000031000000006000400000c00000000180000000030000000006000000000c0000000018000000002f000001005e00000000bc000000017800000002f000000005e00000000bc000000017800000002f000000005e00000000bc000000017800000002f000000005e00000000bc000000017800000002e001000005c00000000b8000000017000000002e000000005c00000000b8000000017000000002e000000005c00000000b8000000017000000002d000800005800040000b0000000016000000002b100000005600000000a80200000150000000029000040005200000000a400000001480000000290000000052000000009c2000400138000000027000000004e00000000980000020130000000026000000004c00000000980000000128000000425000000004a00000000940000000128000000025000000004a00000000940000000128000000025000000004a000000009400000001280000000250000000048200000009000000001180002000220000010044000000008600000001080000000210000000042000000008400000001080000000210000000042000000008000400001000000000200000000040000000007c00000100f800000001f000000003e000000007800010000f000000001e000000003a100000007400000000e800000001d000000003a000000007400000000e800000001b0090000036000000006c00000000d800000001b0000000036000000006c00000000d800000001b0000000036000000006800020000d000000001a0000000034000000006440000000c80000000180000000130000000005c00000080b0001000016000000002c000000005800000000b0000000016000000002a800000005040000000a00000000140000000028000000005000000000a000000001204000040221000000044000000008800000001100000000200020000040000000008000000001000000000200000000040000000008000000001000000000200000000040000000008000000000f000008001c0020000034002000006800000000d000000001a0000000034000000006800000000d000000001a0000000034000000006000000040c00000000180000000030000000006000000000c000000001480002000280000000048800000009000000001200000000240000000048000000009000000001200000000240000000048000000009000000001000000004200000000040000000007001000000e000000001c0000000038000000007000000000e000000001c0000000038000000007000000000e000000001c0000000038000000007000000000e000000001800000400209000000040000000008000000001000000000200000000040000000008000000001000000000200000000030000100006000000000c000000001000002000101000000020000000004000000000800000000100000000020000000004000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ((z4 81) i))) d44
def r54_53 := fromU 32 (⟨98,slot 0xcd084debcd0810f7080f13a763d61622645e16e705ff6a96173acd08cd08cd08cd081bda09595ee61a3f0b5717405e7f0fa911450f4d4ea44d8e109820b01a820d0249230b3c209112311be5167459a616be1cae09a70f76477a1c5b173d1580200412f8085e09440ad712d21522cd08648ccd08481916b9cd0813651218cd080824cd081059163e084e0989cd080cd20896155c47b647390f140f0509940f5846814678cd08063709e90cc01ff1cd081c9dcd0821350bf2104fcd080d41cd08cd080aab 16,(hashN 660752767 1206674460 32 98 5 0x301400002ba108000420580621006b3a4e2104c1)⟩ : Rack) (vault 20 6 8 4 0x2209eaa8642094a8642008a666642084ca8642078ca864206cca8642060ca8642054ca8642048a8642003e86642203686644202ea86642024ca8642018a8664200e866442006644222000 0x12aa445fe11000255f011032445f410884845f41044ab33f81089332bf410b33335f810444889f81104ab33fe10900025ec11328445f01124954bfe11333545f811444533f6112888a5ec1052aa45fe11303245f811533243f011231325fe1084a901f410848445fa10a888abfc10248909f410445549f810889333fc10955333fe11132895fa10044b33f410425333f411234b11f810842213f210894b11fc10a88885f810455489f811242445fc1132aa89f810445553f811088925f610488853f010889245f2108ab549fa11244425f8114aa445f410932443fe1090b489fc108aa453fe11532445fe11244555f41108a495f810213491f4109332abf811033285f810894445f011332449fa1154aa45f410110845ec10848885f410884445fc10808953f8112a4245fe10808945f81012a425fa10a24453fe11548895f810424445fe10332845f41084424bfa10a31325fe10952023fa11088423f011445333fe10889325f811332a45f010a88931f010089445f411324245f8104a9001f610953325ec11548895f81091012bf41 (·+1))
def f54 := test 5 4 (zipF 4 4 (pull 4 4 d44)) (probe 4 3 r54_44 r54_53 d54) g54
def t54 := latest 4 4 true b44 f54
def b64 : Rack := ⟨357,slot 0x11c67518860ed9384128100ba077494e71821f71e6a902501a0da62e6a9010e341135ae6a9050ddf50f3f1da4e105f30c7371c67252a26116640d6d31154de6a900c66265f1214df3e6a90e6a90151ab6641e56ed9103a01b2c70953214ed21a8fc21c2420b88e6a900a88750fb8e6a90509ee1cb2464ee214bba0acbf114ca0ab426971a20aac0c37818bae0aa380a5b00c8170dd7717a70e6a9012d820c9cf0c648563f00eafb121f5152351eff222c3d0aa3708d431022218f871797d50f9d5837422e7b07078161ce1a12a684000d77b09db36e92b6c88f0b1aa06cc20989b5774b1b5650748651159130630e602242c7106f80c77213090180241a3690da1b192810bb4e1a22b1d9bf675e852b301152d57619143be5075c1262b244c456f041d5c813bbf511701bfd458791672c10bd8c5091465d9a6c3b408ba11c5d30db02103821b863165d524fca10528126c8782b35737b08e0a15a5814e44196de510030be7e1b9e67c694188da17cd320a0d0dcb510f191c933154f110f810958c122e46d7720e54a13b4409496211856a6f30e7db232061545812c5a21c1909cc30b2b60e5c40ba040e3d76ff99220730bbe413b0d0aa411309614eb01591620a5e53d8d1b6340ac7311a680d2d81a70a52ea31d2042312012d541a4731c1a3096d21948e106510aa161915f093c70d7491784e255000b25d11715209a721d8b6324057ed057f330939c09ef4591fd08be5158b04ebcf06fd577468221e0124281cc3765534113e510cdd1f70d105431122d1198460f8886389159b314d0e12c746c8971ba4b1bfab0c6bf1436e0c6081125b115e320d3c09a1e13e87114c821980566bb0e5641c52164cbf06c471615351ab317c4812e320c3e8189871dd2f18ab20b5368628c15ef00b63b06dff5939b1f1c21ba23577f4e6a901dcb920e0a0a70e662a508a8f0c43850fb3164fb51935529907faff1872a0ee2409ca884faa13feb1bf381cb4a1020a113d11b46de6a90683e11245611a2522e6f588ab22df316100111640ecec797fd56e251a03f5955d0916d1429e4ed270e6b6076b20c5d214e350bcd05122c522af0b1bb0713ee6a901b35f563b9530fb1f709217cb52b2d100820a86d17d9a4e6980985e55f9e14d320da3f08de50eaa00b6191240e60d9a5430d1011909441098d818bc21875b17eef0e49a0b0c20e51006b14108af09574073d91402ae6a90e6a900a7f66c8a414b45152b62400b1236f 20,(hashN 660752767 1206674460 93 357 9 0xd8185c090085429570608c0a2a1b80624022500028450e09c10be0302c0f15000c82a014481010690100444260f05c0e0f030225032380149c112481c3e8d0480438063dac8000d0f9c8420200004000c0b4680000090f8300500810224400020020f01004040e)⟩
def d64 := fromU 35 b64 (vault 20 24 10 6 0x2eb2aa2691e71a69859638c30a20610202c69a48a079e71a61861651240e30a20610408002a0f74cb0bacaa89a48a079859449238c2061020263f3ae36c2eb2aa2692281e71a61240e3081840227bedae99e58e17dd6d95d54d13cd2c920610201f8c2eb2aa2692281e71a61651240e30a20610201c8db4cb0bacaa89a48a079c69859438c2881820192e36d2eb2aa2692281e71a61240e30a206102015ac2eb2aa2692281e71a61651240e30a206102012ac2eb2aa2692281e71a61651240e30a20610200fac2eb2aa2692281e71a61651240e30a20610200cae77d73c6fbedae99e58e161651240e30a2020091cb0bacb2aa2281e71a61651240e30a206102005fcf1bedae9a6796385f75c59240e30a206102002cb2aa2692281e71a61651240e30c30a2061020000 0x516524d2812094a146a1556aa556a152a4a4a9412495492541000b2529449162a528922c14a512430a94a50841455518c5418c92a51081206b552821000124914a546492294a4c924529411248a52a24ad2129094194a5014a41542b5ad4219154aa25214d2a590a814544aac1414d6b594a415123290921a22522a94140810204012a8845504155129114a12529452941010842008152ab552aa1aaaaaaaaa154210856a1220a88aa212a9484a6215524954921510845144184210529418d28a296214924a492414d489515212c5294294122a4a4a904549495108a9292a009525254402a4a4a885412b5209412a52a94a81516b452921aca5292941a52329094151129948814a235ad101a912a2a6415464952881214a14294150a14a10a1002548a94a24a89529449502a528831504441501ac9094c4814a6949144102889956b551122ad6a20d6b5ac201056a99114aad5122294294ab5aa521129544a441828b4506a1514a4a514124924924814d685acaa1a8842aa88100144ad2a92a855a5525502b4aa4a3094a4a52014a6452aa812108021081129488d6a14a5288d6a149692524a18ca28a212151154004014a0a552901a904a52081aa88422aa1a1532a1521002a92c94a555258a94aaa4b0529434d6b24252194914a10a12108aa2121026b5ac924456b5124822d20252021a2128a222102655ad53248ab5aa2429249249241aa208808a14a255aa44152844ad62152844294a154248528a114a512294142948256a1529328a8a155508455412c854a294115051545014aa444aa4152525252412a94a94a4194929212415294842101a944529481a514a124210000129494a2941ac45294a219249249241a96954d6a149255249412d6b114a4120a2820a21a5294294a14a14a2ca41a10a52a941446b52214152a55aa54125288114a115294a14a11425290a0124002400215108a2a281ad52294a218894a446a12294a110a11294a504218ca29888a14a65222a8154a854aa414d10551081ad6b5084215504595281aa85542aa114a50a54a154a52a1081a08b21554182202288a194a511294122a884a28114294214a1822a208821a8490ad5414c50a50a21545328aaa1451145040112948094a1a08b2a512152a894c8a1a10854a521051445140100135a548a926b4a89524d69502a434c8aa8c921a5042109412a952ad5212152954a41055518c55545284294422d68a526a14a4284a52142108294a1002954964a552a92c54aa55258294321004210815294a84201929445292142105294a1a2884228a12d689414a109200120011450414501425298a141a2652295214c55542681002a8525525548a4aa4aa8149549432115542101aa52952a8192929494811294a506a15488528901924845292194a22529014a62452921a51452c9218894a112a191509a54a152942a56a1422aa21081ad424856a12948252941856aa5424152a15ad6a1a9642a264111550040014a48a2a281ad62852901455514ca214a6252aa81ad54a8490192294214a152905ad6a1285294294121129948818c62aaa101148a2a2881948844a641a4925a49215288492681525294d6a149484a4a4144115104412924a512214ca452a6811465290a2145294221418d6a5114a112948256a1ad4a2294a1ac21082941a282008281aa9414894152235ac44152944529412a082a0a21a1550aa84194a52ad6a14a94aa5281522a2556015494952881514100414152ab58102111642aaa214909292521226444c8812a1084294129554a464152924a51014105414541956a9ad0a19448a548818a8b24a681910a512281a56b52a1412a52954a4152912829414002480041956a94a541412b58a1414251444641800aa22a815288a52901ac889a91214a954a10a12850a142812214a51141114514c6414a535aca41a0a2a8a0a12ca48a5081228a080201ad6a152941a152a950a19262aaa12129292929215288a525414d14a14a4194a4a514a14210a52941454b595228a96b2a25152d654092a5aca89054b5951254ca4422521294a4a52812552495481256b112941ad5294a941484b5a4241528b5a29410aa88a2021002a5aa149554b52292aa96a05254352025a404122552225414aa492a921aa6b5954a1ad04a529412112994881002a5aca91554b59512aa96b2a0543a2294a11014294294a01529494a521146b5288a151084554415510945101426952c8415294a856a19094a404a1ad1282954155289948a12a64a4ca812aa1550aa114110454412a9544a641a8842aaa21514a525281a48a2a2881ad6a108421a14a52a1015542aa1541214aa54a410a529405214a0294a50152904ad481a25059248115132211410a94a50a8100001000b54292a916a4525522d40a4aa430294a2493552944922a2549315512194a842a5214a52a94a415114a9292124aa492a810a14a14a415504590aa14a0b2490814ca4455041a512991541096b484a4114a51a514111111111014908a526418c555108418020a288a1a954a956a14a54a5528144045115414914545121425145108152911ad621414aa522414d28a29641a5089528814a64554641555555554145101104411453194501850a142841416b5ad041 (·+1))
def g64 := fun j => (vault 28 3 5 3 0x45d122b1a11da85f441110048800 0x8b01e03101c13e89053047ef0e0978f920378fa20878fa20885121880009a4300082400008240851200400082401025d4212221400c220bc0c2213e0c262c284f1102062603c00056bd021103c0624dbe101213e (·+1)) ((hashN 1674027872 1670227400 6 19 4 0xb1a002) j)
def r64_54 := fromU 38 (⟨114,slot 0x1c7284c39420ec20dbc1294838f616591338c267180a92f99c608259267180a572063fd338c037908494399c60131da67180644599c600fda81baccce3014f7a1571c1ae087f6e181ca099ea67184ce30067301ae50174a07e1a123d60cbd430d28610a0ed74705a8173b0c3f20744a09dc857008b27808cf26b630205b832b90abca24b304deb834be41539338c016dc89f0a1331c68d40456202f4a081001a9041e0f871313732e0f1d448fa834421674c31ccc1f12024ec04842898d85d0886a300853e2c1f0204acce3006e2c09d526718031e7062b3338c043368265e08e4e2d81c49854ce3006693338c012f50381a075266fc7a67184ce3099c601f79013c8cce300bfc672c5c5cde05b4f 19,(hashN 660752767 1206674460 38 114 6 0x848930430008c01840020c418500600214400308020008604000b)⟩ : Rack) (vault 6 8 10 6 0x3c8029bb657963c71c7026e96579e5d0408024979e5d7410200022bae47563c80000200e72ae47563c801c7eb3b24715387018de72ae47563c80154daeba67963c8011ef75b6575638700e1ef4b6579638700a6b2575658e1c7007ab2595e58f200004e8dc715387000002baeb8dc7153870000 0x94d14a27d0414a512917c84145520187d06ab5aa95e6104884a4a5fc154a52527f04159488457e84815a811e419490854ff86529a515ea155288427b041494a54a7f0415a88220fd86a524a69fa1a10440afb04129252427f0412452894fd06aa51103f01942955afb0460a5409e81882015afb066b4210bfa104115aa25ec1a4a52a97f069442115e8194d68427e065529253f81a2860187c05554a253ec1a2ca494fc041294a944fe069484a69f819a52894fb84124a53297c84124a4842fe054b2948bea122a94497c06a94214bf6182414a87906a8aa403f81252ab5afa054300c15f212ad44927a050a55295ec1aaaaaa47f06208ad51f0104a452965ec1055488201f01052894ca5fc1049294ca5ec104a48a513f81aa2aa517e054aa528be810554a14a5f21055555221f81055455143fc1051048295e8105154554bfc1a5144517e8414aa52427d06a529295fc1494aa527e8694a2963ee1aaa91047d0414a22522fe06534a4a5fc10452994a5f4105684216bf8142294597c8454a0c03ee12948a52fc0412929294fe865295289f81051145289f4122965297c0554a514bea155568827d066528d29fe10492954a5f81a540300fc85652914bee105289488bf61a5529197c869544a65f41a552842fc842b50221ea1a5109297f04148ca494fe0508a54a5fc1a81114afb86529948bee155289247b054b29095f61 (·+1))
def r64_63 := fromU 36 (⟨113,slot 0xd83f0853c4416044902203078ee6718151085efb0b3701f63065ae671899c6022a999c62671899c6031ae99c6267180929c195c99c6043e815da8260199c604dda362d81ac799c626718061e033de0957a67180b1326718102dc5db606958264507da01c5305c84e3e21782c1c6441e041a8a0ce3c17a60b5981b2d063fc5b791380267180d0d41a7a398d02f120deb26718088b411e150135102c3b074270e35e543ac699c60196512f54189046b50545d18cc12d8199c60621917c110e420fb7e6718095d853db06410eb8d0c9843ac50ba0c24931861c11e5104c031a999c6021bf07b301d0006fa4d3af0941a671806d146030392812bfb0b3ec1196 18,(hashN 984365292 883245851 37 113 6 0x30480c00000401413800042c20200010c11413ca001000040080001)⟩ : Rack) (vault 21 6 8 4 0xa86420aea886420a44222000a066444209a88642209286444208a866442082ca8642076ca864206aa86420060a86420056ca864204aa86642040a86422036a8644202cca8642020a86422016a8642000cca8642000 0x2aa22557d855333445f812ad552af9049095493f012d2d2a47e04a453325e8149122217e044aaa445ec151112aafc055488245f61292d5217d844532955f610c242557e043542021f21492a9117c0533244b5ec124caa227e048b32895f4142425527d05154aab5ea12aad5117b8444b5489f0155292907f848444889f8110a25557c844aa5295ea1092a94a7b849494aa5f812920d50f904a332445f412aa222cff844895445fc122554ccfe05548932bf8124c9114fb84b4b5011f414042ac17b048154021e814ca224cfb84888ab55f014ca55227d8554aa333f012ad224cfc844508933fa12d522257a04aab5513ee149154ccfe84554aab5ea114cc910fc05548894bfe14cd5524ff04b4a2021f01114ca22fe052889331f2102a81097a049331545fe14a24112ff854445533f812ac04017d040354285ea128808557c054b44241f0152d2a427d04b44240bec14ca21117e048954445f81294ca227c055513289fa1224cca27b84b04954bee1112aa917a044aa444bec154ccd527e04b544441f6155222557a854b4b501f8140402a87b853288b33fc12a420557b854a20215ec12a222a97e042154091e4125524c97e8444aab25fe12d222557f849554883ee1114cd117e044b54889ec14aa24c97e0504954a5f2129115547e045089333f61 (·+1))
def f64 := test 6 4 (zipF 5 4 (pull 5 4 d54)) (probe 5 3 r64_54 r64_63 d64) g64
def t64 := latest 5 4 true b54 f64
def b65 : Rack := ⟨291,slot 0x84431c2b4368aad6a3e22bc25e8bc5658c83e97e0e33ba2ef50c4a7a19e5c4a085b342a0c08fcd8d2fd6a60a254a2ab43151540038dc818f50612293027a05a0bc180fbd8029d2fc3d2f487d404106bbb59fd82b3fb0085a20129ea615938029db80d50381794a80a7dac30894567f60acfec159fd8033fa309db2b07e5de0e44deb3fb0567f60103b641a73dc23b450709ad3f1db41f83d0324fb0a35da0b115a1b5c78f111725aeb315f8ca995dc5234848ac0200c489e1a26e579e8d24371706d8c82b766028d5983a30611f8382840f8699d9567f601b78e80aa060405f9afa2ab0f09981036605d4ca06d7363e2fce7805e86523488f6e04d3e6e2cb0484ea968aedf63c308c18a262b3fb020cb750e091c1a37e453bc506896e0edc0823a9583425304acf20c140c19c2c0ec36d8bcc14086e4618883c2b1f82d8fca0ffcb015971022f9f06be5e48afa675a39eb3fb0066ed50f8dce18205821c8d8709f412558e7a8110f1d0da738cb15ae52108d681faa08c74b3072bce1162f122fd48591135da3e61632513d74c8d1ea03efcae1b5600edd91028d69137a202c952055aed0ae01eacfec01971446c5e48477fa1094220df6a54851484788c1aa6f6336dac3cbfe8a43710fb880b63de81f977040e810531ba1236281a9560696255d828818696d60cf7875cb007e1340fbe40fb6138a876f4dca341fa900fce7e8962ff09650c1e2e181a93a83b39f13e590938bf538ba6880f6311b30759fd8038f050566bb0f19d2127aa508c8709cc4c101d600eef492d733ade6fd0ab898109834678d50d1dc6196cfe2039806eb7d83e2dc067b320fc7102819d06a1460b123432d06124f5a20185b0a544c85a420f951007fcd506a22e355eb5636f1037e190775ca12773c622802736bf1854a20fd2e438bea83be400ae04a1c1628ede7dafd39b1a7d5232ad1d76937040f4106f96676ca5c24e08a6d3e311acf20de4dc543cea907f10c412479ea183f0098ae9e155a6ca145b68308f88a87c917d66eb017e03b09f05136c4cb0b21845945d9f820d06e1b2a6890ecd815f8388fab03c75ea0d9de06b26f8c47881506360d3c006dc0d1f03130ac7721416bcebfab86e767093a1a1f7e04155ba055f9e3dbd8e0de4f124e3f9d44f513980e0def90251370d1327 23,(hashN 1173261303 1523013767 76 291 8 0x30e8e6b060004870201323b654b027a6bc3e306228f5f295d248b090022011a02020e050c021e000528491e263d83541a120f0104060d1f001400050301011a0d31040806010c381203051a)⟩
def d65 := fromU 42 b65 (vault 24 12 10 5 0xc41024ae6b16a4a0e62904045d8b5250731483104085a92949cc520c41001014a528398a52904101f0c5a928398a4188203b159c5ee629062080070f16a4a0e629062080d5e2d4941cc628c410193c5a928398a4188202f759c5ed5a5272904059b9ac5250731462080a562d4941cc520c410132c62d49418a418820235ac5a9283948310404039ab520e6290620807262d4941ce62904100ccc5a928398a4188201698b525073148310402739ab52507314820804062d4941cc520c410068c5a928398a4188200a1cd5a928398a418400d358b520e6290620800d6b16941cc520c410000 0x249248c5554114a2b2d55241484945088d21085144c8a2811528b452a2a12880455108a1144d32c8a241092cb110a2814a5554248141145449248a8108aaa8c555412b504ad052a1292aa92aa921004aaa2b214912aa8ac45242015494c4aaaad525292aaaa224128a5550412555554b2ca1231249248c4124492a2894a114952894a1214b2c8a285141292125142221545085145101024124920901455554234d21534a85151241529492145241091555142141008d45552531135155494a420a42252312814aa2a4aaaa414a528a2292412aaaa8155541555142145141245124d32c8112929292928128824904554128a252c4a14154208254a901492d249492412512b5229521015155494c4ad455525292a252494514a281492cb2d555410820952a41012aad552aad4108aaa891554104924920124108a2942490a1124a49492121282d482b504155495549554154553525554154ad4ad4ad410aaa882490410b14b2ca244114510228a281129484a5212104824924120100000145144ad48a21129252484921110022200041145294d314a154528acb5541284cb2a491211252492924a143220aaa514112514a2924a11292852522a12a24555512215349092aa92148a249245121132244c891212055555540a15554422aaa214aaa85554aa1454d2a14544122aaa891554148924493248152524a4b49414a5229535141249444aaaa414040402020212aaa31555441154422a8804100a9294955552a42425555425551022aaa2148492925248114a904a940a12aaa44534a214b55492492a12240b40912810940a42252211322b4c892a124493248924114ac35282d415292254a912124aab4d249412545454a2d012492aaab4d212295351520812b1252c4a54144a15224952115550920514142a9542a1541534a494852812b2a51294a414555450851415052b0d4a0a1000001248952a4492115552aaa95414b2cb10aaaa11022aa8915410042b2aa928888acaaa4a122515551229241550aaaaaaa014b2a34d24141255129285241144d34d2aaa1009555552244a355550891020b40912912212a8c5555108155524924aaa128428a2821012b554aab5541554aaaa555412495554b2c811042b5228a21252ca4a940a152424aaa4c4114924929248122952894a901289245134ca125122aaa2c41492145254a21541130d552a143414120a0a1532142d0a1212aaa1242aaa1009554d442b2a5553508aca2249492124a41292492d249212a92b2a8a921124924024921514a8a8a90415495554951412940a5494d210855554424a12a2c34d24141552cb2c8a281249255552ca12914a928a12100a9155352452a2554d4914254a281242aa120a0b0d0504128490a948d214892b224528144ad48a28d410912240912210125312aaaa4494a4aaaa92214a534c52ca101515522a24ad45544a892a22490a5144521285144d34aa1045554432ca12aac355555412b0c882aa9412aad55424841532245532241092142d0a121535152094a412aaa24534d215540aaaaaa81229251145281249534c850a1229249448aa1248c9554908114948aa525210155494a4aaa55523292aa8211554408aaa14a228a20114124920a2a2c215252525252412492555554a11244a9522481244a85234a412352b1252c41142234d24241245532a8914154ac494b1281132a89132a8110a28a0841412494852914a125428a092ca143554aab0c812020301010010aaaaaa815412940a54825414a8d349051412aaaaa05554144a529492141552229251121449248c955412aaa24555101234d241450a104828a092ca101553510acaad54d422b2aa21022aaa24541228d4a904101241155510ca154208254ac410b0d34905141252129484a41112a54892141005548a892b295512a24aca2224555448aa1252aaa1244a12a154aa150a14422aa8845414b55492aad21114d34a3454128aaa8914d21249048249241532a89154ca1284a494b292108a2880451412a9114d288812942490a5141555550aaaaa112490092492108423108422140088800110142aaaaaa8141108948c4a4414a2d14a8a8a1285145134d214b2c4428a4814aaa4aaa4aa12b5228a352a1045144534c2128a8b0d3490155555504a2a100aaa4a525552aa909095542244cb51322a1132d44c8ad2128a285145121092cb1534a81485554a48941528d15551221551092cb2c410915551022a100548aa8a9329512aa2a4ca22aaa49249541231555108aa15454825294a149009249240101522a24acaad44a892b2aa22aaaa2d15541254a252a412128a124a52941145144d34d2112402492490154a90410ad412b14512b5081145134d2aaa10a548254a4412a4aaa4aaa41009495555252a42555548ca25249252492412aa94520950120514aaa8481252129484a41532c9228924148ad3224ac812b4c892b22412150aa550aa12aaaa9249241 (·+1))
def g65 := fun j => (vault 28 3 4 2 0xae47e44942900 0x22c646911dd00912d3169749700954988214b98cc14319521a2a3cba52110e9521100 (·+1)) ((hashN 1745696852 199280650 4 13 3 0x805) j)
def r65_55 := fromU 44 (⟨90,slot 0x6e0f218a8b510b78360f427c941d9a7e6a902b1c388180ad0366091c78fa17c46f5fcd52020bd4046a379aa4031bcce6a900d10602a3a8cb2b41404f0cf6a96055a2f9740b96484a63443e38c18d412df8aa26939aa40ec90c4ebbe062b3c2c516de0b108d850a80d06453ea8827583fa83a87437472a1d3ae6a900ad16845be5cd52009dc7f3548061998491880c7757354802c59e2c866e6a9003b6506096414073162b0f35481602f02261f10461f3548052f24a720612abdf354839aa41cd5200d6250a7ae01d158273c2105ab3b83db9aa41cd52006bb908b680263500e2670b3c7873d688bee21cd2f 21,(hashN 545023465 1690320520 30 90 5 0x2078700028201080878c0c22c000888221020)⟩ : Rack) (vault 25 6 8 4 0xca864208aaa8642080866422078aa864206eca8642062a86642058ca864204cc86422040866442038866422030a8644202686642001e88864201686444200eea8642000 0x294248215f01140c00c0a7c04820aaaaabf6148214a104fd044aaa2b015f81508a48d28fd04884924923fc11451455147e0454a9254a9f41534a52ca57d04104104a29f812810410557e040a892b2abf015145141457f04544924829f8125553500afd05502a24acbf01048a492417f04ad0850805fa10a28b45147e054a52ca529fa12850920857d04aaaac30c3f01554d402b2fd0542142a103f012142a10217c04840840295fa12aa2b01497e055430c30abf412a4ca85557e85521292aa9f415491502aa7d8450850b021fa10155352457d0512514b123fa1252945294fe84aaaa854c9fc10155522442bf95542244abf6240aa8a932fe04854284285f614355555417d0482082aaabf412292411557f84820814515f410302850857d0428a2a8a29f81555555430fd0500a508529f415455525217c84a294a494bf8104a28a282fe049254a8a15f8110a500840fe04124922a29fe12a10210347d850c30c2aabf41508042842ff04a2854b2a5fc15140a28a2ff84529003003f4110490a1427d054d2a1454bfc150a10a140fc04a28a28105f810852900307d04923428413f812aaa082087e8405555522447f555542244fc892c48d28a5fc1142c49452fe0502102150bf0110a508a48fe0510a509209f41 (·+1))
def r65_64 := fromU 43 (⟨82,slot 0xd7490ba04070786ff990916d13feb6a6f35122ce6a90e6a900dcb5e6a90e6a90e6a9020a5e50fb36e92b0b0c256ed90a5b0e6a90e6a90e6a9011c677c69413b44e6a90e6a9010543161ce09cc311a251122d09496076b2152b62312015a58e6a9018987e6a907746820d3c0a86d06b14509ee0c6bf6d772e6a900774906cc210e340c9cf14ed2e6a905879117cd310f8108d4308ba118f87220730b63b1b5650b2b60c3e81a8fc126c8130634e7181ba231875b522af0e6b61152d164fb10528e6a9014b451bf381da4e0ecec 20,(hashN 545023465 1690320520 27 82 5 0x1c008cc30448708000024670802110000)⟩ : Rack) (vault 24 12 8 5 0x10731483104000201cc6318a418820000e52941cc631483104060c5a92841ce629060245a92941ca418c4100cb16a4a0e62906208035ac5a92829083104000 0x115500401f615294a8421f418ca28a213fe142105294bf8155289948bf810aa88a203f61a50421095fe1ad6a10843f61822a20883f01a81495495f414210a5295f41aa4b05295f81440451155f8154210856bf819502a5289fe1516524d29f4182202288bfc1051445141f01ac2108295f81511540041fa142108294bf81a96b2a055f01a28200829f014d69502a5f812a9544a65fc1145319451f41a51452c93f81ad6b50843f01800aa22a9f41441151045f012a1084295fc12d40a4aa5f41425145109fa10008a9292a279115252540fa02a4a4a89f63514100415f4152a894c8bf812c14a5125fc12108aa213f410492452951f79248a5283fe20d6b5ac21f41510845145f61a5294294bfa122a884a29fa1451145041f01502b4aa4bf8115294a14bfe14a6452aa9f41a2884228bf01114514c65fc1a2128a223f61a55258295f41425144465fa1842105295f418ca29888bf81aa208808bf810a94a5085fa1228a08021f818020a288bf61a14a52a11fc1141104545f41529484211f81001152d6544faa2a5aca81f8054b59513fa31294a5043fa1451011045fe1a96a05255f619154aa253f81551094511f61 (·+1))
def f65 := test 6 5 (zipG 6 3 (pull 6 4 d64)) (probe 5 4 r65_55 r65_64 (screened d65)) g65
def t65 := latest 6 4 false b64 f65
set_option maxHeartbeats 2000000 in
theorem game
    (y11 : parts t11 6 6 1)
    (y21 : parts t21 6 6 1)
    (y12 : parts t12 36 36 1)
    (y22 : parts t22 36 36 1)
    (y31 : parts t31 6 6 1)
    (y13 : parts t13 216 24 9)
    (y32 : parts t32 36 36 1)
    (y23 : parts t23 216 15 15)
    (y33 : parts t33 216 8 27)
    (y41 : parts t41 6 6 1)
    (y42 : parts t42 36 12 3)
    (y43 : parts t43 216 4 54)
    (y14 : parts t14 1296 28 47)
    (y24 : parts t24 1296 10 130)
    (y34 : parts t34 1296 5 260)
    (y44 : parts t44 1296 3 432)
    (y54 : parts t54 498 20 25)
    (y64 : parts t64 440 20 22)
    (y65 : parts t65 357 15 24)
    : Last := by
  intro m t p dark pos big
  have u11 : p.Covers 1 1 (live 1 d11) := by
    apply p.direct 1 1 d11
    apply p.grant 1 1 dark pos big seed (filterL 1 d11) g11
    · exact p.seedP
    exact p.earlyP 1 1 (f:=(test 1 1 seed (filterL 1 d11) g11)) (by decide) y11
  have u21 : p.Covers 2 1 (live 2 d21) := by
    apply p.direct 2 1 d21
    apply p.grant 2 1 dark pos big (zipF 1 1 (pull 1 1 d11)) (filterL 2 d21) g21
    · exact p.zipFP 1 1 _ (p.takeP 1 1 d11 u11)
    exact p.earlyP 2 1 (f:=(test 2 1 (zipF 1 1 (pull 1 1 d11)) (filterL 2 d21) g21)) (by decide) y21
  have u12 : p.Covers 1 2 (live 1 d12) := by
    apply p.direct 1 2 d12
    apply p.grant 1 2 dark pos big (zipG 1 0 (pull 1 1 d11)) (filterL 1 d12) g12
    · exact p.zipGP 1 0 _ (p.takeP 1 1 d11 u11)
    exact p.earlyP 1 2 (f:=(test 1 2 (zipG 1 0 (pull 1 1 d11)) (filterL 1 d12) g12)) (by decide) y12
  have u22 : p.Covers 2 2 (live 2 d22) := by
    apply p.probeP 1 1 r22_12 (fun _ => []) d22
    apply p.grant 2 2 dark pos big (checkG 2 1 (pull 2 1 d21) (zipF 1 2 (pull 1 2 d12))) (probe 1 1 r22_12 (fun _ => []) d22) g22
    · exact p.checkGP 2 1 _ _ (p.takeP 2 1 d21 u21) (p.zipFP 1 2 _ (p.takeP 1 2 d12 u12))
    exact p.earlyP 2 2 (f:=(test 2 2 (checkG 2 1 (pull 2 1 d21) (zipF 1 2 (pull 1 2 d12))) (probe 1 1 r22_12 (fun _ => []) d22) g22)) (by decide) y22
  have u31 : p.Covers 3 1 (live 3 d31) := by
    apply p.direct 3 1 d31
    apply p.grant 3 1 dark pos big (zipF 2 1 (pull 2 1 d21)) (filterL 3 d31) g31
    · exact p.zipFP 2 1 _ (p.takeP 2 1 d21 u21)
    exact p.earlyP 3 1 (f:=(test 3 1 (zipF 2 1 (pull 2 1 d21)) (filterL 3 d31) g31)) (by decide) y31
  have u13 : p.Covers 1 3 (live 1 d13) := by
    apply p.direct 1 3 d13
    apply p.grant 1 3 dark pos big (zipG 1 1 (pull 1 2 d12)) (filterL 1 d13) g13
    · exact p.zipGP 1 1 _ (p.takeP 1 2 d12 u12)
    exact p.earlyP 1 3 (f:=(test 1 3 (zipG 1 1 (pull 1 2 d12)) (filterL 1 d13) g13)) (by decide) y13
  have u32 : p.Covers 3 2 (live 3 d32) := by
    apply p.probeP 2 1 r32_22 r32_31 d32
    apply p.grant 3 2 dark pos big (checkG 3 1 (pull 3 1 d31) (zipF 2 2 (pull 2 2 d22))) (probe 2 1 r32_22 r32_31 d32) g32
    · exact p.checkGP 3 1 _ _ (p.takeP 3 1 d31 u31) (p.zipFP 2 2 _ (p.takeP 2 2 d22 u22))
    exact p.earlyP 3 2 (f:=(test 3 2 (checkG 3 1 (pull 3 1 d31) (zipF 2 2 (pull 2 2 d22))) (probe 2 1 r32_22 r32_31 d32) g32)) (by decide) y32
  have u23 : p.Covers 2 3 (live 2 d23) := by
    apply p.probeP 1 2 r23_13 r23_22 d23
    apply p.grant 2 3 dark pos big (checkG 2 2 (pull 2 2 d22) (zipF 1 3 (pull 1 3 d13))) (probe 1 2 r23_13 r23_22 d23) g23
    · exact p.checkGP 2 2 _ _ (p.takeP 2 2 d22 u22) (p.zipFP 1 3 _ (p.takeP 1 3 d13 u13))
    exact p.earlyP 2 3 (f:=(test 2 3 (checkG 2 2 (pull 2 2 d22) (zipF 1 3 (pull 1 3 d13))) (probe 1 2 r23_13 r23_22 d23) g23)) (by decide) y23
  have u33 : p.Covers 3 3 (live 3 d33) := by
    apply p.probeP 2 2 r33_23 r33_32 d33
    apply p.grant 3 3 dark pos big (checkG 3 2 (pull 3 2 d32) (zipF 2 3 (pull 2 3 d23))) (probe 2 2 r33_23 r33_32 d33) g33
    · exact p.checkGP 3 2 _ _ (p.takeP 3 2 d32 u32) (p.zipFP 2 3 _ (p.takeP 2 3 d23 u23))
    exact p.earlyP 3 3 (f:=(test 3 3 (checkG 3 2 (pull 3 2 d32) (zipF 2 3 (pull 2 3 d23))) (probe 2 2 r33_23 r33_32 d33) g33)) (by decide) y33
  have u41 : p.Covers 4 1 (live 4 d41) := by
    apply p.direct 4 1 d41
    apply p.grant 4 1 dark pos big (zipF 3 1 (pull 3 1 d31)) (filterL 4 d41) g41
    · exact p.zipFP 3 1 _ (p.takeP 3 1 d31 u31)
    exact p.earlyP 4 1 (f:=(test 4 1 (zipF 3 1 (pull 3 1 d31)) (filterL 4 d41) g41)) (by decide) y41
  have u42 : p.Covers 4 2 (live 4 d42) := by
    apply p.probeP 3 1 r42_32 r42_41 d42
    apply p.grant 4 2 dark pos big (checkG 4 1 (pull 4 1 d41) (zipF 3 2 (pull 3 2 d32))) (probe 3 1 r42_32 r42_41 d42) g42
    · exact p.checkGP 4 1 _ _ (p.takeP 4 1 d41 u41) (p.zipFP 3 2 _ (p.takeP 3 2 d32 u32))
    exact p.earlyP 4 2 (f:=(test 4 2 (checkG 4 1 (pull 4 1 d41) (zipF 3 2 (pull 3 2 d32))) (probe 3 1 r42_32 r42_41 d42) g42)) (by decide) y42
  have u43 : p.Covers 4 3 (live 4 d43) := by
    apply p.probeP 3 2 r43_33 r43_42 d43
    apply p.grant 4 3 dark pos big (checkG 4 2 (pull 4 2 d42) (zipF 3 3 (pull 3 3 d33))) (probe 3 2 r43_33 r43_42 d43) g43
    · exact p.checkGP 4 2 _ _ (p.takeP 4 2 d42 u42) (p.zipFP 3 3 _ (p.takeP 3 3 d33 u33))
    exact p.earlyP 4 3 (f:=(test 4 3 (checkG 4 2 (pull 4 2 d42) (zipF 3 3 (pull 3 3 d33))) (probe 3 2 r43_33 r43_42 d43) g43)) (by decide) y43
  have u14 : p.Covers 1 4 (live 1 d14) := by
    apply p.probeP 0 3 r14_4 r14_13 d14
    apply p.grant 1 4 dark pos big (zipG 1 2 (pull 1 3 d13)) (probe 0 3 r14_4 r14_13 d14) g14
    · exact p.zipGP 1 2 _ (p.takeP 1 3 d13 u13)
    exact p.earlyP 1 4 (f:=(test 1 4 (zipG 1 2 (pull 1 3 d13)) (probe 0 3 r14_4 r14_13 d14) g14)) (by decide) y14
  have u24 : p.Covers 2 4 (live 2 d24) := by
    apply p.probeP 1 3 r24_14 r24_23 d24
    apply p.grant 2 4 dark pos big (checkG 2 3 (pull 2 3 d23) (zipF 1 4 (pull 1 4 d14))) (probe 1 3 r24_14 r24_23 d24) g24
    · exact p.checkGP 2 3 _ _ (p.takeP 2 3 d23 u23) (p.zipFP 1 4 _ (p.takeP 1 4 d14 u14))
    exact p.earlyP 2 4 (f:=(test 2 4 (checkG 2 3 (pull 2 3 d23) (zipF 1 4 (pull 1 4 d14))) (probe 1 3 r24_14 r24_23 d24) g24)) (by decide) y24
  have u34 : p.Covers 3 4 (live 3 d34) := by
    apply p.probeP 2 3 r34_24 r34_33 d34
    apply p.grant 3 4 dark pos big (checkG 3 3 (pull 3 3 d33) (zipF 2 4 (pull 2 4 d24))) (probe 2 3 r34_24 r34_33 d34) g34
    · exact p.checkGP 3 3 _ _ (p.takeP 3 3 d33 u33) (p.zipFP 2 4 _ (p.takeP 2 4 d24 u24))
    exact p.earlyP 3 4 (f:=(test 3 4 (checkG 3 3 (pull 3 3 d33) (zipF 2 4 (pull 2 4 d24))) (probe 2 3 r34_24 r34_33 d34) g34)) (by decide) y34
  have u44 : p.Covers 4 4 (live 4 d44) := by
    apply p.probeP 3 3 r44_34 r44_43 d44
    apply p.grant 4 4 dark pos big (checkG 4 3 (pull 4 3 d43) (zipF 3 4 (pull 3 4 d34))) (probe 3 3 r44_34 r44_43 d44) g44
    · exact p.checkGP 4 3 _ _ (p.takeP 4 3 d43 u43) (p.zipFP 3 4 _ (p.takeP 3 4 d34 u34))
    exact p.earlyP 4 4 (f:=(test 4 4 (checkG 4 3 (pull 4 3 d43) (zipF 3 4 (pull 3 4 d34))) (probe 3 3 r44_34 r44_43 d44) g44)) (by decide) y44
  have u54 : p.Covers 5 4 (live 5 d54) := by
    apply p.probeP 4 3 r54_44 r54_53 d54
    apply p.grant 5 4 dark pos big (zipF 4 4 (pull 4 4 d44)) (probe 4 3 r54_44 r54_53 d54) g54
    · exact p.zipFP 4 4 _ (p.takeP 4 4 d44 u44)
    exact p.issueF 4 4 _ b44 u44 f54 (by decide) y54
  have u64 : p.Covers 6 4 (live 6 d64) := by
    apply p.probeP 5 3 r64_54 r64_63 d64
    apply p.grant 6 4 dark pos big (zipF 5 4 (pull 5 4 d54)) (probe 5 3 r64_54 r64_63 d64) g64
    · exact p.zipFP 5 4 _ (p.takeP 5 4 d54 u54)
    exact p.issueF 5 4 _ b54 u54 f64 (by decide) y64
  have u65 : p.Covers 6 5 (live 6 (screened d65)) := by
    apply p.probeP 5 4 r65_55 r65_64 (screened d65)
    apply p.grant 6 5 dark pos big (zipG 6 3 (pull 6 4 d64)) (probe 5 4 r65_55 r65_64 (screened d65)) g65
    · exact p.zipGP 6 3 _ (p.takeP 6 4 d64 u64)
    exact p.issueG 6 4 _ b64 u64 f65 (by decide) y65
  exact ⟨d65,u65⟩
end Web
end Fan.Lane.Tilt
end PowerEight
namespace PowerEight.Fan.Lane.Tilt.Web
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m11 : parts t11 6 6 1 := by
  unfold parts
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m21 : parts t21 6 6 1 := by
  unfold parts
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m12 : parts t12 36 36 1 := by
  unfold parts
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m22 : parts t22 36 36 1 := by
  unfold parts
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m31 : parts t31 6 6 1 := by
  unfold parts
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m13 : parts t13 216 24 9 := by
  unfold parts
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m32 : parts t32 36 36 1 := by
  unfold parts
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m23 : parts t23 216 15 15 := by
  unfold parts
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m33_0 : ∀ j : Fin 9, jobs t33 216 8 (j.val*3+0) = true := by
  intro j
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m33_1 : ∀ j : Fin 9, jobs t33 216 8 (j.val*3+1) = true := by
  intro j
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m33_2 : ∀ j : Fin 9, jobs t33 216 8 (j.val*3+2) = true := by
  intro j
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m33 : parts t33 216 8 27 := by
  intro i
  let j : Fin 9 := ⟨i.val/3, by omega⟩
  have a : ∀ r : Fin 3, jobs t33 216 8 (j.val*3+r.val)=true := by
    intro r
    fin_cases r
    · exact m33_0 j
    · exact m33_1 j
    · exact m33_2 j
  have b := a ⟨i.val%3,by omega⟩
  change jobs t33 216 8 (i.val/3*3+i.val%3)=true at b
  rwa [show i.val/3*3+i.val%3=i.val by omega] at b
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m41 : parts t41 6 6 1 := by
  unfold parts
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m42 : parts t42 36 12 3 := by
  unfold parts
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m43_0 : ∀ j : Fin 9, jobs t43 216 4 (j.val*6+0) = true := by
  intro j
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m43_1 : ∀ j : Fin 9, jobs t43 216 4 (j.val*6+1) = true := by
  intro j
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m43_2 : ∀ j : Fin 9, jobs t43 216 4 (j.val*6+2) = true := by
  intro j
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m43_3 : ∀ j : Fin 9, jobs t43 216 4 (j.val*6+3) = true := by
  intro j
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m43_4 : ∀ j : Fin 9, jobs t43 216 4 (j.val*6+4) = true := by
  intro j
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m43_5 : ∀ j : Fin 9, jobs t43 216 4 (j.val*6+5) = true := by
  intro j
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m43 : parts t43 216 4 54 := by
  intro i
  let j : Fin 9 := ⟨i.val/6, by omega⟩
  have a : ∀ r : Fin 6, jobs t43 216 4 (j.val*6+r.val)=true := by
    intro r
    fin_cases r
    · exact m43_0 j
    · exact m43_1 j
    · exact m43_2 j
    · exact m43_3 j
    · exact m43_4 j
    · exact m43_5 j
  have b := a ⟨i.val%6,by omega⟩
  change jobs t43 216 4 (i.val/6*6+i.val%6)=true at b
  rwa [show i.val/6*6+i.val%6=i.val by omega] at b
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m14 : parts t14 1296 28 47 := by
  unfold parts
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m24 : parts t24 1296 10 130 := by
  unfold parts
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m34_0 : ∀ j : Fin 26, jobs t34 1296 5 (j.val*10+0) = true := by
  intro j
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m34_1 : ∀ j : Fin 26, jobs t34 1296 5 (j.val*10+1) = true := by
  intro j
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m34_2 : ∀ j : Fin 26, jobs t34 1296 5 (j.val*10+2) = true := by
  intro j
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m34_3 : ∀ j : Fin 26, jobs t34 1296 5 (j.val*10+3) = true := by
  intro j
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m34_4 : ∀ j : Fin 26, jobs t34 1296 5 (j.val*10+4) = true := by
  intro j
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m34_5 : ∀ j : Fin 26, jobs t34 1296 5 (j.val*10+5) = true := by
  intro j
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m34_6 : ∀ j : Fin 26, jobs t34 1296 5 (j.val*10+6) = true := by
  intro j
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m34_7 : ∀ j : Fin 26, jobs t34 1296 5 (j.val*10+7) = true := by
  intro j
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m34_8 : ∀ j : Fin 26, jobs t34 1296 5 (j.val*10+8) = true := by
  intro j
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m34_9 : ∀ j : Fin 26, jobs t34 1296 5 (j.val*10+9) = true := by
  intro j
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m34 : parts t34 1296 5 260 := by
  intro i
  let j : Fin 26 := ⟨i.val/10, by omega⟩
  have a : ∀ r : Fin 10, jobs t34 1296 5 (j.val*10+r.val)=true := by
    intro r
    fin_cases r
    · exact m34_0 j
    · exact m34_1 j
    · exact m34_2 j
    · exact m34_3 j
    · exact m34_4 j
    · exact m34_5 j
    · exact m34_6 j
    · exact m34_7 j
    · exact m34_8 j
    · exact m34_9 j
  have b := a ⟨i.val%10,by omega⟩
  change jobs t34 1296 5 (i.val/10*10+i.val%10)=true at b
  rwa [show i.val/10*10+i.val%10=i.val by omega] at b
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m44_0 : ∀ j : Fin 18, jobs t44 1296 3 (j.val*24+0) = true := by
  intro j
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m44_1 : ∀ j : Fin 18, jobs t44 1296 3 (j.val*24+1) = true := by
  intro j
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m44_2 : ∀ j : Fin 18, jobs t44 1296 3 (j.val*24+2) = true := by
  intro j
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m44_3 : ∀ j : Fin 18, jobs t44 1296 3 (j.val*24+3) = true := by
  intro j
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m44_4 : ∀ j : Fin 18, jobs t44 1296 3 (j.val*24+4) = true := by
  intro j
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m44_5 : ∀ j : Fin 18, jobs t44 1296 3 (j.val*24+5) = true := by
  intro j
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m44_6 : ∀ j : Fin 18, jobs t44 1296 3 (j.val*24+6) = true := by
  intro j
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m44_7 : ∀ j : Fin 18, jobs t44 1296 3 (j.val*24+7) = true := by
  intro j
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m44_8 : ∀ j : Fin 18, jobs t44 1296 3 (j.val*24+8) = true := by
  intro j
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m44_9 : ∀ j : Fin 18, jobs t44 1296 3 (j.val*24+9) = true := by
  intro j
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m44_10 : ∀ j : Fin 18, jobs t44 1296 3 (j.val*24+10) = true := by
  intro j
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m44_11 : ∀ j : Fin 18, jobs t44 1296 3 (j.val*24+11) = true := by
  intro j
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m44_12 : ∀ j : Fin 18, jobs t44 1296 3 (j.val*24+12) = true := by
  intro j
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m44_13 : ∀ j : Fin 18, jobs t44 1296 3 (j.val*24+13) = true := by
  intro j
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m44_14 : ∀ j : Fin 18, jobs t44 1296 3 (j.val*24+14) = true := by
  intro j
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m44_15 : ∀ j : Fin 18, jobs t44 1296 3 (j.val*24+15) = true := by
  intro j
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m44_16 : ∀ j : Fin 18, jobs t44 1296 3 (j.val*24+16) = true := by
  intro j
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m44_17 : ∀ j : Fin 18, jobs t44 1296 3 (j.val*24+17) = true := by
  intro j
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m44_18 : ∀ j : Fin 18, jobs t44 1296 3 (j.val*24+18) = true := by
  intro j
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m44_19 : ∀ j : Fin 18, jobs t44 1296 3 (j.val*24+19) = true := by
  intro j
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m44_20 : ∀ j : Fin 18, jobs t44 1296 3 (j.val*24+20) = true := by
  intro j
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m44_21 : ∀ j : Fin 18, jobs t44 1296 3 (j.val*24+21) = true := by
  intro j
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m44_22 : ∀ j : Fin 18, jobs t44 1296 3 (j.val*24+22) = true := by
  intro j
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m44_23 : ∀ j : Fin 18, jobs t44 1296 3 (j.val*24+23) = true := by
  intro j
  fin_cases j <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m44 : parts t44 1296 3 432 := by
  intro i
  let j : Fin 18 := ⟨i.val/24, by omega⟩
  have a : ∀ r : Fin 24, jobs t44 1296 3 (j.val*24+r.val)=true := by
    intro r
    fin_cases r
    · exact m44_0 j
    · exact m44_1 j
    · exact m44_2 j
    · exact m44_3 j
    · exact m44_4 j
    · exact m44_5 j
    · exact m44_6 j
    · exact m44_7 j
    · exact m44_8 j
    · exact m44_9 j
    · exact m44_10 j
    · exact m44_11 j
    · exact m44_12 j
    · exact m44_13 j
    · exact m44_14 j
    · exact m44_15 j
    · exact m44_16 j
    · exact m44_17 j
    · exact m44_18 j
    · exact m44_19 j
    · exact m44_20 j
    · exact m44_21 j
    · exact m44_22 j
    · exact m44_23 j
  have b := a ⟨i.val%24,by omega⟩
  change jobs t44 1296 3 (i.val/24*24+i.val%24)=true at b
  rwa [show i.val/24*24+i.val%24=i.val by omega] at b
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m54 : parts t54 498 20 25 := by
  unfold parts
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m64 : parts t64 440 20 22 := by
  unfold parts
  intro i
  fin_cases i <;> decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
theorem m65 : parts t65 357 15 24 := by
  unfold parts
  intro i
  fin_cases i <;> decide +kernel

end PowerEight.Fan.Lane.Tilt.Web
open PowerEight PowerEight.Fan.Lane.Tilt PowerEight.Fan.Lane.Tilt.Web
theorem OMA.solution : OMA.R_oeis_a284343_R2.H1 := by
  intro n l hn s b c d f
  exact coneOK (game m11 m21 m12 m22 m31 m13 m32 m23 m33 m41 m42 m43 m14 m24 m34 m44 m54 m64 m65)
    OMAmo302465R1H1Legendre.legendre_three_squares n l hn s b c d f
