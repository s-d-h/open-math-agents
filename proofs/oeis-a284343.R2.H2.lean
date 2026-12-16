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
  ∑ p ∈ (Nat.primesLE x).filter (fun p => 64 < p ∧ IsInert (cq q) p), Real.log p / p

noncomputable def B : ℝ := ∑' p : Nat.Primes, Real.log (p : ℕ) / ((p : ℕ) : ℝ) ^ 2

def Sof (R : ℕ) : ℕ := R / 64

def Jof (R : ℕ) : ℕ := (R + 255) / 256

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


def Nonvanishing : Prop :=
  ∀ q R : ℕ, AnalyticSetting q → R.Prime → IsInert (cq q) R → 64 * q < R → R ≤ q ^ 5 →
    ∃ f : Row R → Col q R, minor q R f ≠ 0

def SizeBound : Prop :=
  ∀ q R : ℕ, AnalyticSetting q → R.Prime → IsInert (cq q) R → 64 * q < R → R ≤ q ^ 5 →
    ∀ f : Row R → Col q R, minor q R f ≠ 0 →
      Real.log (Delta q R f) / ((R : ℝ) ^ 2 * Sof R) ≤
        131/256 * Real.log R + 129/512 * Real.log q + 129/128 * Real.log 2 + 6 * Real.log R / R

def DivisibilityBound : Prop :=
  ∀ q R : ℕ, AnalyticSetting q → R.Prime → IsInert (cq q) R → 64 * q < R → R ≤ q ^ 5 →
    ∀ f : Row R → Col q R, minor q R f ≠ 0 →
      Iinert q R - Iinert q R / (2 * Sof R) - 5/2 ≤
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
  have h12 : 64 * Sof R ≤ R := by unfold Sof; omega
  have h48 : R ≤ 256 * Jof R := by unfold Jof; omega
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 256 by norm_num)
  calc 256 * (R * Sof R) = 4 * R * (64 * Sof R) := by ring
    _ ≤ 4 * R * R := Nat.mul_le_mul_left _ h12
    _ ≤ Fintype.card (Node q R) * (256 * Jof R) := Nat.mul_le_mul hn h48
    _ = 256 * (Fintype.card (Node q R) * Jof R) := by ring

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

abbrev sixteen_mul_lt {q R : ℕ} (hq : 16 ≤ q) (hR : 64 * q < R) : 16 * q < R ∧ 16 ≤ R := by
  constructor <;> nlinarith

abbrev two_A0_add_one_le {q R : ℕ} (hq : 16 ≤ q) (hR : 64 * q < R) : 2 * A0 q R + 1 ≤ R := by
  obtain ⟨h16q, h16⟩ := sixteen_mul_lt hq hR
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hsq : √(q : ℝ) ≤ q :=
    Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast (show 1 ≤ q by omega)))
  have h16q' : (16 : ℝ) * q < R := by exact_mod_cast h16q
  have hmain : 16 * ((R : ℝ) * √q) ≤ (R : ℝ) ^ 2 := by
    have : 16 * √(q : ℝ) ≤ R := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hR0]
  exact two_ceil_sqrt_add_one_le hmain (by omega)

abbrev two_B0_add_one_le {q R : ℕ} (hq : 16 ≤ q) (hR : 64 * q < R) : 2 * B0 q R + 1 ≤ R := by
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
  have hq3 : 16 ≤ q := le_trans (by norm_num) hq.large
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

abbrev params {q R : ℕ} (hq : 32768 ≤ q) (hq4 : 64 * q < R) :
    181 ≤ Real.sqrt q ∧ 100 ≤ Real.sqrt (R / Real.sqrt q) ∧
      Real.sqrt (R * Real.sqrt q) = Real.sqrt (R / Real.sqrt q) * Real.sqrt q ∧
      10000 * Real.sqrt q ≤ R := by
  have hqR : (32768 : ℝ) ≤ q := by exact_mod_cast hq
  have hq4R : (64:ℝ) * q < R := by exact_mod_cast hq4
  set u : ℝ := Real.sqrt q with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = q := Real.sq_sqrt (by positivity)
  have hu181 : 181 ≤ u := by nlinarith
  have huq : u ≤ q := by nlinarith
  have hRu : 10000 * u ≤ R := by nlinarith
  have ht0 : 0 ≤ Real.sqrt (R / u) := Real.sqrt_nonneg _
  have ht2 : Real.sqrt (R / u) ^ 2 = R / u := Real.sq_sqrt (by positivity)
  refine ⟨hu181, ?_, ?_, hRu⟩
  · have h : (10000 : ℝ) ≤ R / u := by rw [le_div_iff₀ (by linarith)]; linarith
    nlinarith
  · have h : (Real.sqrt (R / u) * u) ^ 2 = R * u := by
      rw [mul_pow, ht2]; field_simp
    rw [← h, Real.sqrt_sq (mul_nonneg ht0 hu0)]

abbrev one_le_Tof {q R : ℕ} (hq : 32768 ≤ q) (hq4 : 64 * q < R) : 1 ≤ Tof q R := by
  obtain ⟨hu, ht, hst, -⟩ := params hq hq4
  unfold Tof; rw [hst]; nlinarith

abbrev Tof_le {q R : ℕ} (hq : 32768 ≤ q) (hq4 : 64 * q < R) : Tof q R ≤ R := by
  obtain ⟨hu, -, -, hRu⟩ := params hq hq4
  have hs0 : 0 ≤ Real.sqrt (R * Real.sqrt q) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (R * Real.sqrt q) ^ 2 = R * Real.sqrt q :=
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  unfold Tof
  nlinarith

abbrev log_Tof {q R : ℕ} (hq : 32768 ≤ q) (hq4 : 64 * q < R) :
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

abbrev norm_node_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : 64 * q < R)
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

abbrev norm_entry_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : 64 * q < R)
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

abbrev norm_minor_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : 64 * q < R)
    (hc1 : 1 ≤ cq q) (f : Row R → Col q R) :
    ‖emb (cq q) hc1 (minor q R f)‖ ≤
      ((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i := by
  have h := norm_det_le_factorial_mul_prod
    ((emb (cq q) hc1 : OK (cq q) →+* ℂ).mapMatrix ((M q R).submatrix id f)) (rowBound q R)
    (fun i j => norm_entry_le hq hq4div hq4 hc1 f i j)
  have hcard : Fintype.card (Row R) = R * Sof R := by simp [Row]
  rw [hcard, ← RingHom.map_det] at h
  exact h

abbrev log_rowBound {q R : ℕ} (hq : 32768 ≤ q) (hq4 : 64 * q < R) (i : Row R) :
    Real.log (rowBound q R i) = (((i.1 : ℕ) + (i.2 : ℕ) : ℕ) : ℝ) * Real.log (Tof q R) +
      (Jof R : ℝ) * (Real.log R - Real.log (Tof q R)) := by
  have hT0 : 0 < Tof q R := by linarith [one_le_Tof hq hq4]
  have hR0 : (0 : ℝ) < R := by linarith [Tof_le hq hq4]
  unfold rowBound
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_div hR0.ne' hT0.ne']

abbrev one_le_rowBound {q R : ℕ} (hq : 32768 ≤ q) (hq4 : 64 * q < R) (i : Row R) :
    1 ≤ rowBound q R i := by
  have hT1 := one_le_Tof hq hq4
  have hTR := Tof_le hq hq4
  have hRT : 1 ≤ (R : ℝ) / Tof q R := by rw [le_div_iff₀ (by linarith)]; linarith
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hT1) (one_le_pow₀ hRT)

abbrev log_Delta_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : 64 * q < R)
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
    (hS12 : S * 64 ≤ R) (hJ48 : J * 256 ≤ R + 255) (hlT0 : 0 ≤ lT) (hlTR : lT ≤ lR)
    (hlN : lN ≤ 2 * lR) (hsm : 2 * sm ≤ R * S * (R + S)) (hlF : lF ≤ R * S * lN)
    (hlB : lB = sm * lT + R * S * (J * (lR - lT)))
    (hY : Y ≤ 2 * (lF + lB)) (hlT : lT = l2 + lR / 2 + lq / 4) :
    Y / (R ^ 2 * S) ≤ 131/256 * lR + 129/512 * lq + 129/128 * l2 + 6 * lR / R := by
  rw [div_le_iff₀ (by positivity)]
  have hRS0 : 0 ≤ R * S := by positivity
  have pa : 2 * lF ≤ 4 * (R * S * lR) := by nlinarith
  have pb : 2 * sm * lT ≤ 65 / 64 * (R ^ 2 * S * lT) := by
    have h1 := mul_le_mul_of_nonneg_right hsm hlT0
    have h2 : R * S * (R + S) ≤ 65 / 64 * (R ^ 2 * S) := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 hlT0
    linarith
  have pc : 2 * (R * S * (J * (lR - lT))) ≤ R ^ 2 * S * (lR - lT) / 128 + 2 * (R * S * lR) := by
    have hd : 0 ≤ lR - lT := by linarith
    have h1 : J ≤ R / 256 + 1 := by linarith
    have h2 : 0 ≤ R * S * (lR - lT) := mul_nonneg hRS0 hd
    have h3 : 0 ≤ R * S * lT := mul_nonneg hRS0 hlT0
    have h4 := mul_le_mul_of_nonneg_left h1 h2
    nlinarith
  have hrhs : (131/256 * lR + 129/512 * lq + 129/128 * l2 + 6 * lR / R) * (R ^ 2 * S) =
      R ^ 2 * S * (129/128 * lT + lR / 128) + 6 * (R * S * lR) := by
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
    have h : (64 : ℝ) ≤ R := by
      obtain ⟨hu, -, -, hRu⟩ := params hq0 hq4
      linarith
    have : 64 ≤ R := by exact_mod_cast h
    unfold Sof; omega
  have hSpos : (0 : ℝ) < Sof R := by exact_mod_cast hS1
  have hS12 : (Sof R : ℝ) * 64 ≤ R := by exact_mod_cast Nat.div_mul_le_self R 64
  have hJ48 : (Jof R : ℝ) * 256 ≤ R + 255 := by
    have : (R + 255) / 256 * 256 ≤ R + 255 := Nat.div_mul_le_self _ _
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

abbrev tail64 (K : ℕ) :
    ∑ k ∈ range K, log ((2 * k + 65 : ℕ) : ℝ) / ((2 * k + 65 : ℕ) : ℝ) ^ 2 ≤
      (log 63 + 1) / 126 := by
  set G : ℕ → ℝ := fun k => (log ((2 * k + 63 : ℕ) : ℝ) + 1) / ((2 * k + 63 : ℕ) : ℝ) with hG
  have hstep : ∀ k, 2 * (log ((2 * k + 65 : ℕ) : ℝ) / ((2 * k + 65 : ℕ) : ℝ) ^ 2) ≤
      G k - G (k + 1) := by
    intro k
    have h7 : (7 : ℝ) ≤ ((2 * k + 65 : ℕ) : ℝ) := by push_cast; linarith [k.cast_nonneg (α := ℝ)]
    have h := two_mul_log_div_sq_le h7
    have e1 : ((2 * k + 65 : ℕ) : ℝ) - 2 = ((2 * k + 63 : ℕ) : ℝ) := by push_cast; ring
    have e2 : ((2 * (k + 1) + 63 : ℕ) : ℝ) = ((2 * k + 65 : ℕ) : ℝ) := by push_cast; ring
    rw [e1] at h
    simp only [hG, e2]
    exact h
  have htel := Finset.sum_range_sub' G K
  have hGK : 0 ≤ G K := by
    simp only [hG]
    have : (1 : ℝ) ≤ ((2 * K + 63 : ℕ) : ℝ) := by push_cast; linarith [K.cast_nonneg (α := ℝ)]
    exact div_nonneg (by linarith [Real.log_nonneg this]) (by linarith)
  have hG0 : G 0 = (log 63 + 1) / 63 := by norm_num [hG]
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ range K) => hstep k
  rw [← Finset.mul_sum, htel, hG0] at hsum
  linarith



abbrev large_primes {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) (hb : ∀ p ∈ P, 64<p) :
    ∑ p ∈ P, log (p : ℝ) / (p : ℝ) ^ 2 < 1 / 24 := by
  let a := range (P.sup id + 1)
  have s : P ⊆ a.image (fun k => 2*k+65) := by
    intro p h
    have l : p ≤ P.sup id := Finset.le_sup (f := id) h
    have := hb p h
    rcases (hp p h).eq_two_or_odd' with r|⟨j,e⟩
    · omega
    exact mem_image.mpr ⟨(p-65)/2,mem_range.mpr (by omega),by omega⟩
  have i : Set.InjOn (fun k => 2*k+65) (a : Set ℕ) := by intro x _ y _ h;simp only at h;omega
  apply lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg s
    (fun p _ _ => div_nonneg (log_natCast_nonneg _) (sq_nonneg _)))
  rw [sum_image i]
  apply (tail64 _).trans_lt
  have g := log_le_log (by norm_num : (0:ℝ)<63) (show (63:ℝ)≤2^6 by norm_num)
  rw [log_pow] at g
  norm_num at g
  linarith [log_two_lt_d9]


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

abbrev divisibility_of_subset (hq : AnalyticSetting q) (hq4 : 64 * q < R)
    (f : Row R → Col q R) (hf : minor q R f ≠ 0) (P : Finset ℕ) (hPR : P ⊆ Nat.primesLE R)
    (hPi : ∀ p ∈ P, IsInert (cq q) p) (h3 : ∀ p ∈ P, 64<p) :
    (∑ p ∈ P, Real.log p / p) - (∑ p ∈ P, Real.log p / p) / (2 * Sof R) - 5/2 ≤
      Real.log (Delta q R f) / ((R : ℝ) ^ 2 * Sof R) := by
  classical
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primesLE (hPR hp)

  have hR : 4096 ≤ R := by
    have h1 : 32768 ≤ q := hq.large
    omega
  have hS0 : 0 < Sof R := by unfold Sof; omega
  have hS13 : R ≤ 65 * Sof R := by unfold Sof; omega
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
  have hB : ∑ p ∈ P, Real.log p / (p : ℝ) ^ 2 < 1 / 24 := A004432Det.Primes.large_primes hPp h3
  have hI : 0 ≤ ∑ p ∈ P, Real.log p / p := sum_nonneg fun p hp =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast (hPp p hp).one_lt.le)) (Nat.cast_nonneg _)
  set I := ∑ p ∈ P, Real.log p / p
  set θ := ∑ p ∈ P, Real.log p
  set B := ∑ p ∈ P, Real.log p / (p : ℝ) ^ 2
  have t1 : (S : ℝ) * R * θ ≤ S * R * (3 / 2 * R) :=
    mul_le_mul_of_nonneg_left hθ.le (by positivity)
  have t2 : (R : ℝ) ^ 3 / 3 * B ≤ (R : ℝ) ^ 3 / 3 * (1 / 24) :=
    mul_le_mul_of_nonneg_left hB.le (by positivity)
  have t3 : (R : ℝ) ^ 3 ≤ (R : ℝ) ^ 2 * (65 * S) := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hS13) (by positivity)
  rw [le_div_iff₀ (by positivity)]
  have e : (I - I / (2 * S) - 5/2) * ((R : ℝ) ^ 2 * S) =
      S * R ^ 2 * I - (R : ℝ) ^ 2 / 2 * I - 5/2 * R ^ 2 * S := by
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
    (fun p hp => (mem_filter.mp hp).2.2) (fun p hp => (mem_filter.mp hp).2.1)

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


end A004432Det.Primes

end

namespace A004432Det

/-- The determinant upper bound on the total inert weight uses only a
large multiple of four and one inert auxiliary prime. -/
abbrev inert_weight_bound {n R : ℕ} (hn : 8192 ≤ n) (hR : R.Prime)
    (hi : IsInert n R) (hlo : 64*(4*n) < R) (hhi : R ≤ (4*n)^5) :
    Iinert (4*n) R-Iinert (4*n) R/(2*(Sof R:ℝ))-5/2 ≤
      131/256*Real.log R+129/512*Real.log (4*n:ℕ)+129/128*Real.log 2+6*Real.log R/R := by
  have hq : AnalyticSetting (4*n) := ⟨by omega, dvd_mul_right _ _⟩
  have he : IsInert (cq (4*n)) R := by simpa [cq] using hi
  obtain ⟨f,hf⟩ := nonvanishing _ _ hq hR he hlo hhi
  exact (divisibilityBound _ _ hq hR he hlo hhi f hf).trans (Size.sizeBound _ _ hq hR he hlo hhi f hf)

end A004432Det
namespace A004432Spacing

open Real Finset MeasureTheory

private abbrev rd {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => log t/t) ((1-log x)/x^2) x := by
  simpa only [inv_mul_cancel₀ hx.ne',mul_one] using
    (Real.hasDerivAt_log hx.ne').fun_div (hasDerivAt_id' x) hx.ne'

lemma root_weight (v : ℕ → ℝ) (hv : ∀ p, 0 ≤ v p) {a b A B : ℝ}
    (hA : 0 ≤ A) (ha : exp 1 ≤ a) (hab : a ≤ b)
    (hN : ∀ t ∈ Set.Icc a b, ∑ k ∈ Icc 0 ⌊t⌋₊, v k ≤ A*√t+B*t) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (log (k:ℝ)/k)*v k ≤
      A*(2*(log a+1)/√a)+B*(log a+(log b^2-log a^2)/2) := by
  let f (t : ℝ) := log t/t
  let N (t : ℝ) := ∑ k ∈ Icc 0 ⌊t⌋₊, v k
  let G (t : ℝ) := A*√t+B*t
  let H (t : ℝ) := A*(2*(log t+1)/√t)+B*(log t-log t^2/2)
  have ha0 := (exp_pos 1).trans_le ha
  have hloga : 1 ≤ log a := by
    simpa only [log_exp] using log_le_log (exp_pos 1) ha
  have hpos (t : ℝ) (ht : t ∈ Set.Icc a b) : 0 < t := ha0.trans_le ht.1
  have hdiff (t : ℝ) (ht : t ∈ Set.Icc a b) : DifferentiableAt ℝ f t :=
    (rd (hpos t ht)).differentiableAt
  have hdf (t : ℝ) (ht : t ∈ Set.Icc a b) : deriv f t=(1-log t)/t^2 :=
    (rd (hpos t ht)).deriv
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
      have ht0 := hpos t ht
      have u := Real.hasDerivAt_sqrt ht0.ne'
      have hh : HasDerivAt (fun x : ℝ => 2*(log x+1)/√x)
          ((1-log t)/t^2*√t) t := by
        apply (((h.add_const 1).const_mul 2).fun_div u (sqrt_pos.mpr ht0).ne').congr_deriv
        have hr := sqrt_pos.mpr ht0
        have hs := sq_sqrt ht0.le
        generalize √t = r at hr hs ⊢
        rw [← hs]
        field_simp
        <;> ring
      have hd := (hh.const_mul A).add ((h.sub ((h.pow 2).div_const 2)).const_mul B)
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
  have he' : f b*G b-(H b-H a) ≤ A*(2*(log a+1)/√a)+B*(log a+(log b^2-log a^2)/2) := by
    dsimp [f,G,H]
    have b1 : 1 ≤ log b := hloga.trans (log_le_log ha0 hab)
    have ub : A*(log b/b*√b) ≤ A*(2*(log b+1)/√b) := by
      apply mul_le_mul_of_nonneg_left _ hA
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hb0 (sqrt_pos.mpr hb0),mul_assoc,← sq,sq_sqrt hb0.le]
      nlinarith
    have u : log b/b*b=log b := div_mul_cancel₀ _ hb0.ne'
    have v := congrArg (fun x => B*x) u
    linarith only [ub,v]
  apply le_trans _ he' 
  change (∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k*v k) ≤ _
  rw [he]
  rw [hintegral] at hmono
  linarith

end A004432Spacing
namespace A004432PrimeMass
open Classical Finset Real A004432Det

def Split (n p : ℕ) := p.Prime ∧ 64 < p ∧ ∃ r : ZMod p, r ≠ 0 ∧ r^2+(n : ZMod p)=0
noncomputable def weight (p : ℕ) : ℝ := log (p:ℝ)/p

lemma W (p : ℕ) : 0 ≤ weight p :=
  div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg p)

noncomputable def tp (R : ℕ) := ∑ p ∈ Nat.primesLE R, weight p

lemma small : 3/2 ≤ tp 16 ∧ tp 16 ≤ 19/10 := by
  have f : Nat.primesLE 16={2,3,5,7,11,13} := by decide +kernel
  have g (x : ℝ) (a : ℕ) (b : (2:ℝ)^a≤x) (c : x≤2^(a+1)) :
      a*log 2≤log x ∧ log x≤(a+1)*log 2 := by
    have z := log_le_log (by positivity) b
    have u := log_le_log (lt_of_lt_of_le (by positivity) b) c
    rw [log_pow] at z u
    push_cast at u
    exact ⟨z,u⟩
  have u := g 5 2 (by norm_num) (by norm_num)
  have v := g 7 2 (by norm_num) (by norm_num)
  have r := g 11 3 (by norm_num) (by norm_num)
  have s := g 13 3 (by norm_num) (by norm_num)
  norm_num at u v r s
  unfold tp
  rw [f]
  norm_num [weight]
  constructor <;> linarith [Real.log_two_lt_d9,Real.log_two_gt_d9,Real.log_three_lt_d9,Real.log_three_gt_d9]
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

abbrev determinant_errors {R S I : ℝ} (hR : 100000000 ≤ R) (hS : R ≤ 80*S)
    (hI : I ≤ Real.log R + 3/2) :
    I/(2*S) + 6*Real.log R/R ≤ 1/20 := by
  have hR₀ : 0 < R := by linarith
  have hS₀ : 0 < 2*S := by linarith
  have hlog : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have hs₀ := Real.sqrt_pos.mpr hR₀
  have hsq := Real.sq_sqrt hR₀.le
  have hs : 10000 ≤ Real.sqrt R := Real.le_sqrt_of_sq_le (by norm_num; exact hR)
  have hy : Real.log R ≤ 2*Real.sqrt R := by
    have hlog' := Real.log_le_sub_one_of_pos hs₀
    rw [Real.log_sqrt hR₀.le] at hlog'
    linarith
  have hfrac : I/(2*S) ≤ (40*(Real.log R + 3/2))/R := by
    rw [div_le_div_iff₀ hS₀ hR₀]
    have hr := mul_le_mul_of_nonneg_right hI hR₀.le
    have hr' := mul_le_mul_of_nonneg_left hS (by linarith : 0 ≤ Real.log R + 3/2)
    nlinarith only [hr, hr']
  calc
    I/(2*S) + 6*Real.log R/R ≤ (40*(Real.log R + 3/2))/R + 6*Real.log R/R :=
      add_le_add_left hfrac _
    _ ≤ 1/20 := by
      rw [← add_div, div_le_iff₀ hR₀]
      have hr := mul_le_mul_of_nonneg_right hs hs₀.le
      nlinarith only [hy, hs, hsq, hr]


lemma small64 : tp 64 ≤ 69/20 := by
  let P : Finset ℕ := {17,19,23,29,31,37,41,43,47,53,59,61}
  have h : Nat.primesLE 64 = Nat.primesLE 16 ∪ P := by decide +kernel
  have g : Disjoint (Nat.primesLE 16) P := by decide +kernel
  have l : ∑ p∈P, weight p ≤ ∑ p∈P, 6*log 2/(p:ℝ) := by
    apply sum_le_sum
    intro p hp
    have j : p∈Nat.primesLE 64 := h.symm ▸ mem_union_right _ hp
    obtain ⟨a,b⟩ := Nat.mem_primesLE.mp j
    have c := log_le_log (Nat.cast_pos.mpr b.pos : (0:ℝ)<p) (show (p:ℝ)≤2^6 by exact_mod_cast a)
    rw [log_pow] at c
    norm_num at c
    exact div_le_div_of_nonneg_right c (by positivity)
  unfold tp
  rw [h,sum_union g]
  have t := small.2
  unfold tp at t
  have b : (∑ p∈P,6*log 2/(p:ℝ))≤31/20 := by
    norm_num [P]
    linarith [Real.log_two_lt_d9]
  linarith [Real.log_two_lt_d9]
noncomputable def bank (n R : ℕ) := (Nat.primesLE R).filter (Split n)
noncomputable def ink (n R : ℕ) := (Nat.primesLE R).filter (fun p => 64 < p ∧ IsInert n p)

lemma pay {n R : ℕ} (hn : 10^8 ≤ n) :
    tp R ≤ (∑ p ∈ bank n R, weight p) + tp 64 + (∑ p ∈ ink n R, weight p) + log n/65 := by
  let h := (Nat.primesLE R).filter fun p => 64<p ∧ p∣n
  have he : (∑ p ∈ h, weight p) ≤ log n/65 := by
    have f : h ⊆ n.primeFactors := by
      intro p hp
      obtain ⟨g,_,a⟩ := mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE g,a,by omega⟩
    rw [le_div_iff₀ (by norm_num),Finset.sum_mul]
    apply le_trans _ (factor_log_le (show 0<n by omega))
    refine le_trans (sum_le_sum (fun p hp => ?_)) (sum_le_sum_of_subset_of_nonneg f (fun p _ _ => log_natCast_nonneg p))
    have u : (65:ℝ)≤p := by exact_mod_cast (show 65 ≤ p from (mem_filter.mp hp).2.1)
    unfold weight
    rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith : (0:ℝ)<p)]
    exact mul_le_mul_of_nonneg_left u (log_natCast_nonneg _)
  have s : Nat.primesLE R ⊆ bank n R ∪ Nat.primesLE 64 ∪ ink n R ∪ h := by
    intro p hp
    have pr := Nat.prime_of_mem_primesLE hp
    by_cases b : 64 < p
    · by_cases d : p ∣ n
      · exact mem_union_right _ (mem_filter.mpr ⟨hp,b,d⟩)
      refine mem_union_left _ ?_
      by_cases a : IsInert n p
      · exact mem_union_right _ (mem_filter.mpr ⟨hp,by omega,a⟩)
      unfold IsInert at a
      push Not at a
      obtain ⟨r,hr⟩ := a
      refine mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,pr,b,r,?_,?_⟩))
      · rintro rfl
        apply d
        rw [← ZMod.natCast_eq_zero_iff]
        simpa using hr.symm
      · simp at hr
        exact eq_neg_iff_add_eq_zero.mp hr
    exact mem_union_left _ (mem_union_left _ (mem_union_right _ (Nat.mem_primesLE.mpr ⟨by omega,pr⟩)))
  have u (a b : Finset ℕ) : ∑ p ∈ a ∪ b, weight p ≤ (∑ p ∈ a, weight p)+(∑ p ∈ b, weight p) := by
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun p _ => W p)
  exact (sum_le_sum_of_subset_of_nonneg s (fun p _ _ => W p)).trans
    ((u _ _).trans (add_le_add ((u _ _).trans (add_le_add_left (u _ _) _)) he))
lemma mass {n : ℕ} (hn : 10^8 ≤ n) (ht : 29 ≤ log (4*n:ℕ)) :
    177/200*log (4*n:ℕ) ≤ ∑ p ∈ bank n ((4*n)^3), weight p := by
  let q := 4*n
  let R := q^3
  let t := log (q:ℝ)
  have t0 : 29 ≤ t := ht
  have kq : 64 ≤ q := by unfold q;omega
  have r1 : 2 ≤ 64*q := by omega
  have r2 : 64*q≤R := by unfold R;nlinarith [Nat.pow_le_pow_right (show 0<q by omega) (by decide : 2≤3)]
  have h2 : 2≤R := r1.trans r2
  have low : 3*t-7/3 < tp R := by
    have g := (Primes.lemmaTwoA R h2).1
    dsimp [R] at *
    rw [Nat.cast_pow,log_pow] at g
    norm_num only [Nat.cast_ofNat] at g
    exact g
  change 177/200*t ≤ ∑ p ∈ bank n R, weight p
  let a := (ink n R).filter fun p => 64*q<p
  by_cases e : a.Nonempty
  · let m := a.max' e
    have ma : m ∈ a := max'_mem a e
    obtain ⟨mi,ml⟩ := mem_filter.mp ma
    obtain ⟨mp,g,mt⟩ := mem_filter.mp mi
    obtain ⟨mr,pr⟩ := Nat.mem_primesLE.mp mp
    have sub : ink n R ⊆ ink n m := by
      intro p hp
      obtain ⟨u,h⟩ := mem_filter.mp hp
      apply mem_filter.mpr
      refine ⟨Nat.mem_primesLE.mpr ⟨?_,Nat.prime_of_mem_primesLE u⟩,h⟩
      by_cases l : 64*q<p
      · exact le_max' a p (mem_filter.mpr ⟨hp,l⟩)
      omega
    have up := sum_le_sum_of_subset_of_nonneg (f:=weight) sub (fun p _ _ => W p)
    have um : (∑ p ∈ ink n m, weight p) ≤ log m + 3/2 :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => W p)).trans
        (Primes.lemmaTwoA m pr.two_le).2.le
    have hb : m ≤ q^5 := mr.trans (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 5))
    have hD := inert_weight_bound (by omega : 8192≤n) pr mt ml hb
    have eq : Iinert (4*n) m = ∑ p ∈ ink n m, weight p := by
      change (∑ p ∈ ink (cq (4*n)) m, weight p) = _
      rw [show cq (4*n)=n by unfold cq;omega]
    rw [eq] at hD
    have mm : 10^8≤ m := by unfold q at *;omega
    have er := determinant_errors (by exact_mod_cast mm : (100000000:ℝ)≤ m)
      (show (m:ℝ)≤80*(Sof m:ℝ) by exact_mod_cast (show m≤80*Sof m by unfold Sof;omega)) um
    have big : log m ≤ 3*t := by
      have j := log_le_log (by positivity : (0:ℝ)< m) (Nat.cast_le.mpr mr)
      unfold R at j
      rw [Nat.cast_pow,log_pow] at j
      norm_num only [Nat.cast_ofNat] at j
      exact j
    have nl : log n ≤ t := log_le_log (by positivity) (by exact_mod_cast (show n≤q by unfold q;omega))
    have k := pay (R:=R) hn
    change _ ≤ 131/256*log m+129/512*t+_+_ at hD
    linarith only [t0,low,up,hD,er,big,nl,k,small64,Real.log_two_lt_d9]
  have sub : Nat.primesLE R ⊆ Nat.primesLE (64*q) ∪ bank n R := by
    intro p hp
    have pr := Nat.prime_of_mem_primesLE hp
    by_cases h : p ≤ 64*q
    · exact mem_union_left _ (Nat.mem_primesLE.mpr ⟨h,pr⟩)
    have l : n<p := by unfold q at *;omega
    have m : ¬ IsInert n p := fun u =>
      e ⟨p,mem_filter.mpr ⟨mem_filter.mpr ⟨hp,by omega,u⟩,by omega⟩⟩
    unfold IsInert at m
    push Not at m
    obtain ⟨r,hr⟩ := m
    refine mem_union_right _ (mem_filter.mpr ⟨hp,pr,by omega,r,?_,?_⟩)
    · rintro rfl
      have b := (ZMod.natCast_eq_zero_iff n p).mp (by simpa using hr.symm)
      exact (not_le_of_gt l) (Nat.le_of_dvd (by omega) b)
    · simp at hr
      exact eq_neg_iff_add_eq_zero.mp hr
  have z : tp R ≤ tp (64*q)+(∑ p ∈ bank n R, weight p) := by
    unfold tp
    rw [← sum_union_inter]
    exact (sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => W p)).trans
      (le_add_of_nonneg_right (sum_nonneg fun p _ => W p))
  have j := (Primes.lemmaTwoA _ r1).2
  change tp (64*q)<log ((↑(64*q:ℕ)):ℝ)+3/2 at j
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity),show (↑(64:ℕ):ℝ)=2^6 by norm_num, log_pow] at j
  norm_num only [Nat.cast_ofNat] at j
  change tp (64*q)<6*log 2+t+3/2 at j
  linarith [Real.log_two_lt_d9]
end A004432PrimeMass
namespace PowerEight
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

lemma mag_line {v : Vec} {n : ℤ} (hv : N v=n) (a b : ℤ) :
    mag (line v a b)=a^2+n*b^2 := by
  rw [← hv]
  simp only [mag,line,N,dot];ring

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

def cyc (v : Vec) : Vec := ⟨v.y,v.z,v.x⟩

lemma cyc_mag (v : Vec) : N (cyc v)=N v := by simp only [N,dot,cyc];ring
def Lift := ∀ (p : ℕ), 0<p → ∀ A B : ℤ,
    (A : ZMod p)^2+(B : ZMod p)^2+1=0 →
    ∃ r s t u : ℤ, r^2+s^2+t^2+u^2 = (p:ℤ) ∧
      (r : ZMod p)=(A : ZMod p)*s+(B : ZMod p)*t ∧
      (u : ZMod p)=(B : ZMod p)*s-(A : ZMod p)*t

end Fan.Ham

namespace Fan.Ham
open Real


lemma centreClean {n : ℤ} {v : Vec} (hv : N v=n) (hp : 0<n) (hs : Lane.Clean v)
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

  obtain ⟨y,hy⟩ := clean_dvd (n:=n) (a:=a) hs (lt_of_lt_of_eq hp hv.symm)
    ⟨q.x,ex⟩ ⟨q.y,ey⟩ ⟨q.z,ez⟩
  rw [hy,mul_assoc] at ex ey ez
  refine ⟨q.r,y,?_⟩
  change Q.mk q.r q.x q.y q.z=_
  simp only [line,Q.mk.injEq]
  exact ⟨trivial,(mul_left_cancel₀ hp.ne' ex).symm,(mul_left_cancel₀ hp.ne' ey).symm,
    (mul_left_cancel₀ hp.ne' ez).symm⟩

end Fan.Ham
end PowerEight
open Finset
namespace PowerEight.Fan.Ham
namespace Rows

/-- A spinor with prescribed eigenvalue modulo the prime. -/
def Eigen (p : ℕ) (k : ZMod p) (v : Vec) (a : Q) : Prop :=
  let b := mul a (pureQ v)
  (b.r : ZMod p) = -k*a.r ∧ (b.x : ZMod p) = -k*a.x ∧
  (b.y : ZMod p) = -k*a.y ∧ (b.z : ZMod p) = -k*a.z

lemma eigen_poly {F : Type*} [Field F] (x y z A B r s t u k : F)
    (h : -B*x+A*y+z=0) (ha : A*x+B*y=k)
    (hb : A*z-y=k*B) (hc : B*z+x= -k*A)
    (hr : r=A*s+B*t) (hu : u=B*s-A*t) :
    s*x+t*y+u*z= -k*r ∧ r*x-t*z+u*y=k*s ∧
    r*y+s*z-u*x=k*t ∧ r*z-s*y+t*x=k*u := by
  rw [hr,hu]
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination s*hc - t*hb
  · linear_combination s*ha - t*h
  · linear_combination t*ha + s*h
  · linear_combination s*hb + t*hc

lemma eigen_plane {F : Type*} [Field F] (x y z k : F)
    (h : x^2+y^2≠0) (g : k^2+(x^2+y^2+z^2)=0) :
    ∃ A B, A^2+B^2+1=0 ∧ -B*x+A*y+z=0 ∧ A*x+B*y=k ∧ A*z-y=k*B ∧ B*z+x= -k*A := by
  refine ⟨(-y*z+k*x)/(x^2+y^2),(x*z+k*y)/(x^2+y^2),?_,?_,?_,?_,?_⟩
  · field_simp
    linear_combination (x^2+y^2)*g
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    linear_combination -y*g
  · field_simp
    linear_combination x*g

def ToPoint (p : ℕ) (v : Vec) (k : ZMod p) :=
  ∃ (w : Vec) (a : Q), N w=N v ∧ mag a=p ∧ spin a v w ∧ Eigen p k v a

def cycle (a : Q) : Q := ⟨a.r,a.y,a.z,a.x⟩

lemma cycle_point {p : ℕ} {v : Vec} {k : ZMod p} (H : ToPoint p v k) :
    ToPoint p (cyc v) k := by
  obtain ⟨w,a,e,b,g,h⟩ := H
  refine ⟨cyc w,cycle a,by rw [cyc_mag,cyc_mag,e],?_,?_,?_⟩
  · simp only [mag,cycle] at *;linarith
  · simp only [spin,mul,pureQ,cyc,cycle,Q.mk.injEq] at g ⊢
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  · have rot : mul (cycle a) (pureQ (cyc v)) = cycle (mul a (pureQ v)) := by
      simp only [mul,pureQ,cycle,cyc];congr 1; ring
    unfold Eigen at h ⊢
    rw [rot]
    exact ⟨h.1,h.2.2.1,h.2.2.2,h.2.1⟩
lemma turns_eigen {p : ℕ} (hp : 0<p) (r s t u : ℤ)
    (hq : r^2+s^2+t^2+u^2=(p:ℤ)) {v : Vec} (e : Dvd p (turn r s t u v)) :
    ∃ w, N w=N v ∧ spin (bar ⟨r,s,t,u⟩) v w := by
  obtain ⟨w,hw⟩ := Bound.mul_witness e
  have p0 : (p:ℤ)≠0 := by omega
  let a := bar ⟨r,s,t,u⟩
  refine ⟨w,?_,?_⟩
  · have eq : N (turn r s t u v)=(r^2+s^2+t^2+u^2)^2*N v := by
      simp only [turn,N,dot];ring
    rw [hw,hq] at eq
    apply mul_left_cancel₀ (pow_ne_zero 2 p0)
    rw [← eq];simp only [N,dot,sm];ring
  have eq : sizeQ (r^2+s^2+t^2+u^2) (mul a (pureQ v)) =
      mul (pureQ (turn r s t u v)) a := by
    simp only [a,sizeQ,bar,mul,pureQ,turn];congr 1 <;> ring
  rw [hw,hq] at eq
  have e : sizeQ p (mul a (pureQ v))=sizeQ p (mul (pureQ w) a) := by
    rw [eq];simp only [sizeQ,mul,pureQ,sm];congr 1 <;> ring
  simp only [sizeQ,Q.mk.injEq,mul_right_inj' p0] at e
  simp only [spin,mul,Q.mk.injEq]
  exact e

lemma eigen_source (L : Lift) {p : ℕ} (hp : p.Prime) (ho : 2<p)
    (k : ZMod p) (hk : k≠0) {v : Vec} (g : k^2+(N v:ZMod p)=0) :
    ToPoint p v k := by
  let _ : Fact p.Prime := ⟨hp⟩
  have aux (u : Vec) (e : N u=N v) (h : (u.x:ZMod p)^2+(u.y:ZMod p)^2≠0) :
      ToPoint p u k := by
    have eu : k^2+((u.x:ZMod p)^2+(u.y:ZMod p)^2+(u.z:ZMod p)^2)=0 := by
      rw [← e] at g
      simpa [N,dot,sq] using g
    obtain ⟨A,B,a,b,b1,b2,b3⟩ := eigen_plane _ _ _ _ h eu
    have cast (z : ZMod p) : ((z.val:ℤ):ZMod p)=z := by simp
    obtain ⟨r,s,t,f,n,m,o⟩ := L p hp.pos A.val B.val (by rw [cast,cast];exact a)
    rw [cast,cast] at m o
    obtain ⟨w,g1,g2⟩ := turns_eigen hp.pos r s t f n (turn_div u r s t f a b m o)
    refine ⟨w,bar ⟨r,s,t,f⟩,g1,by simpa [mag,bar] using n,g2,?_⟩
    have H := eigen_poly _ _ _ _ _ _ _ _ _ _ b b1 b2 b3 m o
    simp only [Eigen,mul,pureQ,bar]
    push_cast
    refine ⟨?_,?_,?_,?_⟩
    · convert H.1 using 1;ring
    · convert H.2.1 using 1 <;> ring
    · convert H.2.2.1 using 1 <;> ring
    · convert H.2.2.2 using 1 <;> ring
  by_cases a : (v.x:ZMod p)^2+(v.y:ZMod p)^2≠0
  · exact aux v rfl a
  by_cases b : (v.y:ZMod p)^2+(v.z:ZMod p)^2≠0
  · exact cycle_point (cycle_point (aux (cyc v) (cyc_mag _) b))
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
  exact cycle_point (aux (cyc (cyc v)) (by rw [cyc_mag,cyc_mag]) c)

/-- The eight integral units act on the left. -/
def base (i : Fin 4) : Q :=
  if i.val=0 then ⟨1,0,0,0⟩ else if i.val=1 then ⟨0,1,0,0⟩ else
  if i.val=2 then ⟨0,0,1,0⟩ else ⟨0,0,0,1⟩

def unit (i : Fin 4 × Bool) := sizeQ (if i.2 then 1 else -1) (base i.1)
def flipU (i : Fin 4 × Bool) (w : Vec) : Vec :=
  ⟨if i.1.val=0 ∨ i.1.val=1 then w.x else -w.x,
   if i.1.val=0 ∨ i.1.val=2 then w.y else -w.y,
   if i.1.val=0 ∨ i.1.val=3 then w.z else -w.z⟩

lemma unit_good (i : Fin 4 × Bool) (w : Vec) :
    spin (unit i) w (flipU i w) ∧ N (flipU i w)=N w ∧ mag (unit i)=1 := by
  rcases i with ⟨i,j⟩
  fin_cases i <;> cases j <;> norm_num [spin,mul,unit,base,flipU,sizeQ,mag,N,dot,pureQ,Q.mk.injEq]

lemma unit_unique {i j : Fin 4 × Bool} (e : unit i=unit j) : i=j := by
  have chk : ∀ a b : Fin 4 × Bool,
      (unit a).r=(unit b).r → (unit a).x=(unit b).x →
      (unit a).y=(unit b).y → (unit a).z=(unit b).z → a=b := by decide +kernel
  exact chk _ _ (congrArg Q.r e) (congrArg Q.x e) (congrArg Q.y e) (congrArg Q.z e)

lemma eigen_unit {p : ℕ} {k : ZMod p} {v : Vec} {a : Q} (h : Eigen p k v a)
    (i : Q) : Eigen p k v (mul i a) := by
  unfold Eigen
  rw [assoc]
  let b := mul a (pureQ v)
  change (b.r : ZMod p) = -k*a.r ∧ (b.x : ZMod p) = -k*a.x ∧
    (b.y : ZMod p) = -k*a.y ∧ (b.z : ZMod p) = -k*a.z at h
  change ((mul i b).r : ZMod p) = _ ∧ ((mul i b).x : ZMod p) = _ ∧
    ((mul i b).y : ZMod p) = _ ∧ ((mul i b).z : ZMod p) = _
  simp only [mul]
  push_cast
  rw [h.1,h.2.1,h.2.2.1,h.2.2.2]
  exact ⟨by ring,by ring,by ring,by ring⟩

lemma eigen_unique {p : ℕ} (hp : p.Prime) {k l : ZMod p} {v : Vec} {a : Q}
    (m : Squarefree (mag a)) (h : Eigen p k v a) (g : Eigen p l v a) : k=l := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_contra z
  have step {x : ℤ} (e : -k*(x:ZMod p) = -l*x) : (p:ℤ)∣x := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    by_contra hx
    exact z (neg_injective (mul_right_cancel₀ hx e))
  obtain ⟨a1,e1⟩ := step (h.1.symm.trans g.1)
  obtain ⟨a2,e2⟩ := step (h.2.1.symm.trans g.2.1)
  obtain ⟨a3,e3⟩ := step (h.2.2.1.symm.trans g.2.2.1)
  obtain ⟨a4,e4⟩ := step (h.2.2.2.symm.trans g.2.2.2)
  apply (Eleven.iPrime hp).not_unit (m _ ?_)
  refine ⟨a1^2+a2^2+a3^2+a4^2,?_⟩
  unfold mag
  rw [e1,e2,e3,e4]
  ring

lemma cancel_spin (a b c : Q) (h : 0 < mag c) (e : mul a c = mul b c) : a=b := by
  have inv (q : Q) : mul (mul q c) (bar c)=sizeQ (mag c) q := by
    simp only [mul,sizeQ,bar,mag];congr 1 <;> ring
  have u := inv a
  rw [e,inv] at u
  cases a;cases b
  simp only [sizeQ,Q.mk.injEq,mul_right_inj' h.ne'] at u
  symm; simp only [Q.mk.injEq]; exact u

abbrev Label := Bool × Fin 4 × Bool

theorem seed (L : Lift) {v : Vec} {D p : ℕ} (hv : N v=D)
    (sp : A004432PrimeMass.Split D p) :
    ∃ (l : Bool → ZMod p) (W : Bool → Vec) (A : Bool → Q),
      Function.Injective l ∧ ∀ b, N (W b)=N v ∧ mag (A b)=p ∧ spin (A b) v (W b) ∧ Eigen p (l b) v (A b) := by
  obtain ⟨hp,ho0,k,hk,h⟩ := sp
  have ho : 2<p := by omega
  let _ : Fact p.Prime := ⟨hp⟩
  let l : Bool → ZMod p := fun d => if d then k else -k
  have inj : Function.Injective l := by
    have h2 : (2:ZMod p)≠0 := by
      have e := ZMod.natCast_eq_zero_iff 2 p
      exact_mod_cast mt e.mp (Nat.not_dvd_of_pos_of_lt (by decide) ho)
    have g : k≠ -k := fun e => mul_ne_zero h2 hk (by rw [two_mul];exact add_eq_zero_iff_eq_neg.mpr e)
    rintro (_|_) (_|_) e <;> first | rfl | exact (g e).elim | exact (g e.symm).elim
  have pnt (b : Bool) : ToPoint p v (l b) := by
    apply eigen_source L hp ho
    · cases b <;> simpa [l] using hk
    · rw [hv]
      cases b <;> simpa [l] using h
  unfold ToPoint at pnt
  choose W A hs using pnt
  exact ⟨l,W,A,inj,hs⟩

theorem supply (L : Lift) {v : Vec} {D p : ℕ} (hv : N v=D)
    (sp : A004432PrimeMass.Split D p) :
    ∃ (W : Label → Vec) (A : Label → Q), Function.Injective A ∧
    ∀ i, N (W i)=D ∧ mag (A i)=p ∧ spin (A i) v (W i) := by
  have hp := sp.1
  obtain ⟨l,W,A,inj,hs⟩ := seed L hv sp
  let a (i : Label) := mul (unit i.2) (A i.1)
  have eq (i : Label) : mag (a i)=p := by
    have g := factor (bar (unit i.2)) (A i.1)
    rw [show bar (bar (unit i.2))=unit i.2 by simp [bar],
      show mag (bar (unit i.2))=1 by simpa [bar,mag] using (unit_good i.2 v).2.2,
      one_mul,(hs i.1).2.1] at g
    exact g
  refine ⟨fun i => flipU i.2 (W i.1),a,?_,?_⟩
  · rintro ⟨b,i⟩ ⟨c,j⟩ e
    have e1 : b=c := by
      apply inj
      apply eigen_unique hp (a:=a (b,i)) (by rw [eq (b,i)]; exact (Eleven.iPrime hp).squarefree) (eigen_unit (hs b).2.2.2 (unit i))
      rw [e]
      exact eigen_unit (hs c).2.2.2 (unit j)
    subst c
    have e2 : i=j := unit_unique (cancel_spin _ _ (A b)
      (by rw [(hs b).2.1];exact_mod_cast hp.pos) e)
    rw [e2]
  · intro i
    have hU := unit_good i.2 (W i.1)
    exact ⟨hU.2.1.trans ((hs _).1.trans hv),eq i,together hU.1 (hs _).2.2.1⟩

open A004432PrimeMass
lemma prod_sf {p q : ℕ} (a : p.Prime) (b : q.Prime) (h : p≠q) :
    Squarefree ((p:ℤ)*q) := by
  have z := Eleven.iPrime a
  refine squarefree_mul_iff.mpr ⟨z.irreducible.isRelPrime_iff_not_dvd.mpr ?_,
    z.squarefree,(Eleven.iPrime b).squarefree⟩
  exact fun e => h ((Nat.prime_dvd_prime_iff_eq a b).mp (by exact_mod_cast e))

theorem supply2 (L : Lift) {v : Vec} {D p q : ℕ} (hv : N v=D)
    (sp : Split D p) (sq : Split D q) (h : p≠q) :
    ∃ (W : Bool × Label → Vec) (A : Bool × Label → Q), Function.Injective A ∧
    ∀ i, N (W i)=D ∧ mag (A i)=(↑(p*q) : ℤ) ∧ spin (A i) v (W i) := by
  obtain ⟨l,W,A,inj,hs⟩ := seed L hv sq
  choose V B HB using fun i => supply L ((hs i).1.trans hv) sp
  let f (i : Bool × Label) := mul (B i.1 i.2) (A i.1)
  have o (i : Bool × Label) : mag (f i)=(p:ℤ)*q := by
    have g := factor (bar (B i.1 i.2)) (A i.1)
    rw [show bar (bar (B i.1 i.2))=B i.1 i.2 by simp [bar],
      show mag (bar (B i.1 i.2))=p by simpa [bar,mag] using ((HB i.1).2 i.2).2.1,
      (hs i.1).2.1] at g
    exact g
  refine ⟨fun i => V i.1 i.2,f,?_,?_⟩
  · rintro ⟨b,i⟩ ⟨c,j⟩ e
    have u : b=c := by
      apply inj
      apply eigen_unique sq.1 (a:=f (b,i)) (by rw [o]; exact prod_sf sp.1 sq.1 h)
        (eigen_unit (hs b).2.2.2 (B b i))
      rw [e]
      exact eigen_unit (hs c).2.2.2 (B c j)
    subst c
    have t : i=j := (HB b).1 (cancel_spin _ _ (A b)
      (by rw [(hs b).2.1]; exact_mod_cast sq.1.pos) e)
    rw [t]
  · intro i
    have a := (HB i.1).2 i.2
    exact ⟨a.1,by rw [o,Nat.cast_mul],together a.2.2 (hs _).2.2.1⟩


def drift (r b c d : ℤ) (v : Vec) : Vec :=
  ⟨-(c^2+d^2)*v.x+(b*c-r*d)*v.y+(b*d+r*c)*v.z,
   (b*c+r*d)*v.x-(b^2+d^2)*v.y+(c*d-r*b)*v.z,
   (b*d-r*c)*v.x+(c*d+r*b)*v.y-(b^2+c^2)*v.z⟩

def total (v : Vec) := v.x+v.y+v.z
lemma drift_sum (r b c d : ℤ) {v : Vec} (x : v.x%2=1) (y : v.y%2=1) (z : v.z%2=1) :
    2 ∣ total (drift r b c d v) := by
  let u := Vec.mk (v.x/2) (v.y/2) (v.z/2)
  have eq : v=⟨2*u.x+1,2*u.y+1,2*u.z+1⟩ := by
    cases v; simp only [u, Vec.mk.injEq] at *;omega
  refine ⟨total (drift r b c d u)+b*c+b*d+c*d-b^2-c^2-d^2,?_⟩
  conv => lhs; rw [eq]
  simp only [drift,total]
  ring

lemma drift_eq {a : Q} {v w : Vec} (h : spin a v w) :
    sm (mag a) (sub w v)=sm 2 (drift a.r a.x a.y a.z v) := by
  have g := congrArg (fun b => mul b (bar a)) h
  unfold spin at h
  change mul (mul a (pureQ v)) (bar a) = mul (mul (pureQ w) a) (bar a) at g
  simp only [mul,bar,pureQ,Q.mk.injEq] at g
  simp only [sm,sub,mag,drift,Vec.mk.injEq]
  refine ⟨?_,?_,?_⟩
  · linear_combination -g.2.1
  · linear_combination -g.2.2.1
  · linear_combination -g.2.2.2

def congruent (v w : Vec) := w.x%2=v.x%2 ∧ w.y%2=v.y%2 ∧ w.z%2=v.z%2 ∧
    (v.x%2=1 → v.y%2=1 → v.z%2=1 → total w%4=total v%4)

lemma odd_spin {a : Q} {v w : Vec} (h : spin a v w) (o : mag a%2=1) : congruent v w := by
  let u := drift a.r a.x a.y a.z v
  have g : sm (mag a) (sub w v)=sm 2 u := drift_eq h
  simp only [sm,sub,Vec.mk.injEq] at g
  have h1 {x y : ℤ} (e : mag a*x=2*y) : 2 ∣ x := by
    have k : (mag a*x)%2=0 := by rw [e];omega
    rw [Int.mul_emod,o,one_mul] at k
    omega
  have p := h1 g.1
  have q := h1 g.2.1
  have r := h1 g.2.2
  refine ⟨by omega,by omega,by omega,?_⟩
  intro x y z
  have b : 2∣total u := drift_sum _ _ _ _ x y z
  have e : mag a * (total w-total v)=2*total u := by
    unfold total;linear_combination g.1 + g.2.1 + g.2.2
  have k : (mag a * (total w-total v))%4=0 := by rw [e];omega
  rw [Int.mul_emod] at k
  rcases (by omega : mag a%4=1 ∨ mag a%4=3) with t | t <;> rw [t] at k <;> omega

end Rows
end PowerEight.Fan.Ham
open Finset
namespace PowerEight.Fan.Ham
namespace Rows


variable {ι : Type*} {S : Finset ι} {D r : ℕ} {P : ι → ℕ} {X Y : ι → ℤ}

lemma weight_fibres {α β : Type*} [DecidableEq β] (f : α → β) (S : Finset α)
    {B : ℝ} (h : ∀ w ∈ S.image f, ((S.filter (fun v => f v=w)).card:ℝ)≤B) :
    (S.card:ℝ) ≤ (S.image f).card*B := by
  rw [Finset.card_eq_sum_card_image f S,Nat.cast_sum]
  exact (Finset.sum_le_sum h).trans (by rw [Finset.sum_const,nsmul_eq_mul])

def Reg (r : ℕ) := Squarefree (r:ℤ) ∧ (r:ℤ)%2=1 ∧ ¬ (3:ℤ)∣r
noncomputable def loss (D : ℕ) : ℝ := if D%3=0 then 3/2 else 1
lemma loss_ge (D : ℕ) : 1 ≤ loss D := by unfold loss;split <;> norm_num

structure Chart (S : Finset ι) (D r : ℕ) (P : ι → ℕ) (X Y : ι → ℤ) : Prop where
  prime : Reg r
  large : 3<r
  res : D%3≠1
  eqn : ∀ i∈S, X i ^ 2 + D * Y i ^ 2 = (r:ℤ) * P i
  primes : ∀ i∈S, Reg (P i) ∧ 3<P i
  unique : ∀ i∈S, ∀ j∈S, X i=X j → Y i=Y j → i=j
  stride : ∀ i∈S, ∀ j∈S, Y i=Y j → (r:ℤ) ∣ X i-X j

lemma coordinates {w v : Vec} (hv : N v=D) (hd : 0<D) (hs : Lane.Clean v)
    (hm : D%3≠1) {A : ι → Q} (inj : Set.InjOn A S)
    (pv : ∀ i∈S, Reg (P i) ∧ 3<P i ∧ mag (A i) = P i ∧ spin (A i) v w)
    {b : ι} (hb : b∈S) :
    ∃ X Y, Chart S D (P b) P X Y := by
  have hD : (0:ℤ)<D := by omega
  have h (i : ι) : ∃ x y : ℤ, i∈S → mul (bar (A b)) (A i)=line v x y := by
    by_cases l : i∈S
    · obtain ⟨x,y,e⟩ := centreClean hv hD hs (together (back (pv _ hb).2.2.2) (pv _ l).2.2.2)
      exact ⟨x,y,fun _ => e⟩
    · exact ⟨0,0,fun g => (l g).elim⟩
  choose x y hh using h
  have hp := (pv _ hb).1
  have hr := (pv _ hb).2.2.1
  refine ⟨x,y,hp,(pv _ hb).2.1,hm,?_,fun i hi => ⟨(pv _ hi).1,(pv _ hi).2.1⟩,?_,?_⟩
  · intro i hi
    have g := factor (A b) (A i)
    rw [hh i hi,mag_line hv,hr,(pv i hi).2.2.1] at g
    exact g
  · intro i hi j hj e f
    have hq : mul (bar (A b)) (A i)=mul (bar (A b)) (A j) := by
      rw [hh i hi,hh j hj,e,f]
    have e1 := congrArg bar hq
    rw [rev,rev] at e1
    have hmag : 0 < mag (bar (bar (A b))) := by
      simp only [bar,mag,neg_neg]
      unfold mag at hr
      rw [hr]
      have := (pv _ hb).2.1;omega
    have e2 := cancel_spin _ _ _ hmag e1
    apply inj hi hj
    have e3 := congrArg bar e2
    simpa only [bar,neg_neg] using e3
  · intro i hi j hj eq
    let subQ : Q := ⟨(A i).r-(A j).r,(A i).x-(A j).x,(A i).y-(A j).y,(A i).z-(A j).z⟩
    have eq2 : mul (bar (A b)) subQ=line v (x i-x j) 0 := by
      have q := hh i hi
      rw [eq] at q
      have g := hh j hj
      simp only [mul,line,Q.mk.injEq] at g q ⊢
      unfold subQ
      refine ⟨?_,?_,?_,?_⟩ <;> linarith
    have f := factor (A b) subQ
    rw [eq2,mag_line hv,hr] at f
    exact (hp.1.dvd_pow_iff_dvd (by decide : 2≠0)).mp (show (P b:ℤ) ∣ (x i-x j)^2 from ⟨mag subQ,by simpa using f⟩)

lemma Chart.at_zero (c : Chart S D r P X Y) :
    (S.filter (fun i => Y i=0)).card ≤ 2 := by
  let U := S.filter (fun i => Y i=0)
  have bound : U.image X ⊆ ({(r:ℤ), -(r:ℤ)} : Finset ℤ) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,e⟩ := mem_filter.mp hi
    have g := c.eqn i hi
    rw [e,zero_pow (by decide : 2≠0),mul_zero,add_zero] at g
    have a : r=P i := by
      have div {a b : ℕ} (ha : Reg a) (l : 3<a) (eq : X i^2=(a:ℤ)*b) : a∣b := by
        have u : (a:ℤ) ∣ X i := (ha.1.dvd_pow_iff_dvd (by decide : 2≠0)).mp ⟨b,eq⟩
        obtain ⟨w,h⟩ := u
        rw [h,mul_pow,sq (a:ℤ),mul_assoc] at eq
        have e := mul_left_cancel₀ (show (a:ℤ)≠0 by omega) eq
        exact_mod_cast (show (a:ℤ)∣(b:ℤ) from ⟨w^2,e.symm⟩)
      exact Nat.dvd_antisymm (div c.prime c.large g)
        (div (c.primes _ hi).1 (c.primes _ hi).2 (g.trans (mul_comm _ _)))
    rw [← a,← sq] at g
    simpa using sq_eq_sq_iff_eq_or_eq_neg.mp g
  have inj : Set.InjOn X U := by
    intro i hi j hj e
    obtain ⟨hi,a⟩ := mem_filter.mp hi
    obtain ⟨hj,b⟩ := mem_filter.mp hj
    exact c.unique i hi j hj e (a.trans b.symm)
  change U.card ≤ 2
  rw [← card_image_of_injOn inj]
  apply (card_le_card bound).trans
  exact (card_insert_le _ _).trans (by simp)

lemma odd_large {p : ℕ} (hp : p.Prime) (h : 3<p) : (p:ℤ)%2=1 ∧ ¬(3:ℤ)∣p := by
  have h2 := hp.eq_two_or_odd
  have h3 : ¬3∣p := fun u => (show 3≠p by omega)
    ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp u)
  omega

lemma Chart.res3 (c : Chart S D r P X Y) (i : ι) (hi : i∈S) :
    (X i % 3=0 ↔ D%3 ≠ 0 ∧ Y i %3 ≠ 0) := by
  have e : ¬(3:ℤ) ∣ (r:ℤ) * P i := by
    rw [(by decide : Prime (3:ℤ)).dvd_mul]
    exact not_or.mpr ⟨c.prime.2.2,
      (c.primes _ hi).1.2.2⟩
  rw [← c.eqn _ hi,Int.dvd_iff_emod_eq_zero,Int.add_emod,Int.mul_emod] at e
  have := sq_three (X i)
  have := sq_three (Y i)
  have := c.res
  rcases (by omega : (D:ℤ)%3=0 ∨ (D:ℤ)%3=2) with t|t <;> rw [t] at e <;> omega

lemma Chart.res2 (c : Chart S D r P X Y) (i : ι) (hi : i∈S) :
    (X i)%2+(D:ℤ)*Y i^2 ≡ 1 [ZMOD 2] := by
  have e := congrArg (fun x : ℤ => x%2) (c.eqn i hi)
  have u := sq_four (X i)
  have h : ((r:ℤ)*P i)%2=1 := by
    rw [Int.mul_emod,c.prime.2.1,
      (c.primes _ hi).1.2.1]
    decide
  unfold Int.ModEq;omega

lemma Chart.sep (c : Chart S D r P X Y)
    (i : ι) (hi : i∈S) (j : ι) (hj : j∈S) (hij : i≠j)
    (e : Y i=Y j) (z : X i%3=X j%3) : 6*(r:ℤ) ≤ |X i-X j| := by
  have ne : X i-X j≠0 := fun h => hij (c.unique i hi j hj (sub_eq_zero.mp h) e)
  have h1 := c.res2 i hi
  have h2 := c.res2 j hj
  rw [e] at h1
  unfold Int.ModEq at h1 h2
  have h6 : (6:ℤ) ∣ X i-X j := by omega
  have d : 6*(r:ℤ) ∣ X i-X j := by
    have h2 := (show Prime (2:ℤ) by decide).irreducible.isRelPrime_iff_not_dvd.mpr
      (show ¬ (2:ℤ) ∣ r by have := c.prime.2.1;omega)
    have h3 := (show Prime (3:ℤ) by decide).irreducible.isRelPrime_iff_not_dvd.mpr c.prime.2.2
    have h : IsRelPrime (6:ℤ) r := h2.mul_left h3
    exact h.mul_dvd h6 (c.stride i hi j hj e)
  exact Int.le_of_dvd (abs_pos.mpr ne) (by rcases abs_choice (X i-X j) with g|g <;> rw [g]; exact d; exact dvd_neg.mpr d)

open Real
lemma count_line {S : Finset ι} (f : ι → ℝ) (B : ℝ)
    (h : ∀ i ∈ S, |f i|≤B) (sep : ∀ i ∈ S, ∀ j ∈ S, i≠j → 1≤|f i-f j|)
    (hb : 0≤B) : (S.card:ℝ) ≤ 1+2*B := by
  let code := fun i => ⌊f i+B⌋₊
  have nonneg (i : ι) (hi : i ∈ S) : 0≤f i+B := by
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


noncomputable def row (r : ℕ) (U d z : ℝ) := 1 + √(U^2-(d*z)^2)/(3*r)

lemma Chart.single (c : Chart S D r P X Y) {T : ℝ}
    (ub : ∀ i∈S, (P i:ℝ) ≤ T) (U d : ℝ)
    (hu : U^2=r*T) (hd : d^2=D) (y : ℤ) :
    ((S.filter (fun i => Y i=y)).card : ℝ) ≤
    row r U d y + if D%3=0 ∨ (3:ℤ)∣y then row r U d y else 0 := by
  let H := S.filter (fun i => Y i=y)
  let f := fun i => X i % 3
  have rp : (0:ℝ)<r := by exact_mod_cast (show 0<r by have := c.large;omega)
  have b : (H.card:ℝ) ≤ (H.image f).card * row r U d y := by
    apply weight_fibres
    intro k _
    let V := √(U^2-(d*y)^2)
    have aux := (show 1+2*(V/(6*r))=row r U d y by
      unfold row V
      ring)
    rw [← aux]
    apply count_line (fun i => X i/(6*(r:ℝ)))
    · intro i hi
      obtain ⟨hi,_⟩ := mem_filter.mp hi
      obtain ⟨hi,hy⟩ := mem_filter.mp hi
      have e : (X i:ℝ)^2 + D * (y:ℝ)^2 = (r:ℝ) * P i := by
        have eq := c.eqn i hi
        rw [hy] at eq
        exact_mod_cast eq
      rw [abs_div,abs_of_pos (show 0<6*(r:ℝ) by positivity)]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Real.le_sqrt_of_sq_le
      rw [sq_abs,hu,mul_pow,hd]
      linarith [mul_le_mul_of_nonneg_left (ub i hi) rp.le]
    · intro i hi j hj n
      obtain ⟨h1,e1⟩ := mem_filter.mp hi
      obtain ⟨h2,e2⟩ := mem_filter.mp hj
      obtain ⟨hi,y1⟩ := mem_filter.mp h1
      obtain ⟨hj,y2⟩ := mem_filter.mp h2
      have l := c.sep i hi j hj n (y1.trans y2.symm) (e1.trans e2.symm)
      rw [← sub_div,abs_div,abs_of_pos (show 0<6*(r:ℝ) by positivity),
        one_le_div (by positivity)]
      exact_mod_cast l
    · unfold V; positivity
  have h0 : 0 ≤ row r U d y := by unfold row;positivity
  by_cases m : D%3=0 ∨ (3:ℤ)∣y
  · have u : H.image f ⊆ ({1,2} : Finset ℤ) := by
      intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      obtain ⟨hi,e⟩ := mem_filter.mp hi
      simp only [mem_insert,mem_singleton,f]
      have t := c.res3 _ hi
      rw [e] at t
      omega
    have us : ((H.image f).card:ℝ) ≤ 2 := by
      exact_mod_cast (card_le_card u).trans (by decide : ({1,2}:Finset ℤ).card ≤ 2)
    rw [if_pos m,← two_mul]
    exact b.trans (mul_le_mul_of_nonneg_right us h0)
  · have u : H.image f ⊆ ({0} : Finset ℤ) := by
      intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      obtain ⟨hi,e⟩ := mem_filter.mp hi
      exact mem_singleton.mpr ((c.res3 _ hi).mpr (by rw [e];omega))
    have us : ((H.image f).card:ℝ) ≤ 1 := by
      exact_mod_cast (card_le_card u).trans (by decide : ({0}:Finset ℤ).card ≤ 1)
    rw [if_neg m,add_zero]
    exact b.trans (mul_le_of_le_one_left h0 us)

/-- A circumscribed quadratic gives 49/60 in place of the area π/4. -/
lemma arc_telescope {U d : ℝ} (_u : 0<U) (h : 0<d) (a : ℕ) (ha : d*a ≤ U) :
    120*d*U * (∑ j ∈ range a, √(U^2-(d*(j+1:ℝ))^2)) ≤
      123*(d*a)*U^2 - 25*(d*a)^3 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ,mul_add]
    push_cast at ha ⊢
    have h1 : d*a ≤ U := by linarith
    refine (add_le_add (ih h1) (le_refl _)).trans ?_
    let z := d*(a+1:ℝ)
    have zl : 0≤z := by unfold z;positivity
    have hh : 0 ≤ U^2-z^2 := by
      exact sub_nonneg.mpr (pow_le_pow_left₀ zl ha 2)
    have v : 120*U*√(U^2-z^2) ≤ 123*U^2-75*z^2 := by
      nlinarith [Real.sq_sqrt hh,sq_nonneg (5*√(U^2-z^2)-4*U)]
    have b : 0 ≤ d^3*a := by positivity
    have k := mul_le_mul_of_nonneg_left v h.le
    unfold z at k
    linarith only [k,b,show (0:ℝ)≤d^3 by positivity]

lemma arc_sum {U d : ℝ} (u : 0<U) (h : 0<d) (a : ℕ) (ha : d*a ≤ U) :
    (∑ j ∈ range a, √(U^2-(d*(j+1:ℝ))^2)) ≤ 49*U^2/(60*d) := by
  have b := arc_telescope u h a ha
  have p : 123*(d*a)*U^2-25*(d*a)^3 ≤ 98*U^3 := by
    have x : 0 ≤ d*a := by positivity
    have e := sub_nonneg.mpr ha
    have w : 0 ≤ 98*U^2-25*(d*a)*U-25*(d*a)^2 := by
      nlinarith [mul_le_mul_of_nonneg_right ha u.le]
    linarith only [mul_nonneg e w]
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0<2*U by positivity)
  linarith only [b,p]

lemma rows_sum (r : ℕ) {U d : ℝ} (u : 0<U) (h : 0<d) (a : ℕ) (ha : d*a ≤ U) :
    (∑ j ∈ range a, row r U d (j+1:ℝ)) ≤ U/d + 49*U^2/(180*r*d) := by
  simp only [row,Finset.sum_add_distrib,Finset.sum_const,card_range,nsmul_eq_mul,mul_one,
    ← Finset.sum_div]
  apply add_le_add ((le_div_iff₀ h).mpr (by linarith))
  refine (div_le_div_of_nonneg_right (arc_sum u h a ha) (show 0≤3*(r:ℝ) by positivity)).trans ?_
  rw [div_div]
  exact le_of_eq (by ring)

lemma triple_sum (r : ℕ) (U d : ℝ) (a : ℕ) :
    (∑ j ∈ range a, if (3:ℤ) ∣ (j:ℤ)+1 then row r U d (j+1:ℝ) else 0) =
      ∑ j ∈ range (a/3), row r U (3*d) (j+1:ℝ) := by
  rw [← sum_filter]
  refine sum_bij' (fun j _ => j/3) (fun j _ => 3*j+2) ?_ ?_ ?_ ?_ ?_
  · simp only [mem_filter,mem_range];intros;omega
  · simp only [mem_filter,mem_range];intros;omega
  · simp only [mem_filter,mem_range];intros;omega
  · simp only [mem_range];intros;omega
  · intro j h
    simp only [mem_filter,mem_range] at h
    have e : (j:ℝ)+1=3*((↑(j/3):ℝ)+1) := by exact_mod_cast (show j+1=3*(j/3+1) by omega)
    rw [e]
    simp only [row]
    ring_nf

lemma Chart.both (c : Chart S D r P X Y) {T : ℝ}
    (ub : ∀ i∈S, (P i:ℝ) ≤ T) (U d : ℝ)
    (hu : U^2=r*T) (hd : d^2=D) (j : ℕ) :
    (((S.filter (fun i => Y i≠0)).filter (fun i => (Y i).natAbs-1=j)).card : ℝ) ≤
      2*(row r U d (j+1:ℝ) + if D%3=0 ∨ (3:ℤ)∣(j:ℤ)+1 then row r U d (j+1:ℝ) else 0) := by
  classical
  let a := (j:ℤ)+1
  have sub : ((S.filter (fun i => Y i≠0)).filter (fun i => (Y i).natAbs-1=j)) ⊆
      S.filter (fun i => Y i=a) ∪ S.filter (fun i => Y i= -a) := by
    intro i hi
    simp only [mem_filter,mem_union,a] at hi ⊢
    obtain ⟨⟨hi,e⟩,b⟩ := hi
    rcases (show Y i=(j:ℤ)+1 ∨ Y i= -((j:ℤ)+1) by omega) with k|k
    · exact .inl ⟨hi,k⟩
    · exact .inr ⟨hi,k⟩
  have e := card_le_card sub |>.trans (card_union_le _ _)
  have z := c.single ub U d hu hd a
  have w := c.single ub U d hu hd (-a)
  have neg : row r U d (-((a:ℤ):ℝ))=row r U d (a:ℝ) := by simp [row]
  simp only [Int.cast_neg,neg,dvd_neg] at w
  unfold a at z w
  push_cast at z w
  rw [two_mul]
  apply le_trans _ (add_le_add z w)
  exact_mod_cast e

theorem Chart.total (c : Chart S D r P X Y) {T : ℝ} (hT : 0<T)
    (ub : ∀ i∈S, (P i:ℝ) ≤ T) (hD : 0<D) :
    (S.card:ℝ) ≤ 2 + 2*(loss D*(4/3 * √(r*T)/√D + 49/135*T/√D)) := by
  let U := √(r*T)
  let d := √(D:ℝ)
  have rp : 0<r := (show 0<r by have := c.large;omega)
  have u : 0 < U := by unfold U;positivity
  have h : 0 < d := by unfold d;positivity
  have hu : U^2=r*T := Real.sq_sqrt (by positivity)
  have hd : d^2=D := Real.sq_sqrt (by positivity)
  let a := ⌊U/d⌋₊
  have ha : d*a ≤ U := by rw [mul_comm]; exact (le_div_iff₀ h).mp (Nat.floor_le (by positivity))
  let G := S.filter (fun i => Y i≠0)
  have g : Set.MapsTo (fun i => (Y i).natAbs-1) (G:Set ι) (range a : Set ℕ) := by
    intro i hi
    obtain ⟨hi,b⟩ := mem_filter.mp hi
    have e : (X i:ℝ)^2 + D*(Y i:ℝ)^2=(r:ℝ)*P i := by exact_mod_cast c.eqn i hi
    have k : (↑(Y i).natAbs:ℝ) ≤ U/d := by
      rw [le_div_iff₀ h]
      apply le_of_sq_le_sq _ u.le
      have j : ((Y i).natAbs:ℝ) = |(Y i:ℝ)| := by rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
      rw [mul_pow,hd,hu,j,sq_abs]
      linarith [sq_nonneg (X i:ℝ),mul_le_mul_of_nonneg_left (ub i hi) (show (0:ℝ)≤r by positivity)]
    have f : (Y i).natAbs ≤ a := Nat.le_floor k
    exact mem_range.mpr (show (Y i).natAbs-1 < a by omega)
  rw [← card_filter_add_card_filter_not (s:=S) (fun i => Y i=0),Nat.cast_add]
  refine add_le_add (by exact_mod_cast c.at_zero) ?_
  change (G.card:ℝ) ≤ _
  rw [card_eq_sum_card_fiberwise g,Nat.cast_sum]
  apply le_trans (Finset.sum_le_sum (fun j _ => c.both ub U d hu hd j))
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  by_cases m : D%3=0
  · simp only [m,true_or,if_true,loss]
    refine (add_le_add (rows_sum r u h a ha) (rows_sum r u h a ha)).trans ?_
    change _ ≤ 3/2 * (4/3 * U/d + 49/135*T/d)
    rw [hu]
    exact le_of_eq (by field_simp;ring)
  simp only [m,false_or,triple_sum,loss,if_false,one_mul]
  have h3 : 3*d*(a/3:ℕ) ≤ U := by
    have e : (3:ℝ)*(a/3:ℕ) ≤ a := by exact_mod_cast (show 3*(a/3)≤a by omega)
    linarith [mul_le_mul_of_nonneg_left e h.le]
  refine (add_le_add (rows_sum r u h a ha) (rows_sum r u (by positivity : 0<3*d) _ h3)).trans ?_
  change _ ≤ 4/3 * U/d + 49/135*T/d
  rw [hu]
  exact le_of_eq (by field_simp;ring)


end Rows
end PowerEight.Fan.Ham
open Finset
namespace PowerEight.Fan.Ham
namespace Rows

variable {ι : Type*} {S : Finset ι} {D r : ℕ} {P : ι → ℕ} {X Y : ι → ℤ}
open Real

lemma Chart.subset (c : Chart S D r P X Y) {F : Finset ι} (g : F ⊆ S) :
    Chart F D r P X Y where
  prime := c.prime
  large := c.large
  res := c.res
  eqn i e := c.eqn i (g e)
  primes i e := c.primes i (g e)
  unique i h j k := c.unique i (g h) j (g k)
  stride i h j k := c.stride i (g h) j (g k)

open A004432PrimeMass
lemma Chart.linear (c : Chart S D r P X Y) {T : ℝ} (hT : 0<T)
    (ub : ∀ i∈S, (P i:ℝ) ≤ T) (hD : 0<D) (big : 20≤r)
    (b : √(D:ℝ) ≤ r) (m : (r:ℝ)-1 ≤ T) :
    (S.card:ℝ) ≤ (loss D*5*√((r:ℝ)-1)/√D)*√T + (loss D*(91/125)/√D)*T := by
  apply le_trans (c.total hT ub hD)
  have pos : 0<√(D:ℝ) := by positivity
  set a := (r:ℝ)-1
  have j : 20≤(r:ℝ) := by exact_mod_cast big
  have g : 0<a := by unfold a;linarith
  have z : (r:ℝ) ≤ 16/15*a := by unfold a;linarith
  have e : √(r*T) ≤ 16/15*(√a*√T) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity),mul_pow,mul_pow,Real.sq_sqrt g.le,Real.sq_sqrt hT.le]
    nlinarith only [mul_le_mul_of_nonneg_right z hT.le,mul_nonneg g.le hT.le]
  have l : √(D:ℝ) ≤ 16/15*(√a*√T) := by
    apply (b.trans z).trans
    have r := Real.sqrt_le_sqrt m
    nlinarith only [mul_le_mul_of_nonneg_left r (sqrt_nonneg a),Real.sq_sqrt g.le,sq (√a)]
  have d := loss_ge D
  have p : 0≤loss D := by linarith
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right d pos.le, mul_le_mul_of_nonneg_left e p,
    mul_le_mul_of_nonneg_left l p, mul_nonneg p hT.le, pos]

noncomputable def rate (R D : ℕ) := loss D*(91/250*log (R:ℝ)^2+90)/√D

lemma w_arithmetic (a : ℝ) (R D : ℕ) (hs : 0<D) (ha : 0<a) :
    loss D*5*√a/√D*(2*(log a+1)/√a) + (loss D*(91/125)/√D)*(log a+(log (R:ℝ)^2-log a^2)/2) ≤
      rate R D := by
  unfold rate
  have p : 0 < loss D := by linarith [loss_ge D]
  have g := Real.sqrt_pos.mpr ha
  field_simp
  nlinarith [sq_nonneg (91*log a-1341)]

lemma Chart.weigh (c : Chart S D r P X Y) {R : ℕ}
    (lo : ∀ i∈S, r≤P i) (ub : ∀ i∈S, P i≤R)
    (hD : 0<D) (big : 20≤r) (b : √(D:ℝ) ≤ r) (le : r≤R) :
    ∑ i∈S, weight (P i) ≤ rate R D := by
  have l : 0<loss D := by linarith [loss_ge D]
  let a := (r:ℝ)-1
  have e : exp 1 ≤ a := by unfold a;linarith [Real.exp_one_lt_three,show (20:ℝ)≤r by exact_mod_cast big]
  have g : a≤(R:ℝ) := by unfold a;linarith [show (r:ℝ)≤R by exact_mod_cast le]
  have h : 0<a := (exp_pos _).trans_le e
  let B := fun k => ((S.filter (fun i => P i=k)).card:ℝ)
  have count (t : ℝ) (ht : t∈Set.Icc a (R:ℝ)) :
      ∑ k ∈ Icc 0 ⌊t⌋₊, B k ≤ (loss D*5*√a/√D)*√t + (loss D*(91/125)/√D)*t := by
    unfold B
    rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
    apply (c.subset (filter_subset _ _)).linear (h.trans_le ht.1) _ hD big b ht.1
    intro i hi
    have hi' := (mem_Icc.mp (mem_filter.mp hi).2).2
    exact (Nat.cast_le.mpr hi').trans (Nat.floor_le (h.le.trans ht.1))
  have W := A004432Spacing.root_weight B (fun k => Nat.cast_nonneg _) (by positivity : 0 ≤ loss D*5*√a/√D) e g count
  rw [Nat.floor_natCast] at W
  have loc : ∀ i ∈ S, P i∈Ioc ⌊a⌋₊ R := by
    intro i hi
    refine mem_Ioc.mpr ⟨?_,ub _ hi⟩
    have m : (↑⌊a⌋₊:ℝ) < r := (Nat.floor_le h.le).trans_lt (by unfold a;linarith)
    exact lt_of_lt_of_le (by exact_mod_cast m : ⌊a⌋₊ < r) (lo _ hi)
  rw [← sum_fiberwise_of_maps_to loc]
  apply le_trans _ (W.trans (w_arithmetic a _ _ hD h))
  apply sum_le_sum
  intro k _
  have u : ∑ i ∈ S.filter (fun i => P i=k), A004432PrimeMass.weight (P i) =
      ∑ _i ∈ S.filter (fun i => P i=k), A004432PrimeMass.weight k :=
    sum_congr rfl (fun _ l => by rw [(mem_filter.mp l).2])
  rw [u,sum_const,nsmul_eq_mul,mul_comm]
  exact le_rfl



lemma rate_pos (R D : ℕ) : 0≤rate R D := by
  have p : 0 < loss D := by linarith [loss_ge D]
  unfold rate; positivity

lemma weigh_target {v w : Vec} (hv : N v=D) (hd : 400≤D)
    (hs : Lane.Clean v) (hm : D%3≠1) {R : ℕ}
    {A : ι → Q} (inj : Set.InjOn A S)
    (pv : ∀ i∈S, Reg (P i) ∧ mag (A i) = P i ∧ spin (A i) v w)
    (lo : ∀ i∈S, √(D:ℝ) ≤ P i) (ub : ∀ i∈S, P i≤R) :
    ∑ i∈S, weight (P i) ≤ rate R D := by
  have hl (i) (hi : i∈S) : 20≤P i := by
    have b : (20:ℝ) ≤ √(D:ℝ) := by
      apply Real.le_sqrt_of_sq_le;norm_num;exact_mod_cast hd
    exact_mod_cast b.trans (lo _ hi)
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,sum_empty]; exact rate_pos _ _
  obtain ⟨b,hb,m⟩ := S.exists_min_image P h
  have hD : 0<D := by omega
  obtain ⟨X,Y,C⟩ := coordinates hv hD hs hm inj (P:=P)
    (fun i hi => ⟨(pv i hi).1,lt_of_lt_of_le (by decide : 3<20) (hl _ hi),(pv _ hi).2⟩) hb
  exact C.weigh m ub hD (hl _ hb) (lo _ hb) (ub _ hb)
def Pool (v : Vec) (D r k : ℕ) := ∃ S : Finset Q, S.card=k ∧
  ∀ a∈S, mag a=r ∧ ∃ w, N w=D ∧ spin a v w

lemma pool {I : Type} [Fintype I] {v : Vec} {k : ℕ} (hk : (univ : Finset I).card=k)
    (x : ∃ (W : I → Vec) (A : I → Q), Function.Injective A ∧
    ∀ i, N (W i)=D ∧ mag (A i)=r ∧ spin (A i) v (W i)) : Pool v D r k := by
  classical
  obtain ⟨W,A,e,h⟩ := x
  refine ⟨univ.image A,(card_image_of_injective _ e).trans hk,?_⟩
  intro a ha
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  exact ⟨(h i).2.1,W i,(h i).1,(h i).2.2⟩

def Maximal (v : Vec) (D B : ℕ) :=
  ∀ S : Finset Vec, (∀ w∈S, N w=D ∧ congruent v w) → S.card≤B

lemma aggregate {v : Vec} (hv : N v=D) (hd : 400≤D) (hs : Lane.Clean v)
    (hm : D%3≠1) {B R : ℕ} (cap : Maximal v D B)
    {k : ι → ℕ} (inj : Set.InjOn P S)
    (ok : ∀ i∈S, Reg (P i) ∧ √(D:ℝ) ≤ P i ∧ P i ≤ R ∧ Pool v D (P i) (k i)) :
    ∑ i∈S, k i * weight (P i) ≤ B * rate R D := by
  classical
  have haveT (i : ι) : ∃ T : Finset Q, i ∈ S → T.card=k i ∧
      ∀ a∈T, mag a=P i ∧ ∃ w, N w=D ∧ spin a v w := by
    by_cases h : i∈S
    · obtain ⟨T,g⟩ := (ok i h).2.2.2
      exact ⟨T,fun _ => g⟩
    exact ⟨∅,fun e => (h e).elim⟩
  choose T hT using haveT
  let G := S.biUnion T
  let p (a : Q) := (mag a).toNat
  have each (a : Q) (ha : a ∈ G) :
      (Reg (p a) ∧ √(D:ℝ) ≤ p a ∧ p a≤R) ∧ mag a=p a ∧ ∃ w, N w=D ∧ spin a v w := by
    obtain ⟨i,h,l⟩ := mem_biUnion.mp ha
    have j := (hT i h).2 a l
    rw [show p a=P i by unfold p;rw [j.1,Int.toNat_natCast]]
    have g := ok i h
    exact ⟨⟨g.1,g.2.1,g.2.2.1⟩,j⟩
  have haveW (a : Q) : ∃ w, a∈G → N w=D ∧ spin a v w := by
    by_cases h : a∈G
    · obtain ⟨w,l⟩ := (each a h).2.2
      exact ⟨w,fun _ => l⟩
    exact ⟨v,fun e => (h e).elim⟩
  choose w hw using haveW
  have c : (G.image w).card ≤ B := by
    apply cap
    intro b hb
    obtain ⟨a,h,rfl⟩ := mem_image.mp hb
    exact ⟨(hw _ h).1,odd_spin (hw _ h).2 (by rw [(each a h).2.1];exact (each a h).1.1.2.1)⟩
  have b (x) (_hx : x∈G.image w) :
      ∑ a ∈ G.filter (fun a => w a=x), weight (p a) ≤ rate R D := by
    apply weigh_target (w:=x) hv hd hs hm (A:=id) (fun _ _ _ _ e => e)
    · intro a ha
      obtain ⟨h,g⟩ := mem_filter.mp ha
      exact ⟨(each a h).1.1,(each a h).2.1, g ▸ (hw a h).2⟩
    · exact fun a h => (each a (mem_filter.mp h).1).1.2.1
    · exact fun a h => (each a (mem_filter.mp h).1).1.2.2
  have u := Finset.sum_le_sum b
  rw [sum_fiberwise_of_maps_to (fun a (h : a∈G) => mem_image_of_mem w h)
    (fun a => weight (p a)),sum_const,nsmul_eq_mul] at u
  apply le_trans _ (u.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr c) (rate_pos _ _)))
  have dis : (S:Set ι).PairwiseDisjoint T := by
    intro i hi j hj ne
    rw [Function.onFun,disjoint_left]
    intro a e f
    exact ne (inj hi hj (by exact_mod_cast ((hT i hi).2 a e).1.symm.trans ((hT j hj).2 a f).1))
  unfold G
  rw [sum_biUnion dis]
  refine le_of_eq (sum_congr rfl ?_)
  intro i hi
  rw [← (hT i hi).1, ← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun a h => by unfold p;rw [((hT i hi).2 a h).1, Int.toNat_natCast]


lemma reg {p : ℕ} (s : Split D p) : Reg p :=
  ⟨(Eleven.iPrime s.1).squarefree, odd_large s.1 (by have := s.2.1;omega)⟩

lemma packed (L : Lift) {v : Vec} (hv : N v=D) (hd : 400≤D) (hs : Lane.Clean v)
    (hm : D%3≠1) {B R : ℕ} (cap : Maximal v D B)
    (H A : Finset ℕ)
    (h : ∀ p∈H, Split D p ∧ √(D:ℝ) ≤ p ∧ p≤R)
    (g : ∀ q∈A, Split D q ∧ ∀ p∈H, q<p ∧ p*q≤R) :
    16*(∑ p∈H, weight p)+32*(∑ p∈H, ∑ q∈A, weight (p*q)) ≤ B*rate R D := by
  let S := H.disjSum (H ×ˢ A)
  let f : ℕ ⊕ ℕ × ℕ → ℕ := Sum.elim id (fun a => a.1*a.2)
  let k : ℕ ⊕ ℕ × ℕ → ℕ := Sum.elim (fun _ => 16) (fun _ => 32)
  have ne {p r s : ℕ} (a : p∈H) (b : r∈H) (c : s∈A) (e : p=r*s) : False := by
    have u := (h p a).1.1
    have t := (Nat.prime_dvd_prime_iff_eq (h r b).1.1 u).mp (show r∣p by rw [e]; exact dvd_mul_right _ _)
    have l : r<r*s := lt_mul_of_one_lt_right (h r b).1.1.pos (g s c).1.1.one_lt
    omega
  have ij : Set.InjOn f S := by
    rintro (p|⟨p,q⟩) hp (r|⟨r,s⟩) hr e <;>
      simp only [S,mem_coe,inl_mem_disjSum,inr_mem_disjSum,mem_product] at hp hr
    · exact congrArg Sum.inl (show p=r from e)
    · exact (ne hp hr.1 hr.2 e).elim
    · exact (ne hr hp.1 hp.2 e.symm).elim
    · change p*q=r*s at e
      have pr := (h p hp.1).1.1
      have l : s<p := ((g s hr.2).2 p hp.1).1
      have x := (pr.dvd_mul.mp (show p∣r*s by rw [←e];exact dvd_mul_right _ _)).resolve_right
        (Nat.not_dvd_of_pos_of_lt (g s hr.2).1.1.pos l)
      have y := (Nat.prime_dvd_prime_iff_eq pr (h r hr.1).1.1).mp x
      subst r
      rw [mul_left_cancel₀ pr.ne_zero e]
  have ok : ∀ i∈S, Reg (f i) ∧ √(D:ℝ) ≤ f i ∧ f i≤R ∧ Pool v D (f i) (k i) := by
    rintro (p|⟨p,q⟩) hi
    · obtain ⟨a,b,d⟩ := h _ (inl_mem_disjSum.mp hi)
      exact ⟨reg a,b,d,pool (k:=16) (I:=Label) (by decide) (supply L hv a)⟩
    obtain ⟨hp,hq⟩ := mem_product.mp (inr_mem_disjSum.mp hi)
    obtain ⟨a,b,_⟩ := h p hp
    obtain ⟨e,u⟩ := g q hq
    obtain ⟨l,t⟩ := u p hp
    have y := l.ne'
    have w : Reg (p*q) := by
      unfold Reg; rw [Nat.cast_mul]
      refine ⟨prod_sf a.1 e.1 y,?_,?_⟩
      · rw [Int.mul_emod,(reg a).2.1,(reg e).2.1];decide
      · rw [(show Prime (3:ℤ) by decide).dvd_mul]
        exact not_or.mpr ⟨(reg a).2.2,(reg e).2.2⟩
    exact ⟨w,b.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_right p e.1.pos)),t,
      pool (k:=32) (I:=Bool × Label) (by decide) (supply2 L hv a e y)⟩
  have j := aggregate hv hd hs hm cap ij ok
  unfold S at j
  rw [sum_disjSum,sum_product] at j
  simpa only [Finset.mul_sum,k,f,Sum.elim_inl,Sum.elim_inr,id_eq,Nat.cast_ofNat] using j

lemma two_log {m n : ℕ} {t : ℝ} (a : 0< m) (b : 0<n)
    (x : log m≤3*t) (y : 2*log n≤t) :
    7/3 * weight m * weight n ≤ t * weight (m*n) := by
  unfold weight
  have i : 0<(m:ℝ) := by positivity
  have j : 0<(n:ℝ) := by positivity
  rw [Nat.cast_mul,log_mul i.ne' j.ne']
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right x (log_natCast_nonneg n),
    mul_le_mul_of_nonneg_right y (log_natCast_nonneg m)]

lemma upper_log {B R D : ℕ} {t M y : ℝ} (h : M ≤ B*rate R D) (ht : 29≤t)
    (hd : 0<D) (m : log R ≤ y*t)
    (hB : B*loss D*t≤19/5*√D) :
    M*t ≤ 19/5*(91/250*(y*t)^2+90) := by
  have s : 0<√(D:ℝ) := by positivity
  have a : 0<t := by linarith
  have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_natCast_nonneg R) m 2)
    (show (0:ℝ)≤91/250 by norm_num)
  apply (mul_le_mul_of_nonneg_right h a.le).trans
  unfold rate
  have f := mul_le_mul_of_nonneg_right hB
    (show 0≤91/250*log (R:ℝ)^2+90 by positivity)
  rw [← mul_div_assoc,div_mul_eq_mul_div, div_le_iff₀ s]
  nlinarith only [f,mul_le_mul_of_nonneg_right b s.le]

lemma mix {s x z t : ℝ} (h : 29≤t) (m : 177/200*t ≤ s+x) (u : x≤t/2)
    (i : 7/3*s*x≤t*z) (a : 16*s*t≤19/5*(91/250*(3*t)^2+90))
    (b : (16*s+32*z)*t≤19/5*(91/250*(7/2*t)^2+90)) : False := by
  have e : 29^2≤t^2 := by nlinarith
  by_cases l : 40*x≤3*t
  · nlinarith only [e,a,mul_le_mul_of_nonneg_right (show 81/100*t≤ s by linarith) (by linarith : 0≤t)]
  nlinarith only [b,i,e,mul_le_mul_of_nonneg_right m (show 0≤16*t+224/3*x by linarith),
    mul_nonneg (show 0≤40*x-3*t by linarith) (show 0≤t-2*x by linarith)]

open Classical
lemma half_log {L D : ℕ} (hl : 16≤L) (hd : (L:ℝ)≤√D) :
    ∑ p∈bank D L, weight p ≤ log (4*D:ℕ)/2 := by
  have h : Disjoint (bank D L) (Nat.primesLE 16) := by
    rw [disjoint_left]
    intro p hp h
    exact (not_le_of_gt (mem_filter.mp hp).2.2.1) ((Nat.mem_primesLE.mp h).1.trans (by decide))
  have g : bank D L ∪ Nat.primesLE 16 ⊆ Nat.primesLE L := by
    intro p hp
    rcases mem_union.mp hp with b|b
    · exact (mem_filter.mp b).1
    obtain ⟨u,e⟩ := Nat.mem_primesLE.mp b
    exact Nat.mem_primesLE.mpr ⟨u.trans hl,e⟩
  have f := sum_le_sum_of_subset_of_nonneg (f:=weight) g (fun p _ _ => W p)
  rw [sum_union h] at f
  have b : tp L < log L+3/2 := (A004432Det.Primes.lemmaTwoA L (by omega)).2
  have d : (L:ℝ)^2≤((4*D:ℕ):ℝ) := by
    have j := pow_le_pow_left₀ (Nat.cast_nonneg L) hd 2
    rw [sq_sqrt (Nat.cast_nonneg _)] at j
    exact j.trans (Nat.cast_le.mpr (by omega))
  have z := log_le_log (by positivity) d
  rw [log_pow] at z
  push_cast only [Nat.cast_ofNat] at z
  change _+tp 16 ≤ tp L at f
  linarith [small.1]

lemma lower_aux {v : Vec} (hv : N v=D) (hs : Lane.Clean v) (hm : D%3≠1)
    (hd : 10^8≤D) (ht : 29≤log (4*D:ℕ)) {B : ℕ} (cap : Maximal v D B)
    (R L : ℕ) (u : L≤R) (hl : 16≤L) (l : (L:ℝ)≤√(D:ℝ)) (l' : √(D:ℝ)< L+1)
    (y : log R=3*log (4*D:ℕ)) (z : 2*log L≤log (4*D:ℕ))
    (hmass : 177/200*log (4*D:ℕ) ≤ ∑ p∈bank D R, weight p) :
    19/5*√D < B*loss D*log (4*D:ℕ) := by
  by_contra! c
  let t := log (4*D:ℕ)
  let A := bank D L
  let H := bank D R \ A
  have ds : 0<D := by omega
  have sub : A⊆bank D R := by
    intro p hp
    obtain ⟨a,g⟩ := mem_filter.mp hp
    obtain ⟨b,f⟩ := Nat.mem_primesLE.mp a
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨b.trans u,f⟩,g⟩
  have a (q) (hq : q∈A) : Split D q ∧ q≤L := by
    obtain ⟨b,f⟩ := mem_filter.mp hq
    exact ⟨f,(Nat.mem_primesLE.mp b).1⟩
  have h (p) (hp : p∈H) : Split D p ∧ L<p ∧ p≤R := by
    obtain ⟨b,j⟩ := mem_sdiff.mp hp
    obtain ⟨m,o⟩ := mem_filter.mp b
    exact ⟨o,lt_of_not_ge (fun e => j (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨e,o.1⟩,o⟩)),
      (Nat.mem_primesLE.mp m).1⟩
  have g (p) (hp : p∈H) : Split D p ∧ √(D:ℝ) ≤ p ∧ p≤R :=
    ⟨(h p hp).1,l'.le.trans (by exact_mod_cast (h p hp).2.1),(h p hp).2.2⟩
  have Lft : Lift := A004432Congruence.exists_norm_lift
  have f := packed Lft hv (by omega) hs hm cap H ∅ g (by simp)
  simp only [sum_empty,sum_const_zero,mul_zero,add_zero] at f
  have b := packed Lft hv (by omega) hs hm cap H A (R:=R*L)
    (fun p hp => ⟨(g p hp).1,(g p hp).2.1,(g p hp).2.2.trans (Nat.le_mul_of_pos_right _ (by omega))⟩)
    (fun q hq => ⟨(a q hq).1,fun p hp => ⟨lt_of_le_of_lt (a q hq).2 (h p hp).2.1,
      Nat.mul_le_mul (h p hp).2.2 (a q hq).2⟩⟩)
  have w : log (↑(R*L):ℝ)≤7/2*t := by
    have r1 : 0 < (R:ℝ) := Nat.cast_pos.mpr (by omega)
    have l1 : 0 < (L:ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Nat.cast_mul,log_mul r1.ne' l1.ne',y]
    unfold t
    linarith only [z]
  have he := hmass
  rw [← sum_sdiff sub] at he
  refine mix ht he (half_log hl l) ?_ (upper_log f ht ds (le_of_eq y) c)
    (upper_log b ht ds w c)
  conv => lhs; lhs; rw [Finset.mul_sum]
  rw [Finset.sum_mul,Finset.mul_sum]
  apply sum_le_sum
  intro p hp
  rw [Finset.mul_sum,Finset.mul_sum]
  apply sum_le_sum
  intro q hq
  have i := (h p hp).1.1.pos
  have j := (a q hq).1.1.pos
  exact two_log i j ((log_le_log (by positivity) (Nat.cast_le.mpr (h p hp).2.2)).trans y.le)
    (by linarith only [z,log_le_log (by positivity : 0<(q:ℝ)) (Nat.cast_le.mpr (a q hq).2)])


theorem lower {v : Vec} (hv : N v=D) (hs : Lane.Clean v) (hm : D%3≠1)
    (hd : 10^8≤D) (ht : 29≤log (4*D:ℕ)) {B : ℕ} (cap : Maximal v D B) :
    19/5*√D < B*loss D*log (4*D:ℕ) := by
  let L := ⌊√(D:ℝ)⌋₊
  let R := (4*D)^3
  let t := log (4*D:ℕ)
  have hl : 16≤L := Nat.le_floor (Real.le_sqrt_of_sq_le (by norm_num;exact_mod_cast (by omega : 256≤D)))
  have l : (L:ℝ)≤√(D:ℝ) := Nat.floor_le (by positivity)
  have l2 : (L:ℝ)^2≤((4*D:ℕ):ℝ) := by
    have j := pow_le_pow_left₀ (Nat.cast_nonneg L) l 2
    rw [sq_sqrt (Nat.cast_nonneg _)] at j
    exact j.trans (Nat.cast_le.mpr (by omega))
  have u : L ≤ R := by
    have l3 : L^2 ≤ 4*D := Nat.cast_le (α:=ℝ) |>.mp (by rw [Nat.cast_pow];exact l2)
    have j : L ≤ L^2 := Nat.le_pow (by decide)
    have e : 4*D ≤ (4*D)^3 := Nat.le_pow (by decide)
    exact j.trans (l3.trans e)
  have y : log R=3*t := by
    unfold R
    rw [Nat.cast_pow,log_pow];norm_num [t]
  have z : 2*log L≤t := by
    have e := log_le_log (by positivity) l2
    rw [log_pow] at e
    norm_num only [Nat.cast_ofNat] at e
    exact e
  exact lower_aux hv hs hm hd ht cap R L u hl l (Nat.lt_floor_add_one _) y z (mass hd ht)
end Rows
end PowerEight.Fan.Ham

namespace PowerEight.Fan
namespace Beam
open Real Finset
def vc (x y : Vec) : Vec :=
  ⟨x.y*y.z-x.z*y.y,x.z*y.x-x.x*y.z,x.x*y.y-x.y*y.x⟩

def ray (a : Nat → Vec) (i : Nat) := vc (a i) (a (i+1))
lemma da (r v w : Vec) : dot r (add v w) = dot r v+dot r w := by
  simp only [add,dot];ring
lemma ds (r v w : Vec) : dot r (sub v w) = dot r v-dot r w := by
  simp only [sub,dot];ring
lemma dn (r v : Vec) : dot (neg r) v = -dot r v := by simp [neg,sm,dot];ring

structure Hull (n : ℕ) (a : ℕ → Vec) : Prop where
  pos : 0<n
  per : ∀ i, a (i+n)=a i
  inside : ∀ i<n, 0≤dot (a i) (ray a 0)
  right : ∀ i<n, 0<dot (a i) (ray a (i+1))

lemma period {α : Type} {a : ℕ → α} {n : ℕ} (u : 0<n) (e : ∀ i,a (i+n)=a i) (i : ℕ) :
    a i=a (i%n) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases b : i<n
    · rw [Nat.mod_eq_of_lt b]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt b)
    rw [e,Nat.add_mod_right]
    exact ih j (by omega)

variable {n : ℕ} {a : ℕ → Vec} {v : Vec}
lemma Hull.decomp (ha : Hull n a) (hv : ∀ i<n,0<dot (a i) v) :
    ∃ (i : ℕ) (b t d e : ℤ), 0<b ∧ 0<t ∧ 0≤d ∧ 0≤e ∧
      sm b v=add (sm t (ray a 0)) (add (sm d (ray a i)) (sm e (ray a (i+1)))) := by
  have hp := ha.pos
  let r := ray a 0
  have u (i) : 0<dot (a i) (ray a (i+1)) := by
    have h : ∀ j,dot (a (j+n)) (ray a (j+n+1))=dot (a j) (ray a (j+1)) := by
      intro j;unfold ray;rw [ha.per, Nat.add_right_comm j n 1,ha.per,
        Nat.add_right_comm (j+1) n 1,ha.per]
    rw [period (a:=fun j => dot (a j) (ray a (j+1))) hp h i]
    exact ha.right _ (Nat.mod_lt _ hp)
  let S := (range n).filter (fun j => 0<dot (a j) r)
  have hS : S.Nonempty := by
    refine ⟨n-1,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩⟩
    have h := u (n-1)
    rw [Nat.sub_add_cancel hp] at h
    simpa [ray,show a n=a 0 by simpa using ha.per 0,
      show a (n+1)=a 1 by rw [add_comm];exact ha.per 1,r] using h
  obtain ⟨j,hj,hm⟩ := exists_min_image S (fun j => (dot (a j) v:ℚ)/dot (a j) r) hS
  have jp := (mem_filter.mp hj).2
  have jv := hv j (mem_range.mp (mem_filter.mp hj).1)
  let w := sub (sm (dot (a j) r) v) (sm (dot (a j) v) r)
  have hw (i) : 0≤dot (a i) w := by
    rw [period hp ha.per i]
    have hi := Nat.mod_lt i hp
    generalize i%n=k at *
    unfold w;rw [ds,dot_right,dot_right,sub_nonneg]
    rcases (ha.inside k hi).eq_or_lt with e|l
    · unfold r;rw [←e,mul_zero];exact (mul_pos jp (hv k hi)).le
    have h := (div_le_div_iff₀ (by exact_mod_cast jp : (0:ℚ)<dot (a j) r)
      (by exact_mod_cast l : (0:ℚ)<dot (a k) r)).mp (hm k (mem_filter.mpr ⟨mem_range.mpr hi,l⟩))
    rw [mul_comm (dot (a j) r)]
    exact_mod_cast h
  let i := j+n-1
  have m : a (i+1)=a j := by rw [show i+1=j+n by unfold i;omega,ha.per]
  have z : dot (a (i+1)) w=0 := by unfold w;rw [m,ds,dot_right,dot_right,mul_comm];ring
  let B := dot (a i) (ray a (i+1))
  have hB : 0<B := u i
  have h : sm B w = add (sm (dot (a (i+2)) w) (ray a i)) (sm (dot (a i) w) (ray a (i+1))) := by
    change sm (dot (a i) (vc (a (i+1)) (a (i+2)))) w=_
    simp only [ray,vc,sm,add,dot,Vec.mk.injEq] at z ⊢
    refine ⟨?_,?_,?_⟩
    · linear_combination (a (i+2)).y*(a i).z*z - (a (i+2)).z*(a i).y*z
    · linear_combination (a (i+2)).z*(a i).x*z - (a (i+2)).x*(a i).z*z
    · linear_combination (a (i+2)).x*(a i).y*z - (a (i+2)).y*(a i).x*z
  refine ⟨i,_,_,_,_,mul_pos hB jp,mul_pos hB jv,hw (i+2),hw i,?_⟩
  rw [←h]
  simp only [sm,w,sub,add,Vec.mk.injEq,r]
  exact ⟨by ring,by ring,by ring⟩
def mu (p x : Vec) : Vec := ⟨p.x*x.x,p.y*x.y,p.z*x.z⟩
def Q (p x : Vec) := dot (mu p x) x
def Pos (p : Vec) := 0<p.x ∧ 0<p.y ∧ 0<p.z
def alt (p : Vec) : Vec := ⟨p.y*p.z,p.z*p.x,p.x*p.y⟩
def vol (p : Vec) := p.x*p.y*p.z
noncomputable def L (p x : Vec) : ℝ := √(Q p x:ℝ)
def locr (x : Nat) : Nat :=
  Nat.rec (motive:=fun _ => Nat → Nat) (fun _ => 0)
   (fun i f n =>
     let w := 1 <<< i
     let m := n >>> w
     if m=0 then f n else w + f m) 9 x
def up (b : Int) : Int :=
  let n := b.toNat
  let t := Nat.rec (1 <<< ((locr n/2)+1)) (fun _ g => (g+n/g)/2) 8 + 1
  if n<t^2 then ↑t else ↑n+1

def Y : ℤ := 68719476736
def size (p x : Vec) := up (Q p x*Y^2)
def dual (p x : Vec) := up ((Q (alt p) x*Y^2)/vol p)
lemma y0 : 0<Y := by decide
lemma y1 : (0:ℝ)<Y := by exact_mod_cast y0

variable {p : Vec}
lemma qp (h : Pos p) (x) : 0≤Q p x := by
  obtain ⟨a,b,c⟩ := h
  simp only [Q,mu,dot,mul_assoc,←sq]
  positivity

lemma lp (p x) : 0≤L p x := sqrt_nonneg _
lemma ls (h : Pos p) (x) : L p x ^ 2=Q p x := sq_sqrt (by exact_mod_cast qp h x)

lemma lsm (p x : Vec) {u : ℤ} (hu : 0≤u) : L p (sm u x) = u*L p x := by
  have g : Q p (sm u x)=u^2*Q p x := by simp only [Q,dot,mu,sm];ring
  unfold L;rw [g]
  push_cast
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by exact_mod_cast hu)]

lemma cs (h : Pos p) (q x : Vec) :
    vol p * dot q x ^ 2 ≤ Q (alt p) q * Q p x := by
  obtain ⟨a,b,c⟩ := h
  have e : Q (alt p) q * Q p x - vol p * dot q x ^ 2 =
      p.z*(p.y*q.x*x.y-p.x*q.y*x.x)^2+
      p.x*(p.z*q.y*x.z-p.y*q.z*x.y)^2+
      p.y*(p.x*q.z*x.x-p.z*q.x*x.z)^2 := by
    simp only [vol,Q,mu,alt,dot];ring
  rw [←sub_nonneg,e]
  positivity
lemma vp (h : Pos p) : 0<vol p := mul_pos (mul_pos h.1 h.2.1) h.2.2
lemma tri (h : Pos p) (x y : Vec) : L p (add x y) ≤ L p x + L p y := by
  have e : Q (alt p) (mu p x)=vol p * Q p x := by simp only [Q,mu,vol,alt,dot];ring
  have u := cs h (mu p x) y
  rw [e,mul_assoc] at u
  have z := le_of_mul_le_mul_left u (vp h)
  have j : (dot (mu p x) y:ℝ) ≤ L p x * L p y := by
    apply le_of_sq_le_sq _ (mul_nonneg (lp _ _) (lp _ _))
    rw [mul_pow,ls h,ls h]
    exact_mod_cast z
  have r : Q p (add x y)=Q p x+Q p y+2*dot (mu p x) y := by simp only [Q,mu,dot,add];ring
  apply le_of_sq_le_sq _ (add_nonneg (lp _ _) (lp _ _))
  rw [ls h,r,add_sq,ls h,ls h]
  push_cast;linarith

lemma up_sq (b : ℤ) : b < up b ^ 2 := by
  unfold up
  dsimp only
  split
  · rename_i h
    have e := Nat.cast_lt (α:=ℤ) |>.mpr h
    rw [Nat.cast_pow] at e
    exact lt_of_le_of_lt (Int.self_le_toNat b) e
  have e := Int.self_le_toNat b
  nlinarith [sq_nonneg (b.toNat:ℤ)]
lemma up0 (b : ℤ) : 0 < up b := by
  unfold up;dsimp only;split <;> positivity
lemma rootbound (z s : ℤ) (h : 0<s) (e : z*Y^2<s^2) : (Y:ℝ) * √(z:ℝ) ≤ s := by
  rw [mul_comm,←le_div_iff₀ y1, Real.sqrt_le_iff]
  refine ⟨(div_pos (Int.cast_pos.mpr h) y1).le,?_⟩
  rw [div_pow,le_div_iff₀ (pow_pos y1 2)]
  exact_mod_cast e.le
lemma lsize (p x : Vec) : (Y:ℝ)*L p x ≤ size p x :=
  rootbound (Q p x) _ (up0 _) (up_sq _)

lemma dsize (h : Pos p) (q x : Vec) : (Y:ℝ)*dot q x ≤ dual p q*L p x := by
  have v := vp h
  have b : Q (alt p) q*Y^2 ≤ dual p q^2*vol p :=
    (Int.ediv_lt_iff_lt_mul v).mp (up_sq _) |>.le
  have f := mul_le_mul_of_nonneg_right (cs h q x) (sq_nonneg Y)
  have g := mul_le_mul_of_nonneg_right b (qp h x)
  have t : Y^2 * dot q x^2 ≤ dual p q^2 * Q p x := by
    apply le_of_mul_le_mul_left _ v
    linarith only [f,g]
  apply le_of_sq_le_sq _ (mul_nonneg (by exact_mod_cast (up0 _).le) (lp _ _))
  rw [mul_pow,mul_pow,ls h]
  exact_mod_cast t
lemma rr (h : Hull n a) (i) : ray a i=ray a (i%n) := by
  apply period h.pos _ i
  intro j;unfold ray;rw [h.per,Nat.add_right_comm,h.per]

lemma extend (h : Hull n a) (w : ∀ i<n,0<dot (a i) v) (f : Vec → ℝ)
    (a1 : ∀ x y, f (add x y) ≤ f x + f y)
    (a2 : ∀ (t : ℤ), 0≤t → ∀ x, f (sm t x)=t*f x)
    (a3 : ∀ i<n, f (ray a i)≤0) :
    f v≤0 ∧ (f (ray a 0)<0 → f v<0) := by
  obtain ⟨i,b,t,d,e,bp,tp,dp,ep,l⟩ := h.decomp w
  have r (j) : f (ray a j)≤0 := by rw [rr h j];exact a3 _ (Nat.mod_lt _ h.pos)
  have g := (a1 (sm t (ray a 0)) _).trans
    (add_le_add le_rfl (a1 (sm d (ray a i)) (sm e (ray a (i+1)))))
  rw [←l,a2 _ bp.le,a2 _ tp.le,a2 _ dp,a2 _ ep] at g
  have z := g.trans (add_le_of_nonpos_right (add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast dp) (r i))
    (mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast ep) (r (i+1)))))
  have bp' : (0:ℝ)<b := by exact_mod_cast bp
  have tp' : (0:ℝ)<t := by exact_mod_cast tp
  constructor
  · apply le_of_mul_le_mul_left _ bp'
    rw [mul_zero];exact z.trans (mul_nonpos_of_nonneg_of_nonpos tp'.le (r 0))
  · intro l
    apply lt_of_mul_lt_mul_left _ bp'.le
    rw [mul_zero];exact z.trans_lt (mul_neg_of_pos_of_neg tp' l)

lemma strict (h : Hull n a) (w : ∀ i<n,0<dot (a i) v)
    (x : Vec) (g : ∀ i<n,0<dot x (ray a i)) : 0<dot x v := by
  have z := extend h w (fun u => -(dot x u:ℝ))
    (by intro a b;rw [da];push_cast;linarith)
    (by intro t _ a;rw [dot_right];push_cast;ring)
    (fun i b => neg_nonpos.mpr (by exact_mod_cast (g i b).le))
  exact_mod_cast neg_neg_iff_pos.mp (z.2 (neg_neg_iff_pos.mpr (by exact_mod_cast g _ h.pos)))

def side (p c q r : Vec) : ℤ :=
  if dot q r<0 then - ((-dot q r*Y^2)/size p r)
  else dot q r*dual p c / dot c r+1
def high (p c q : Vec) (n : ℕ) (a : ℕ → Vec) : ℤ :=
  let f := fun i => side p c q (ray a i)
  min (dual p q) (Nat.rec (f 0) (fun i z => max z (f i)) n)
lemma top (f : ℕ → ℤ) (n i) (hi : i<n) :
    f i ≤ Nat.rec (f 0) (fun k z => max z (f k)) n := by
  induction n with
  | zero => omega
  | succ n ih =>
    change f i ≤ max (Nat.rec (f 0) (fun k z => max z (f k)) n : ℤ) (f n)
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|l
    · rw [e];exact le_max_right _ _
    exact (ih l).trans (le_max_left _ _)
lemma high_ok (hp : Pos p) (h : Hull n a) (w : ∀ i<n,0<dot (a i) v)
    (c q : Vec) (hc : ∀ i<n, 0<dot c (ray a i)) :
    (Y:ℝ)*dot q v ≤ high p c q n a * L p v := by
  have dc : 0<dual p c := up0 _
  have dc' : (0:ℝ)<dual p c := by exact_mod_cast dc
  let f := fun i => side p c q (ray a i)
  let b : ℤ := Nat.rec (f 0) (fun i z => max z (f i)) n
  suffices (Y:ℝ)*dot q v ≤ Int.cast b*L p v by
    change _≤((min (dual p q) b:ℤ):ℝ)*_
    rcases min_choice (dual p q) b with g|g
    · rw [g];exact dsize hp q v
    rwa [g]
  have u (i) (hi : i<n) : side p c q (ray a i) ≤ b := top f n i hi
  rcases lt_or_ge b 0 with hb|hb
  · have e : (Int.cast b:ℝ)<0 := by exact_mod_cast hb
    apply sub_nonpos.mp
    apply (extend h w (fun r => Y*(dot q r:ℝ)-Int.cast b*L p r) ?_ ?_ ?_).1
    · intro x y
      rw [da]
      push_cast
      linarith only [mul_le_mul_of_nonpos_left (tri hp x y) e.le]
    · intro t ht x
      rw [dot_right,lsm p x ht];push_cast;ring
    intro i hi
    have j := u i hi
    have d := hc i hi
    let r := ray a i
    have r1 : 0<size p r := up0 _
    unfold side at j
    split at j
    · have l : (-b)*size p r ≤ -dot q r * Y^2 :=
        (Int.le_ediv_iff_mul_le r1).mp (neg_le.mp j)
      have g : -(Int.cast b:ℝ)*size p r ≤ -(dot q r:ℝ)*(Y:ℝ)^2 := by exact_mod_cast l
      apply sub_nonpos.mpr
      apply le_of_mul_le_mul_left _ y1
      nlinarith only [g,mul_le_mul_of_nonneg_left (lsize p r) (neg_nonneg.mpr e.le)]
    · have g := Int.ediv_nonneg (mul_nonneg (by omega : 0≤dot q (ray a i)) dc.le) d.le
      omega
  have e : (0:ℝ)≤Int.cast b := by exact_mod_cast hb
  have l : (dot q v:ℝ)*dual p c ≤ (Int.cast b:ℝ)*dot c v := by
    apply sub_nonpos.mp
    apply (extend h w (fun r => (dot q r:ℝ)*dual p c-(Int.cast b:ℝ)*dot c r) ?_ ?_ ?_).1
    · intro x y;rw [da,da];push_cast;linarith
    · intro t _ x;rw [dot_right,dot_right];push_cast;ring
    intro i hi
    apply sub_nonpos.mpr
    have j := u i hi
    norm_cast
    unfold side at j
    split at j
    · exact (mul_nonpos_of_nonpos_of_nonneg (by omega) dc.le).trans (mul_nonneg hb (hc i hi).le)
    exact ((Int.ediv_lt_iff_lt_mul (hc i hi)).mp (by omega)).le
  apply le_of_mul_le_mul_right _ dc'
  linarith only [mul_le_mul_of_nonneg_left l y1.le,mul_le_mul_of_nonneg_left (dsize hp c v) e]


def spanQ (p c q : Vec) (n : ℕ) (a : ℕ → Vec) :=
  high p c q n a+high p c (neg q) n a
lemma one (hp : Pos p) (h : Hull n a) (x y : Vec)
    (wx : ∀ i<n,0<dot (a i) x) (wy : ∀ i<n,0<dot (a i) y)
    (c q : Vec) (hc : ∀ i<n,0<dot c (ray a i))
    (u : Q p x=Q p y) :
    dot q (sub x y)*Y ≤ (spanQ p c q n a:ℝ)*L p x := by
  have z := high_ok hp h wx c q hc
  have b := high_ok hp h wy c (neg q) hc
  rw [dn,show L p y=L p x by unfold L;rw [u]] at b
  rw [spanQ,ds]
  push_cast at *
  linarith only [z,b]

lemma same (hp : Pos p) (h : Hull n a) (x y : Vec)
    (wx : ∀ i<n,0<dot (a i) x) (wy : ∀ i<n,0<dot (a i) y)
    (c q : Vec) (hc : ∀ i<n,0<dot c (ray a i))
    (u : Q p x=Q p y) (M W : ℤ) (hm : 0<M)
    (he : M∣dot q (sub x y))
    (hw : spanQ p c q n a ≤ W)
    (lt : W^2*Q p x < (M*Y)^2) : dot q (sub x y)=0 := by
  have b : |(dot q (sub x y):ℝ)| * Y ≤ (W:ℝ)*L p x := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (by exact_mod_cast hw : (spanQ p c q n a:ℝ)≤W) (lp _ _))
    rcases le_total 0 (dot q (sub x y):ℝ) with g|g
    · rw [abs_of_nonneg g];exact one hp h x y wx wy c q hc u
    rw [abs_of_nonpos g,←Int.cast_neg,show -dot q (sub x y) = dot q (sub y x) by rw [ds,ds];ring]
    rw [show L p x=L p y by unfold L;rw [u]]
    exact one hp h y x wy wx c q hc u.symm
  have e := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) y1.le) b 2
  rw [mul_pow, sq_abs, mul_pow,ls hp] at e
  have d : dot q (sub x y)^2 * Y^2 ≤ W^2*Q p x := by exact_mod_cast e
  by_contra g
  have t : M ≤ |dot q (sub x y)| := Int.le_of_dvd (abs_pos.mpr g) (by rcases abs_choice (dot q (sub x y)) with f|f <;> rw [f] <;> simp [he])
  have z := pow_le_pow_left₀ hm.le t 2
  rw [sq_abs] at z
  rw [mul_pow] at lt
  exact lt.not_ge ((mul_le_mul_of_nonneg_right z (sq_nonneg Y)).trans d)

lemma vector_identity (x y z v : Vec) :
    sm (dot (vc x y) z) v =
    add (sm (dot x v) (vc y z)) (add (sm (dot y v) (vc z x)) (sm (dot z v) (vc x y))) := by
  simp only [sm,vc,dot,add,Vec.mk.injEq]
  exact ⟨by ring,by ring,by ring⟩
lemma eliminate (x y z v : Vec)
    (u : dot x v=0) (w : dot y v=0) (t : dot z v=0)
    (l : dot (vc x y) z≠0) : v=⟨0,0,0⟩ := by
  have g := vector_identity x y z v
  rw [u,w,t] at g
  simp [sm,add,l] at g
  cases v;simp_all

variable {P : ℤ} {k : ℕ}

lemma cancelP (hp : Prime P) {t : ℤ} (ht : ¬P ∣ t) {u : ℤ} (e : P^k ∣ t*u) :
    P^k ∣ u := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    have g : P ∣ u := (hp.dvd_or_dvd ((dvd_pow_self P (Nat.succ_ne_zero _)).trans e)).resolve_left ht
    obtain ⟨w,rfl⟩ := g
    rw [pow_succ',mul_left_comm t] at e
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih ((mul_dvd_mul_iff_left hp.ne_zero).mp e))

lemma dplus {x y : Vec} (f : Dvd P x) (g : Dvd P y) : Dvd P (add x y) :=
  ⟨dvd_add f.1 g.1,dvd_add f.2.1 g.2.1,dvd_add f.2.2 g.2.2⟩
lemma dscale {t : ℤ} (e : P∣t) (x : Vec) : Dvd P (sm t x) :=
  ⟨dvd_mul_of_dvd_left e _,dvd_mul_of_dvd_left e _,dvd_mul_of_dvd_left e _⟩
lemma dc (hp : Prime P) {t : ℤ} (ht : ¬P ∣ t) {x : Vec} (e : Dvd (P^k) (sm t x)) :
    Dvd (P^k) x :=
  ⟨cancelP hp ht e.1,cancelP hp ht e.2.1,cancelP hp ht e.2.2⟩
lemma dd {v : Vec} (q : Vec) (g : Dvd P v) : P∣dot q v :=
  dvd_add (dvd_add (dvd_mul_of_dvd_right g.1 _) (dvd_mul_of_dvd_right g.2.1 _))
    (dvd_mul_of_dvd_right g.2.2 _)

lemma midpoint (hp : Prime P) (x y a b : Vec) (e : ¬P∣Q p (add x y))
    (nz : ¬Dvd P (vc a b)) (hk : 0<k)
    (ax : P^k∣dot a x) (bx : P^k∣dot b x) (ay : P^k∣dot a y) (by' : P^k∣dot b y)
    (u : Q p x=Q p y) : Dvd (P^k) (sub x y) := by
  let r := add x y
  let z := mu p r
  have px : P∣P^k := dvd_pow_self _ hk.ne'
  have g : ¬P∣dot (vc a b) z := by
    intro d
    have j := dscale d r
    rw [vector_identity,show dot z r=Q p r from rfl] at j
    unfold r at j
    rw [da,da] at j
    apply nz
    have s : Dvd P (sm (Q p (add x y)) (vc a b)) := by
      have subd {u w : Vec} (f : Dvd P (add u w)) (g : Dvd P u) : Dvd P w := by
        unfold Dvd add at *
        simp only at *
        exact ⟨by simpa using dvd_sub f.1 g.1,by simpa using dvd_sub f.2.1 g.2.1,
          by simpa using dvd_sub f.2.2 g.2.2⟩
      exact subd (subd j (dscale (px.trans (dvd_add ax ay)) _)) (dscale (px.trans (dvd_add bx by')) _)
    exact ⟨(hp.dvd_or_dvd s.1).resolve_left e,(hp.dvd_or_dvd s.2.1).resolve_left e,
      (hp.dvd_or_dvd s.2.2).resolve_left e⟩
  have j : dot z (sub x y)=0 := by
    have l : dot z (sub x y)=Q p x-Q p y := by simp only [r,z,Q,mu,add,sub,dot];ring
    rw [l,u,sub_self]
  apply dc hp g
  rw [vector_identity,j,ds,ds]
  exact dplus (dscale (dvd_sub ax ay) _) (dplus (dscale (dvd_sub bx by') _) (dscale (dvd_zero _) _))

lemma zm (p x y : Vec) : dot (mu p x) y=dot (mu p y) x := by
  simp only [dot,mu];ring

lemma liftPole (hp : Prime P) (x y a b : Vec) (e : ¬P∣Q p (add x y))
    (ax : P^k∣dot a x) (bx : P^k∣dot b x) (ay : P^k∣dot a y) (by' : P^k∣dot b y)
    (u : Q p x=Q p y) {l : ℕ} (d : Dvd (P^l) (sub x y)) {q : Vec}
    (g : Along (P^k) q (mu p (vc a b))) :
    P^l*P^k∣dot q (sub x y) := by
  obtain ⟨i,j⟩ := g
  obtain ⟨w,hw⟩ := Bound.mul_witness d
  have h : dot (mu p w) (add x y)=0 := by
    have h : dot (mu p (add x y)) (sub x y)=Q p x-Q p y := by
      simp only [Q,mu,dot,add,sub];ring
    rw [hw,dot_right,u,sub_self,zm] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero l hp.ne_zero)
  have v : P^k∣dot (mu p (vc a b)) w := by
    let c := mu p (add x y)
    have l := congrArg (dot (mu p w)) (vector_identity a b c (add x y))
    rw [dot_right,h,mul_zero,show dot c (add x y)=Q p (add x y) from rfl] at l
    simp only [dot_right,da] at l
    apply cancelP hp e
    rw [zm]
    have g := dvd_add (dvd_mul_of_dvd_left (dvd_add ax ay) (dot (mu p w) (vc b c)))
      (dvd_mul_of_dvd_left (dvd_add bx by') (dot (mu p w) (vc c a)))
    rw [show Q p (add x y) * dot (mu p w) (vc a b) =
      -((dot a x+dot a y)*dot (mu p w) (vc b c)+(dot b x+dot b y)*dot (mu p w) (vc c a)) by
        linarith only [l]]
    exact dvd_neg.mpr g
  rw [hw,dot_right]
  apply mul_dvd_mul_left
  have t := dd w j
  rw [show dot w (sub q (sm i (mu p (vc a b))))=dot q w-i*dot (mu p (vc a b)) w by
    simp only [sub,sm,dot];ring] at t
  simpa using dvd_add t (dvd_mul_of_dvd_right v i)
def allN (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec true (fun i z => z && f i) n
lemma all_ok {n : ℕ} {f : ℕ → Bool} (s : allN n f=true) (i) (hi : i<n) : f i=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (allN n f && f n)=true at s
    obtain ⟨a,b⟩ := Bool.and_eq_true _ _|>.mp s
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|l
    · rwa [e]
    exact ih a l

def clearRay (n : ℕ) (a : ℕ → Vec) (c x : Vec) : Bool :=
  allN n (fun i => decide (0<dot c (ray a i) ∧ 0<dot (a i) (ray a (i+1)) ∧ 0≤dot (a i) (ray a 0))) &&
  (allN n (fun i => decide (0<dot x (ray a i))) || allN n (fun i => decide (dot x (ray a i)<0)))

lemma meet (hp : Pos p) (a : ℕ → Vec) (n : ℕ) (hn : 0<n) (per : ∀ i, a (i+n)=a i)
    (x y q r c : Vec) (wx : ∀ i<n,0<dot (a i) x) (wy : ∀ i<n,0<dot (a i) y)
    (u : Q p x=Q p y) (M : ℤ) (hm : 0<M)
    (eq : M∣dot q (sub x y)) (er : M∣dot r (sub x y))
    (g : clearRay n a c (mu p (vc q r))=true)
    (lt : (max (spanQ p c q n a) (spanQ p c r n a))^2*Q p x < (M*Y)^2) :
    x=y := by
  obtain ⟨l,j⟩ := (Bool.and_eq_true _ _).mp g
  have i (t) (ht : t<n) := of_decide_eq_true (all_ok l _ ht)
  have h : Hull n a := ⟨hn,per,fun t ht => (i t ht).2.2,fun t ht => (i t ht).2.1⟩
  have f := same hp h x y wx wy c q (fun t ht => (i t ht).1) u M _ hm eq (le_max_left _ _) lt
  have d := same hp h x y wx wy c r (fun t ht => (i t ht).1) u M _ hm er (le_max_right _ _) lt
  have e : dot (mu p (add x y)) (sub x y)=0 := by
    simp only [dot,mu,sub,add,Q] at u ⊢
    linarith
  have b : dot (vc q r) (mu p (add x y))≠0 := by
    rw [show dot (vc q r) (mu p (add x y))=dot (mu p (vc q r)) (add x y) by simp only [dot,mu];ring]
    have w (i) (hi : i<n) : 0<dot (a i) (add x y) := by rw [da]; exact add_pos (wx i hi) (wy i hi)
    rcases Bool.or_eq_true_iff.mp j with s|s
    · exact (strict h w _ fun t ht => of_decide_eq_true (all_ok s _ ht)).ne'
    have k := strict h w (neg (mu p (vc q r))) (fun t ht => by rw [dn];exact neg_pos.mpr (of_decide_eq_true (all_ok s _ ht)))
    rw [dn] at k
    omega
  have z := eliminate _ _ _ _ f d e b
  cases x;cases y;simp [sub,sub_eq_zero] at z ⊢
  exact z

structure Rule where
  p : ℤ
  wt : Vec
  T : ℕ → Mat
  V : ℕ → Mat
  face : ℕ → ℕ → Vec
  l : Vec
  r : Vec
  off : ℕ

structure Track (α : Type) where
  f : Equiv.Perm α
  s : α → ℕ
  d : α → ℕ
  lt : ∀ i, s i<8
  dig : ∀ i, d i<3

variable {α : Type} {R : Rule}
namespace Track
variable (t : Track α)
def atN (i : α) (n : ℕ) := t.f^[n] i
lemma atS (i n) : t.atN i (n+1)=t.f (t.atN i n) := Function.iterate_succ_apply' _ _ _
lemma atA (i n k) : t.atN i (n+k)=t.atN (t.atN i n) k := by
  unfold atN;rw [add_comm,Function.iterate_add_apply]
lemma atI (n) : Function.Injective (fun i => t.atN i n) := t.f.injective.iterate n
def letter (i : α) (n : ℕ) :=
  t.d (t.atN i n)+4*t.s (t.atN i (n+1))
lemma lb (i n) : t.letter i n<32 := by unfold letter; have := t.lt (t.atN i (n+1));have := t.dig (t.atN i n);omega
lemma letter1 (i n) : t.letter i (n+1)=t.letter (t.f i) n := by
  unfold letter; simp only [atN,Function.iterate_succ_apply]

def word (i : α) (n : ℕ) : ℕ := Nat.rec (4*t.s i) (fun j v => v+32^(j+1)*t.letter i j) n
lemma wordS (i n) : t.word i (n+1) = t.word i n+32^(n+1)*t.letter i n := rfl
lemma small (i n) : t.word i n < 32^(n+1) := by
  induction n with
  | zero => change 4*t.s i < 32;have := t.lt i;omega
  | succ n ih =>
    rw [wordS,pow_succ _ (n+1),add_comm (t.word i n)]
    apply lt_of_lt_of_le (Nat.add_lt_add_left ih _)
    rw [←mul_add_one];exact Nat.mul_le_mul_left _ (t.lb i n)

def col (w j : ℕ) := w/32^j / 4 % 8
def tr (w j : ℕ) := w/32^(j+1)%4
lemma digit (i) {n j} (h : j≤n) :
    t.word i n/32^j %32 = t.word i j/32^j := by
  induction n with
  | zero =>
    obtain rfl : j=0 := by omega
    simp [Nat.mod_eq_of_lt (show t.word i 0<32 from t.small _ _)]
  | succ n ih =>
    rw [t.wordS]
    rcases Nat.eq_or_lt_of_le h with e|l
    · subst j
      rw [t.wordS]
      rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (t.small i n),zero_add,Nat.mod_eq_of_lt (t.lb _ _)]
    rw [show 32^(n+1)=32^j*32^(n+1-j) by rw [←pow_add,Nat.add_sub_of_le l.le],mul_assoc,
        Nat.add_mul_div_left _ _ (by positivity), Nat.add_mod, ih (by omega),
        Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : n+1-j≠0)) _),
        add_zero,Nat.mod_eq_of_lt (by rw [←ih (by omega)];exact Nat.mod_lt _ (by decide))]
lemma get (i) {n j} (h : j<n) : t.word i n/32^(j+1)%32=t.letter i j := by
  rw [t.digit i h, t.wordS,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (t.small i j),zero_add]
lemma tr_word (i) {n j} (h : j<n) : tr (t.word i n) j=t.d (t.atN i j) := by
  unfold tr
  have g := t.get i h
  unfold letter at g
  have := t.dig (t.atN i j)
  omega
lemma col_word (i) {n j} (h : j≤n) : col (t.word i n) j=t.s (t.atN i j) := by
  unfold col
  cases j with
  | zero =>
    have g := t.digit i h
    change _=4*t.s i/32^0 at g
    change _=t.s i
    have := t.lt i
    omega
  | succ j =>
    have g := t.get i h
    unfold letter at g
    have := t.dig (t.atN i j)
    omega
end Track

structure Orbit (R : Rule) (t : Track α) (D : ℤ) where
  v : α → Vec
  inj : Function.Injective v
  norm : ∀ i, Q R.wt (v i)=D
  fw : ∀ i, act (R.T (t.d i)) (v i) = sm R.p (v (t.f i))
  bw : ∀ i, act (R.V (t.d i)) (v (t.f i)) = sm R.p (v i)
  walls : ∀ i j, 0<dot (R.face (t.s i) j) (v i)
  left : ∀ i, R.p^R.off ∣ dot R.l (v i)
  right : ∀ i, R.p ∣ dot R.r (v i)
  prime : Prime R.p
  pos : 0<R.p
  metric : Pos R.wt

open Track
variable {D : ℤ} {t : Track α}
namespace Orbit
variable (o : Orbit R t D)
def x (i : α) (n : ℕ) := o.v (t.atN i n)
lemma xN (i n) : Q R.wt (o.x i n)=D := o.norm _
lemma xS (i n) : act (R.T (t.d (t.atN i n))) (o.x i n) = sm R.p (o.x i (n+1)) := by
  unfold x;rw [atS,o.fw]
lemma xP (i n) : act (R.V (t.d (t.atN i n))) (o.x i (n+1)) = sm R.p (o.x i n) := by
  unfold x;rw [atS,o.bw]
end Orbit


def slide (M : ℕ → Mat) (v : Vec) (k : ℕ) : Vec :=
  Nat.rec v (fun i a => lin a (M i)) k

def forth (R : Rule) (d : ℕ → ℕ) (j : ℕ) :=
  slide (fun i => R.T (d (j-(i+1))))
def prior (R : Rule) (d : ℕ → ℕ) (j : ℕ) :=
  slide (fun i => R.V (d (j+i)))
namespace Orbit
variable (o : Orbit R t D)
lemma front (i) (d : ℕ → ℕ) (j k : ℕ) (le : k≤j)
    (e : ∀ z, j-k≤z → z<j → d z=t.d (t.atN i z)) (a : Vec) :
    dot (forth R d j a k) (o.x i (j-k))=R.p^k*dot a (o.x i j) := by
  induction k with
  | zero => simp [forth,slide]
  | succ k ih =>
    change dot (lin (forth R d j a k) (R.T (d (j-(k+1))))) _=_
    rw [dlin,e _ le_rfl (by omega),o.xS,show j-(k+1)+1=j-k by omega,dot_right,
      ih (by omega) (fun z hz => e z (by omega)),pow_succ',mul_assoc]
lemma rear (i) (d : ℕ → ℕ) (j k : ℕ)
    (e : ∀ z, j≤z → z<j+k → d z=t.d (t.atN i z)) (a : Vec) :
    dot (prior R d j a k) (o.x i (j+k))=R.p^k*dot a (o.x i j) := by
  induction k with
  | zero => simp [prior,slide]
  | succ k ih =>
    change dot (lin (prior R d j a k) (R.V (d (j+k)))) (o.x i (j+k+1))=_
    rw [dlin,e _ (by omega) (by omega),o.xP,dot_right,ih (fun z hz l => e z hz (by omega)),pow_succ',mul_assoc]

end Orbit
def pull (R : Rule) (w m j : ℕ) (a : Vec) : Vec :=
  if m<j then forth R (tr w) j a (j-m) else prior R (tr w) j a (m-j)
def row (R : Rule) (w m z : ℕ) : Vec :=
  pull R w m (z/8) (R.face (col w (z/8)) z)
lemma Orbit.row_pos (o : Orbit R t D) (i n m z) (hm : m≤n) (hz : z/8≤n) :
    0<dot (row R (t.word i n) m z) (o.x i m) := by
  unfold row pull;rw [t.col_word i hz]
  have w := o.walls (t.atN i (z/8)) z
  split
  · have b := o.front i (tr (t.word i n)) (z/8) (z/8-m) (by omega)
      (fun k _ h => t.tr_word i (lt_of_lt_of_le h hz)) (R.face (t.s (t.atN i (z/8))) z)
    rw [show z/8-(z/8-m)=m by omega] at b
    rw [b];exact mul_pos (pow_pos o.pos _) w
  · have b := o.rear i (tr (t.word i n)) (z/8) (m-z/8)
      (fun k _ _ => t.tr_word i (by omega)) (R.face (t.s (t.atN i (z/8))) z)
    rw [show z/8+(m-z/8)=m by omega] at b
    rw [b];exact mul_pos (pow_pos o.pos _) w
def det3 (a b c : Vec) : Int :=
  a.x*(b.y*c.z-b.z*c.y)+a.y*(b.z*c.x-b.x*c.z)+a.z*(b.x*c.y-b.y*c.x)

def conflict (a b c d : Vec) : Bool :=
  decide (0<det3 a b c) && decide (det3 d b c≤0) &&
  decide (det3 a d c≤0) && decide (det3 a b d≤0)

lemma noConflict (v a b c d : Vec) (ha : 0<dot a v) (hb : 0<dot b v)
    (hc : 0<dot c v) (hd : 0<dot d v) : conflict a b c d≠true := by
  simp only [ne_eq,conflict,Bool.and_eq_true,decide_eq_true_eq]
  rintro ⟨⟨⟨l,u⟩,r⟩,s⟩
  have w : det3 a b c * dot d v=det3 d b c * dot a v + det3 a d c * dot b v + det3 a b d * dot c v := by
    simp only [det3,dot];ring
  have g := mul_pos l hd
  rw [w] at g
  exact g.not_ge (add_nonpos (add_nonpos (mul_nonpos_of_nonpos_of_nonneg u ha.le)
    (mul_nonpos_of_nonpos_of_nonneg r hb.le)) (mul_nonpos_of_nonpos_of_nonneg s hc.le))

def banned (R : Rule) (ban : ℕ → ℕ) (n w : ℕ) : Bool :=
  let x := ban (32^(n+1)+w)
  let f := fun i => row R w 0 (i%(8*(n+1)))
  conflict (f (x%8)) (f (x/64%128)) (f (x/8192%128)) (f (n*8+x/8%8))

lemma Orbit.never (o : Orbit R t D) (ban : ℕ → ℕ) (n i) : banned R ban n (t.word i n)≠true := by
  have e (j : ℕ) := o.row_pos i n 0 (j%(8*(n+1))) (Nat.zero_le n)
    (by have := Nat.mod_lt j (show 0<8*(n+1) by omega);omega)
  exact noConflict _ _ _ _ _ (e _) (e _) (e _) (e _)
structure Machine where
  loc : Nat → Nat
  dest : Nat → Nat
def Machine.parts (g : Machine) (i : Nat) : Nat :=
   ((g.loc (i%1997) >>> (15*(i%1997%64)))%32768)
def Machine.val (g : Machine) (i : Nat) : Nat :=
  ((g.dest i >>> (17*(i%64)))%131072)
def normval (c : Nat → Nat) (i : Nat) : Nat := Nat.casesOn i (c 0) (fun j => c j.succ)
def Machine.qty (g : Machine) (k : Nat) : Nat → Nat :=
  Nat.rec (fun _ => 1) (fun _ c i =>
    let e := g.parts i
    Nat.rec 0 (fun j z => z + normval c ((g.val (e/8+j))/64)) (e%8)) k
def Machine.test (g : Machine) (n k : Nat) : Bool :=
  Nat.rec true (fun i z => z && decide (3*g.qty (k+1) i ≤ 5*g.qty k i)) n
def flipC : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 7 | 5 => 6 | 6 => 5 | _ => 4
def flipD : Nat → Nat
  | 0 => 0 | 1 => 2 | _ => 1
def root : Nat → Nat
  | 0 => 0 | 1 => 2 | 2 => 42 | 3 => 43 | 4 => 44 | 5 => 46 | 6 => 47 | _ => 45
def Machine.len (g : Machine) (q : Nat) : Nat :=
  if q = 8193 then 24 else g.parts (q/2)%8
def Machine.arc (g : Machine) (q j : Nat) : Nat :=
  if q = 8193 then 32*root (j/3)+4*(j/3)+j%3 else
  let x := g.val (g.parts (q/2)/8+j)
  if q%2=0 then x else
    32*(x/64*2+(if x/32<42 then x/32%2 else 1-x/32%2))+4*flipC (x/4%8)+flipD (x%4)
def Machine.next (g : Machine) (q l : Nat) : Nat :=
  Nat.rec 8192 (fun j s =>
    let e := g.arc q j
    if e%32=l then e/32 else s) (g.len q)
def Machine.audit (g : Machine) (R : Rule) (ban : Nat → Nat) (fuel : Nat) : Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (fun _ _ a b => decide (a=b)) (fun _ go n w a b =>
    decide (a=b) || allN (g.len b) fun i =>
      let e := g.arc b i
      let y := w + 32^(n+1)*(e%32)
      let q := g.next a (e%32)
      if q = 8192 then banned R ban (n+1) y else go (n+1) y q (e/32)) fuel

namespace Machine
variable (g : Machine)
def takeTo (i : α) (t : Track α) (n : ℕ) : ℕ :=
  Nat.rec (root (t.s i)) (fun j a => g.next a (t.letter i j)) n
def Reach (q l b : ℕ) := ∃ j<g.len q, g.arc q j%32=l ∧ g.arc q j/32=b
lemma reachable (q l) (h : g.next q l≠8192) : g.Reach q l (g.next q l) := by
  unfold next at *
  unfold Reach
  generalize g.len q=n at *
  induction n with
  | zero => exact False.elim (h rfl)
  | succ n ih =>
    simp only [Nat.rec_add_one] at h ⊢
    split at h <;> rename_i w <;> simp only [w,if_true,if_false]
    · exact ⟨n,by omega,w,rfl⟩
    obtain ⟨i,hi,e⟩ := ih h
    exact ⟨i,by omega,e⟩
lemma initiate (i : α) (t : Track α) :
    g.Reach 8193 (t.letter i 0) (root (t.s (t.f i))) := by
  let a := t.s (t.f i)
  have u : a<8 := t.lt _
  have d := t.dig i
  refine ⟨3*a+t.d i, by change _<24;omega,?_⟩
  change (32*root ((3*a+t.d i)/3)+4*((3*a+t.d i)/3)+(3*a+t.d i)%3)%32=t.d i+4*a ∧
    (32*root ((3*a+t.d i)/3)+4*((3*a+t.d i)/3)+(3*a+t.d i)%3)/32=root a
  rw [show (3*a+t.d i)/3=a by omega]
  omega
def Suff (i : α) (t : Track α) (n : ℕ) := if n=0 then 8193 else g.takeTo (t.f i) t (n-1)
def Covers (R : Rule) (t : Track α) (g : Machine) : Prop :=
  ∃ ban k, ∀ i, g.audit R ban k 0 (4*t.s i) (root (t.s i)) 8193=true
lemma root_lt (i) : root i<4096 := by
  rcases i with _|_|_|_|_|_|_|i <;> simp [root]
variable {g}
lemma covered (o : Orbit R t D) (c : g.Covers R t) (i n) : g.takeTo i t n≠8192 := by
  obtain ⟨ban,k,start⟩ := c
  suffices ∀ n i, g.takeTo i t n≠8192 ∧ ∃ j, g.audit R ban j n (t.word i n)
      (g.takeTo i t n) (g.Suff i t n)=true from (this n i).1
  intro n
  induction n with
  | zero =>
    intro i
    exact ⟨by change root _≠8192;have := root_lt (t.s i);omega,k,start i⟩
  | succ n ih =>
    intro i
    obtain ⟨u,j,h⟩ := ih i
    let a := g.takeTo i t n
    let b := g.Suff i t n
    let l := t.letter i n
    let y := g.takeTo (t.f i) t n
    have arc : g.Reach b l y ∧ (a=b → g.next a l=y) := by
      cases n with
      | zero =>
        refine ⟨g.initiate i t,?_⟩
        intro e
        change root (t.s i)=8193 at e
        have := root_lt (t.s i);omega
      | succ n =>
        dsimp [b,Suff,l]
        rw [letter1]
        exact ⟨g.reachable _ _ (ih (t.f i)).1,fun h => by rw [h];rfl⟩
    change g.next a l≠8192 ∧ ∃ r, g.audit R ban r (n+1) (t.word i (n+1)) (g.next a l) y=true
    by_cases e : a=b
    · rw [arc.2 e]
      exact ⟨(ih (t.f i)).1,0,decide_eq_true rfl⟩
    change g.audit R ban j n (t.word i n) a b=true at h
    cases j with
    | zero => exact (e (of_decide_eq_true h)).elim
    | succ j =>
      obtain ⟨z,zl,f,r⟩ := arc.1
      simp only [audit,Nat.rec_add_one,e,decide_false,Bool.false_or] at h
      have v := all_ok h z zl
      change (if g.next a (g.arc b z%32)=8192 then
        banned R ban (n+1) (t.word i n+32^(n+1)*(g.arc b z%32))
        else g.audit R ban j (n+1) (t.word i n+32^(n+1)*(g.arc b z%32)) (g.next a (g.arc b z%32)) (g.arc b z/32))=true at v
      rw [f,r] at v
      split at v
      · exact (o.never ban (n+1) i v).elim
      exact ⟨by assumption,j,v⟩
end Machine

lemma alloc (S : Finset α) (n : ℕ) (P : α → ℕ → Prop) (f : α → ℕ) (c : ℕ → ℕ)
    (h : ∀ i∈S,∃ j<n,P i j)
    (u : ∀ j<n, ∀ T : Finset α, T⊆S → (∀ i∈T, P i j) → ∑ i ∈ T, f i ≤ c j) :
    ∑ i ∈ S,f i ≤ ∑ j ∈ range n,c j := by
  classical
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ range n, if P i j then f i else 0 := by
      apply sum_le_sum;intro i hi
      obtain ⟨j,hj,hp⟩ := h i hi
      exact le_trans (le_of_eq (if_pos hp).symm) (single_le_sum (f:=fun j => if P i j then f i else 0)
        (fun _ _ => Nat.zero_le _) (mem_range.mpr hj))
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum;intro j hj;rw [←sum_filter]
      exact u _ (mem_range.mp hj) _ (filter_subset _ _) (fun _ i => (mem_filter.mp i).2)

lemma nv (f : ℕ → ℕ) (i) : normval f i=f i := by cases i <;> rfl
lemma rsum (f : ℕ → ℕ) (n : ℕ) :
    Nat.rec 0 (fun j (v : ℕ) => v+f j) n=∑ j∈range n,f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,←ih]

namespace Machine
variable {g : Machine}
lemma flipSize (j) : flipC j<8 ∧ flipD j<4 := by
  rcases j with _|_|_|_|_|_|_|j <;> simp [flipC,flipD]
lemma orient {q : ℕ} (hq : q<4096) (i : ℕ) :
    g.arc q i/32/2=g.val (g.parts (q/2)/8+i)/64 := by
  unfold arc;rw [if_neg (by omega)]
  dsimp only
  split
  · omega
  generalize g.val _=x
  have := (flipSize (x/4%8)).1
  have := (flipSize (x%4)).2
  split <;> omega

lemma arcBound {q : ℕ} (hq : q<4096) (i : ℕ) : g.arc q i/32<4096 := by
  have l := orient (g:=g) hq i
  unfold val at l
  omega
lemma qtySucc (g : Machine) (q k) : g.qty (k+1) q =
    ∑ i∈range (g.parts q%8),g.qty k (g.val (g.parts q/8+i)/64) := by
  change (Nat.rec 0 (fun j (v : ℕ) => v + normval (g.qty k) (g.val (g.parts q/8+j)/64)) (g.parts q%8) : ℕ) = _
  simp_rw [nv]
  exact rsum _ _
lemma qtyArc {q : ℕ} (hq : q<4096) (g : Machine) (k) : g.qty (k+1) (q/2) =
    ∑ j∈range (g.len q),g.qty k (g.arc q j/32/2) := by
  simp only [qtySucc,len,if_neg (show q≠8193 by omega),orient hq]

variable (o : Orbit R t D) (c : g.Covers R t)
include o c
lemma boundState (i n) : g.takeTo i t n<4096 := by
  induction n with
  | zero => exact root_lt _
  | succ n ih =>
    obtain ⟨j,_,_,u⟩ := g.reachable (g.takeTo i t n) (t.letter i n) (covered o c i (n+1))
    exact lt_of_eq_of_lt u.symm (arcBound ih _)
lemma branch (i n) : ∃ j<g.len (g.takeTo i t n),
    g.arc (g.takeTo i t n) j%32=t.letter i n ∧
    g.arc (g.takeTo i t n) j/32=g.takeTo i t (n+1) :=
  g.reachable _ _ (covered o c i (n+1))
lemma qtyBound (S : Finset α) (b : α → α) (n w q k M : ℕ)
    (h : ∀ i∈S,t.word (b i) n=w ∧ g.takeTo (b i) t n=q)
    (u : ∀ T : Finset α,T⊆S → ∀ y,(∀ i∈T,t.word (b i) (n+k)=y) → T.card ≤ M) :
    S.card ≤ g.qty k (q/2)*M := by
  induction k generalizing S n w q with
  | zero => exact (u S (Subset.refl _) w (fun i a => (h i a).1)).trans (by change M≤1*M;simp)
  | succ k ih =>
    obtain hs|hs := S.eq_empty_or_nonempty
    · simp [hs]
    obtain ⟨i,hi⟩ := hs
    have hq := (h i hi).2 ▸ boundState o c (b i) n
    rw [qtyArc hq,sum_mul,show S.card = ∑ _i∈S,(1:ℕ) by simp]
    apply alloc S (g.len q) (fun i j => g.arc q j%32=t.letter (b i) n ∧
      g.arc q j/32=g.takeTo (b i) t (n+1))
    · intro i hi
      rw [←(h i hi).2]; exact branch o c _ _
    intro j hj T ht g'
    simp only [sum_const,smul_eq_mul,mul_one]
    apply ih T (n+1) (w+32^(n+1)*(g.arc q j%32))
    · intro i hi
      rw [wordS,(h i (ht hi)).1,(g' i hi).1,(g' i hi).2]
      exact ⟨rfl,rfl⟩
    intro U hu
    rw [show n+1+k=n+(k+1) by omega];exact u U (hu.trans ht)

end Machine

structure Speed where
  a : ℕ
  b : ℕ
  cut : ℕ
  pos : 0<a
  good : 0<b

namespace Machine
def steady (g : Machine) (s : Speed) : Bool :=
  allN 2048 (fun i => decide (s.b*g.qty (s.cut+1) i ≤ s.a*g.qty s.cut i))

def safe (g : Machine) (s : Speed) (q j : ℕ) : ℕ → ℕ :=
  Nat.rec (fun n => 128*g.qty n q)
    (fun _ f n => max (128*g.qty n q) ((s.b*f (n+1)+(s.a-1))/s.a)) j

def quote (g : Machine) (s : Speed) (q n : ℕ) (e : Bool) :=
  g.safe s q (if e then s.cut-n else 0) n
variable {g : Machine} {s : Speed}
lemma stabilizes (st : g.steady s=true) (k : ℕ) (hk : s.cut≤k) (q : ℕ) (hq : q<2048) :
    s.b*g.qty (k+1) q ≤ s.a*g.qty k q := by
  induction k, hk using Nat.le_induction generalizing q with
  | base => exact of_decide_eq_true (all_ok st q hq)
  | succ n _ ih =>
    rw [qtySucc g q (n+1),qtySucc g q n,mul_sum,mul_sum]
    apply sum_le_sum
    intro i _
    exact ih _ (by unfold val;omega)

lemma ge (g : Machine) (s : Speed) (q n j : ℕ) : 128*g.qty n q ≤ g.safe s q j n := by
  cases j with
  | zero => exact le_rfl
  | succ j => exact le_max_left _ _

lemma growing (st : g.steady s=true) (q : ℕ) (hq : q<2048) (n) :
    s.b*g.quote s q (n+1) true ≤ s.a*g.quote s q n true := by
  by_cases b : n<s.cut
  · simp only [quote,if_true]
    rw [show s.cut-n=s.cut-(n+1)+1 by omega]
    let x := s.b*g.safe s q (s.cut-(n+1)) (n+1)
    change x ≤ s.a * max _ ((x+(s.a-1))/s.a)
    apply le_trans _ (Nat.mul_le_mul_left _ (le_max_right _ _))
    have h := Nat.mod_add_div (x+(s.a-1)) s.a
    have l := Nat.mod_lt (x+(s.a-1)) s.pos
    omega
  simp only [quote,if_true,show s.cut-(n+1)=0 by omega,show s.cut-n=0 by omega]
  change s.b * (128*g.qty (n+1) q) ≤ s.a * (128*g.qty n q)
  rw [mul_left_comm,mul_left_comm s.a]
  exact Nat.mul_le_mul_left _ (stabilizes st n (by omega) q hq)

lemma quote_ok (st : g.steady s=true) (q : ℕ) (hq : q<2048) (n k : ℕ) (e : Bool) (h : k=0 ∨ e=true) :
    s.b^k*(128*g.qty (n+k) q) ≤ s.a^k*g.quote s q n e := by
  induction k generalizing n with
  | zero => simp only [pow_zero,one_mul,add_zero];exact ge _ _ _ _ _
  | succ k ih =>
    obtain rfl := h.resolve_left (by omega)
    rw [show n+(k+1)=n+1+k by omega,pow_succ',mul_assoc,pow_succ,mul_assoc]
    apply le_trans (Nat.mul_le_mul_left _ (ih (n+1) (Or.inr rfl)))
    rw [mul_left_comm s.b]
    exact Nat.mul_le_mul_left _ (growing st q hq n)
end Machine
def revC (c : ℕ) := if c<4 then c else c ^^^ 1
structure Scheme where
  both : Bool
  h : ℕ
  pot : ℕ → ℕ
def Scheme.mu (s : Scheme) (d : ℕ) := if s.both then flipD d else d
structure Quad where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
def start (c : ℕ) : Quad := ⟨4*c,4*flipC c,4*revC c,4*revC (flipC c)⟩
def Quad.push (s : Quad) (z : Scheme) (p e : ℕ) : Quad :=
  let c := e/4
  let d := e%4
  ⟨s.a+p*e,s.b+p*(4*flipC c+z.mu d),4*revC c+32*(s.c+d),
   4*revC (flipC c)+32*(s.d+z.mu d)⟩
namespace Quad
def lead (s : Quad) := min s.a (min s.b (min s.c s.d))
def pair (z : Scheme) (f g : ℕ) := 
  if f=g then 32 else if f<g then z.pot f%64 else 64-z.pot g%64
def rate (s : Quad) (z : Scheme) := pair z (min s.a s.b) (min s.c s.d)
def drop1 (w : ℕ) := w/128*4
def first (s : Quad) (z : Scheme) : Quad :=
  ⟨s.a%32^(z.h+1),s.b%32^(z.h+1),drop1 s.c,drop1 s.d⟩
def last (s : Quad) (z : Scheme) : Quad :=
  ⟨drop1 s.a,drop1 s.b,s.c%32^(z.h+1),s.d%32^(z.h+1)⟩
def toll (s : Quad) (z : Scheme) := 2+(s.last z).rate z-(s.first z).rate z
def mult (s : Quad) :=
  if s.a=s.b ∧ s.a=s.c ∧ s.a=s.d then 1 else
  if s.a=s.b ∨ s.a=s.c ∨ s.a=s.d then 2 else 4
def pay (s : Quad) (z : Scheme) := if s.a=s.lead then s.toll z*s.mult else 0
def flip (s : Quad) : Quad := ⟨s.b,s.a,s.d,s.c⟩
def rev (s : Quad) : Quad := ⟨s.c,s.d,s.a,s.b⟩
lemma fRate (s : Quad) (z : Scheme) : s.flip.rate z=s.rate z := by
  simp only [flip,rate,min_comm s.b s.a,min_comm s.d s.c]
lemma rRate (s : Quad) (z : Scheme) : s.rev.rate z+s.rate z=64 := by
  have r (a b) : pair z a b + pair z b a = 64 := by
    unfold pair;split_ifs <;> omega
  exact r _ _
lemma fToll (s : Quad) (z : Scheme) : s.flip.toll z=s.toll z := by
  change 2+(s.last z).flip.rate z-(s.first z).flip.rate z=_
  rw [fRate,fRate];rfl
lemma rToll (s : Quad) (z : Scheme) : s.rev.toll z=s.toll z := by
  change 2+(s.first z).rev.rate z-(s.last z).rev.rate z=_
  unfold toll
  have := rRate (s.first z) z
  have := rRate (s.last z) z
  omega
def weight (s : Quad) := if s.a=s.lead then s.mult else 0
lemma wt (s : Quad) (e : s.a=s.lead) :
    4 ≤ s.weight+s.flip.weight+s.rev.weight+s.rev.flip.weight := by
  have b (v : Quad) (h : v.a=v.lead) (t : ¬(v.a=v.b ∧ v.a=v.c ∧ v.a=v.d)) : 2≤v.weight := by
    unfold weight mult;rw [if_pos h,if_neg t];split <;> decide
  by_cases h : s.a=s.b ∧ s.a=s.c ∧ s.a=s.d
  · simp [weight,mult,flip,rev,lead,←h.1,←h.2.1,←h.2.2]
  have f := b s e h
  by_cases u : s.a=s.b
  · have := b s.flip (by simp only [flip,lead] at *;omega) (by simp only [flip];omega)
    omega
  by_cases v : s.a=s.c
  · have := b s.rev (by simp only [rev,lead] at *;omega) (by simp only [rev];omega)
    omega
  by_cases w : s.a=s.d
  · have := b s.rev.flip (by simp only [rev,flip,lead] at *;omega) (by simp only [rev,flip];omega)
    omega
  have r : s.weight=4 := by unfold weight;rw [if_pos e];simp [mult,u,v,w]
  omega
lemma splitPay (s : Quad) (z : Scheme) : s.pay z=s.toll z*s.weight := by
  unfold pay weight;split <;> simp
lemma wtAll (s : Quad) (z : Scheme) :
    4*s.toll z ≤ s.pay z+s.flip.pay z+s.rev.pay z+s.rev.flip.pay z := by
  simp only [splitPay,fToll,rToll]
  rw [←mul_add,←mul_add,←mul_add,mul_comm 4]
  apply Nat.mul_le_mul_left
  have u : s.a=s.lead ∨ s.b=s.flip.lead ∨ s.c=s.rev.lead ∨ s.d=s.rev.flip.lead := by
    simp only [flip,rev,lead];omega
  rcases u with h|h|h|h
  · exact wt s h
  · have v := wt s.flip h
    change 4 ≤ s.flip.weight+s.weight+s.rev.flip.weight+s.rev.weight at v
    omega
  · have v := wt s.rev h
    change 4 ≤ s.rev.weight+s.rev.flip.weight+s.weight+s.flip.weight at v
    omega
  · have v := wt s.rev.flip h
    change 4 ≤ s.rev.flip.weight+s.rev.weight+s.flip.weight+s.weight at v
    omega
end Quad

namespace Track
variable (t : Track α)
lemma wordP (i n) :
    t.word i (n+1)=4*t.s i+32*(t.word (t.f i) n+t.d i) := by
  induction n with
  | zero =>
    change 4*t.s i+32*(t.d i+4*t.s (t.f i))=_+32*(4*t.s (t.f i)+t.d i)
    ring
  | succ n ih =>
    rw [t.wordS i (n+1),ih,letter1,t.wordS (t.f i),pow_succ _ (n+1)]
    ring
lemma word4 (i n) : 4∣t.word i n := by
  cases n with
  | zero => exact dvd_mul_right _ _
  | succ n => rw [wordP];exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left (by decide) _)
lemma left (i n) : t.word i (n+1)%32^(n+1)=t.word i n := by
  rw [wordS,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (t.small i n)]
lemma right (i n) : Quad.drop1 (t.word i (n+1))=t.word (t.f i) n := by
  unfold Quad.drop1
  rw [wordP]
  have := t.dig i
  have := t.lt i
  have := t.word4 (t.f i) n
  omega
end Track

structure Sym (t : Track α) (z : Scheme) where
  A : Equiv.Perm α
  B : Equiv.Perm α
  aa : ∀ i,A (A i)=i
  bb : ∀ i,B (B i)=i
  ba : ∀ i,B (A i)=A (B i)
  af : ∀ i,A (t.f i)=t.f (A i)
  bf : ∀ i,t.f (B (t.f i))=B i
  sa : ∀ i,t.s (A i)=flipC (t.s i)
  sb : ∀ i,t.s (B i)=revC (t.s i)
  da : ∀ i,t.d (A i)=z.mu (t.d i)
  db : ∀ i,t.d (B (t.f i))=t.d i

namespace Sym
variable {z : Scheme} (s : Sym t z)
def r (n : ℕ) (i : α) := s.B (t.atN i n)
def pack (n : ℕ) (i : α) : Quad := ⟨t.word i n,t.word (s.A i) n,
    t.word (s.r n i) n, t.word (s.A (s.r n i)) n⟩
lemma aaN (i n) : t.atN (s.A i) n=s.A (t.atN i n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [atS,atS,ih,s.af]
lemma ra (i n) : s.r n (s.A i)=s.A (s.r n i) := by unfold r;rw [s.aaN,s.ba]
lemma rS (i n) : t.f (s.r (n+1) i)=s.r n i := by unfold r;rw [atS,s.bf]
lemma rP (i n) : s.r (n+1) i=s.r n (t.f i) := by unfold r atN;rw [Function.iterate_succ_apply]
lemma rr (i n) : s.r n (s.r n i)=i := by
  induction n with
  | zero => exact s.bb _
  | succ n ih => rw [s.rP (s.r _ _),s.rS,ih]
def rp (n : ℕ) : Equiv.Perm α := ⟨s.r n,s.r n,(s.rr · n),(s.rr · n)⟩
lemma pA (i n) : s.pack n (s.A i)=(s.pack n i).flip := by simp [pack,Quad.flip,s.ra,s.aa]
lemma pB (i n) : s.pack n (s.r n i)=(s.pack n i).rev := by simp [pack,Quad.rev,s.rr]
lemma init (i) : s.pack 0 i=start (t.s i) := by
  simp only [start,pack,r,show ∀ j,t.atN j 0=j from fun _ => rfl,
    show ∀ j,t.word j 0=4*t.s j from fun _ => rfl,←s.ba,s.sb,s.sa]
lemma append (i n) :
    s.pack (n+1) i=(s.pack n i).push z (32^(n+1)) (t.letter i n) := by
  have a := t.dig (t.atN i n)
  have u : t.letter i n/4=t.s (t.atN i (n+1)) := by unfold letter;omega
  have v : t.letter i n%4=t.d (t.atN i n) := by unfold letter;omega
  have l : t.letter (s.A i) n=4*flipC (t.s (t.atN i (n+1))) + z.mu (t.d (t.atN i n)) := by
    unfold letter;rw [s.aaN,s.aaN,s.da,s.sa,add_comm]
  have b : t.d (s.r (n+1) i)=t.d (t.atN i n) := by unfold r;rw [atS,s.db]
  have c : t.s (s.A (s.r (n+1) i))=revC (flipC (t.s (t.atN i (n+1)))) := by
    unfold r;rw [←s.ba,s.sb,s.sa]
  have e : t.s (s.r (n+1) i)=revC (t.s (t.atN i (n+1))) := s.sb _
  unfold pack Quad.push;dsimp only
  rw [u,v,t.wordS i,t.wordS (s.A i),l,t.wordP (s.r _ _),t.wordP (s.A _),←s.af,s.rS,s.da,b,e,c]
lemma first (i) : (s.pack (z.h+1) i).first z=s.pack z.h i := by
  simp only [pack,Quad.first,t.left,t.right,←s.af,s.rS]
lemma last (i) : (s.pack (z.h+1) i).last z=s.pack z.h (t.f i) := by
  simp only [pack,Quad.last,t.left,t.right,←s.af,s.rP]
end Sym

namespace Sym
variable {z : Scheme} (s : Sym t z)
lemma total [Fintype α] : 2*Fintype.card α ≤ ∑ i,(s.pack (z.h+1) i).pay z := by
  let w := s.pack (z.h+1)
  let p := fun i => (w i).pay z
  let a := fun i => (w i).toll z
  let v := fun i => (s.pack z.h i).rate z
  have L : ∑ i,a i ≤ ∑ i,p i := by
    have b (i) : 4*a i ≤ p i+p (s.A i)+p (s.rp (z.h+1) i)+p ((s.rp (z.h+1)).trans s.A i) := by
      simp only [a,p,w,Equiv.trans_apply,rp,Equiv.coe_fn_mk,s.pA,s.pB]
      exact Quad.wtAll _ _
    have g := sum_le_sum (s:=univ) (fun i _ => b i)
    rw [←mul_sum,sum_add_distrib,sum_add_distrib,sum_add_distrib,Equiv.sum_comp s.A p,
      Equiv.sum_comp (s.rp _) p,Equiv.sum_comp _ p] at g
    omega
  apply le_trans _ L
  have f (i) : 2+v (t.f i) ≤ a i+v i := by
    unfold a w Quad.toll
    rw [s.first,s.last]; unfold v;omega
  have g := sum_le_sum (s:=univ) (fun i _ => f i)
  rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp t.f v,sum_const,card_univ,smul_eq_mul] at g
  omega
end Sym

namespace Bins
def B : ℕ := 18446744073709551616
lemma large : 1<B := by decide
lemma bp : 0<B := Nat.zero_lt_of_lt large
def Fund (j x d : ℕ) : Prop := B^43≤x ∨ ∃ l h g : ℕ,
  x=l+B^j*d+B^(j+1)*h ∧ B^42*g≤x ∧ B*l≤B^j*g ∧ d≤g
variable {j x d y e : ℕ}
lemma empty (j) : Fund j 0 0 := Or.inr ⟨0,0,0,by simp⟩
lemma plus (p : Fund j x d) (q : Fund j y e) : Fund j (x+y) (d+e) := by
  rcases p with p|⟨a,b,c,u,v,w,r⟩
  · exact Or.inl (by omega)
  rcases q with q|⟨l,h,g,i,t,m,f⟩
  · exact Or.inl (by omega)
  refine Or.inr ⟨a+l,b+h,c+g,?_,?_,?_,by omega⟩
  · rw [u,i];ring
  · rw [mul_add];omega
  · rw [mul_add,mul_add];omega
lemma times (p : Fund j x d) (k : ℕ) : Fund j (k*x) (k*d) := by
  induction k with
  | zero => simp;exact empty j
  | succ k ih => rw [Nat.succ_mul,Nat.succ_mul];exact plus ih p
lemma total {f g : ℕ → ℕ} {n} (h : ∀ i<n,Fund j (f i) (g i)) :
    Fund j (∑ i∈range n,f i) (∑ i∈range n,g i) := by
  induction n with
  | zero => simpa using empty j
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ]
    exact plus (ih (fun i l => h _ (by omega))) (h n (by omega))
def readAt (j x : ℕ) := x / B^j % B
lemma read (p : Fund j x d) (h : x<B^43) : readAt j x=d := by
  obtain ⟨l,a,g,u,v,w,r⟩ := p.resolve_left h.not_ge
  have z : g<B := lt_of_mul_lt_mul_left (v.trans_lt (by rw [pow_succ] at h;exact h)) (Nat.zero_le _)
  have L : l<B^j := by
    apply lt_of_mul_lt_mul_left (a:=B) _ (Nat.zero_le _)
    rw [mul_comm B (B^j)];exact w.trans_lt (Nat.mul_lt_mul_of_pos_left z (pow_pos bp _))
  unfold readAt
  rw [u,pow_succ,mul_assoc,add_assoc,←mul_add,Nat.add_mul_div_left _ _ (pow_pos bp _),
    Nat.div_eq_of_lt L,zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (r.trans_lt z)]
lemma unit (hj : j<42) (k) : Fund j (B^k+B^42) (if k=j then 1 else 0) := by
  right
  have r : ∃ h, B^42=B^(j+1)*h := pow_dvd_pow B hj
  obtain ⟨h,hh⟩ := r
  rcases lt_trichotomy k j with l|l|l
  · refine ⟨B^k,h,1,?_,by simp,?_,by split <;> decide⟩
    · rw [if_neg l.ne,mul_zero,add_zero,hh]
    rw [←pow_succ',mul_one];exact Nat.pow_le_pow_right bp l
  · subst k;exact ⟨0,h,1,by simp [←hh],by simp,by simp,by simp⟩
  obtain ⟨a,ha⟩ := (show B^(j+1)∣B^k from pow_dvd_pow B l)
  exact ⟨0,a+h,1,by rw [if_neg l.ne',mul_zero,add_zero,zero_add,mul_add,←hh,←ha],by simp,by simp,by split <;> decide⟩

def tier (k : ℕ) := 1 <<< (64*k)
def units (i k : ℕ) := tier i * ((tier k - 1)/18446744073709551615) + k*tier 42
lemma tierB (k) : tier k=B^k := by rw [tier,Nat.shiftLeft_eq,one_mul,pow_mul];rfl
lemma unitsB (i k) : units i k = ∑ r∈range k,(B^(i+r)+B^42) := by
  have e : (B^k-1)/18446744073709551615 = ∑ r∈range k,B^r := by
    have l : (∑ r∈range k,B^r)*18446744073709551615 = B^k-1 := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [sum_range_succ,add_mul,ih,pow_succ]
        have u : 0<B^k := pow_pos bp _
        change B^k-1+B^k*18446744073709551615=B^k*18446744073709551616-1
        omega
    rw [←l,Nat.mul_div_cancel _ (by decide)]
  simp only [units,tierB,e,pow_add,mul_sum,sum_add_distrib,sum_const,card_range,smul_eq_mul]
lemma block (hj : j<42) (i k) :
    Fund j (units i k) (if i≤j ∧ j < i+k then 1 else 0) := by
  rw [unitsB]
  have b := total (n:=k) (fun r _ => unit hj (i+r))
  by_cases e : i≤j ∧ j < i+k
  · have u : ∑ r∈range k,(if i+r=j then 1 else (0:ℕ))=1 := by
      rw [sum_eq_single (j-i)]
      · rw [if_pos (by omega)]
      · intro r _ l;rw [if_neg (by omega)]
      intro v;exact (v (mem_range.mpr (by omega))).elim
    rw [if_pos e];rwa [u] at b
  rw [if_neg e]
  have u : ∑ r∈range k,(if i+r=j then 1 else (0:ℕ))=0 := by
    apply sum_eq_zero;intro r hr; rw [mem_range] at hr;rw [if_neg (by omega)]
  rwa [u] at b
end Bins

namespace Bins
def stage (j u : ℕ) := (j+18-u)/6
def tail (j : ℕ) := decide (36≤j)
def profile (u : ℕ) (f : ℕ → Bool → ℕ) : ℕ :=
  let z := u%6
  Nat.rec 0 (fun i b => b + (f (i+2-u/6) (i==6)*units (6*i) z +
    f (i+3-u/6) (i==6)*units (6*i+z) (6-z))) 7
lemma price {j : ℕ} (hj : j<42) (u : ℕ) (f : ℕ → Bool → ℕ) :
    Fund j (profile u f) (f (stage j u) (tail j)) := by
  let z := u%6
  let a := fun i => f (i+2-u/6) (i==6)
  let b := fun i => f (i+3-u/6) (i==6)
  let h := fun i => a i * (if 6*i≤j ∧ j<6*i+z then 1 else 0) +
      b i * (if 6*i+z≤j ∧ j<6*i+z+(6-z) then 1 else 0)
  have v : Fund j (profile u f) (∑ i∈range 7,h i) := by
    have g := total (n:=7) (fun i _ => plus (times (block hj (6*i) z) (a i))
      (times (block hj (6*i+z) (6-z)) (b i)))
    rw [←rsum] at g
    exact g
  rw [sum_eq_single (j/6)] at v
  · have e : (j/6==6)=tail j := by apply Bool.eq_iff_iff.mpr;simp [tail];omega
    unfold h a b at v
    rw [e] at v
    unfold stage
    unfold z at v
    split_ifs at v <;> simp only [mul_zero,mul_one,zero_add,add_zero] at v
    · omega
    · rw [show (j+18-u)/6=j/6+2-u/6 by omega];exact v
    · rw [show (j+18-u)/6=j/6+3-u/6 by omega];exact v
    · omega
  · intro i _ l;unfold h z;rw [if_neg (by omega),if_neg (by omega)];simp
  intro h;exact (h (mem_range.mpr (by omega))).elim
end Bins

open Bins
namespace Machine
def back (g : Machine) (w n : ℕ) : ℕ :=
  Nat.rec (root (col w 0)) (fun i a => g.next a (w/32^(i+1)%32)) n
lemma back_ok (g : Machine) (t : Track α) (i n k) (h : k≤n) :
    g.back (t.word i n) k=g.takeTo i t k := by
  induction k with
  | zero => change root (col _ 0)=root (t.s i); rw [t.col_word i h];rfl
  | succ k ih =>
    change g.next (g.back _ k) (t.word i n/32^(k+1)%32)=_
    rw [ih (by omega),t.get i h];rfl

def cost (g : Machine) (z : Scheme) (F : Quad → ℕ → ℕ) (k : ℕ) : ℕ → Quad → ℕ → ℕ :=
  Nat.rec (fun _ => F)
    (fun _ run p s q => Nat.rec 0 (fun j v =>
      v + normval (fun e => run (p*32) (s.push z p (e%32)) (e/32)) (g.arc q j)) (g.len q)) k

def limit (z : Scheme) := if z.both then 8 else 1
def pool (g : Machine) (z : Scheme) (F : Quad → ℕ → ℕ) : ℕ :=
  Nat.rec 0 (fun i v => v+g.cost z F (z.h+1) 32 (start i) (root i)) (limit z)

variable {g : Machine} {z : Scheme} {F H : Quad → ℕ → ℕ}
lemma costS (g : Machine) (z : Scheme) (F : Quad → ℕ → ℕ) (k p s q) :
    g.cost z F (k+1) p s q=∑ i∈range (g.len q),
      g.cost z F k (p*32) (s.push z p (g.arc q i%32)) (g.arc q i/32) := by
  simp only [cost,Nat.rec_add_one,nv]
  exact rsum _ _
lemma poolS (g : Machine) (z : Scheme) (F : Quad → ℕ → ℕ) :
    g.pool z F=∑ i∈range (limit z),g.cost z F (z.h+1) 32 (start i) (root i) := rsum _ _
lemma poolRead {j} (e : ∀ s q,Fund j (F s q) (H s q)) (u : g.pool z F<B^43) :
    readAt j (g.pool z F)=g.pool z H := by
  apply read _ u
  rw [poolS,poolS]
  apply total
  suffices ∀ k p s q, Fund j (g.cost z F k p s q) (g.cost z H k p s q) from fun i _ => this _ _ _ _
  intro k
  induction k with
  | zero => exact fun _ s q => e s q
  | succ n ih =>
    intro p s q;rw [costS,costS];exact total (fun _ _ => ih _ _ _)
end Machine
namespace Machine

lemma collect [Fintype α] (o : Orbit R t D) {g : Machine} {z : Scheme} (s : Sym t z)
    (c : g.Covers R t) (l : ∀ i,t.s i<limit z) (F : Quad → ℕ → ℕ) (a b : ℕ)
    (e : ∀ (V : Quad) q (S : Finset α),
      (∀ i∈S,s.pack (z.h+1) i=V ∧ g.takeTo i t (z.h+1)=q) →
      S.card * V.pay z * a ≤ F V q * b) :
    2*Fintype.card α*a ≤ g.pool z F*b := by
  let U := fun i => (s.pack (z.h+1) i).pay z * a
  have d (k n : ℕ) (hk : n+k=z.h+1) (V : Quad) (q : ℕ) (S : Finset α)
      (h : ∀ i∈S,s.pack n i=V ∧ g.takeTo i t n=q) :
      ∑ i∈S,U i ≤ g.cost z F k (32^(n+1)) V q*b := by
    induction k generalizing n V q S with
    | zero =>
      rw [add_zero] at hk;subst n
      rw [sum_congr rfl (g:=fun _ => V.pay z*a) (by intro i hi;unfold U;rw [(h i hi).1]),
        sum_const,smul_eq_mul,←mul_assoc]
      exact e V q S h
    | succ k ih =>
      rw [costS,sum_mul]
      apply alloc S (g.len q) (fun i j => g.arc q j%32=t.letter i n ∧ g.arc q j/32=g.takeTo i t (n+1))
      · intro i hi;rw [←(h i hi).2];exact branch o c _ _
      intro j hj T ht g'
      rw [←pow_succ]
      apply ih (n+1) (by omega)
      intro i hi
      rw [s.append,(h i (ht hi)).1,(g' i hi).1,(g' i hi).2]
      exact ⟨rfl,rfl⟩
  apply le_trans (Nat.mul_le_mul_right a s.total)
  rw [sum_mul,poolS,sum_mul]
  apply alloc univ (limit z) (fun i j => t.s i=j)
  · intro i _;exact ⟨_,l i,rfl⟩
  intro j hj T _ ht
  apply d (z.h+1) 0 (by omega)
  intro i hi
  rw [s.init,ht i hi]
  change _ ∧ root (t.s i)=_
  rw [ht i hi];exact ⟨rfl,rfl⟩
end Machine

variable {z : Scheme}
def mapRow (M : ℕ → Mat) (x : Vec) (w b k : ℕ) :=
  slide (fun j => M (tr w (b+k-(j+1)))) x k
def east (R : Rule) (w m k : ℕ) := mapRow R.T R.r w m (k-1)
def west (R : Rule) (w m k : ℕ) := mapRow R.V R.l w m (k-R.off)
lemma east_ok (o : Orbit R t D) (i n m k) (g : 1≤k) (u : m+(k-1)≤n) :
    R.p^k∣dot (east R (t.word i n) m k) (o.x i m) := by
  have a := o.front i (tr (t.word i n)) (m+(k-1)) (k-1) (by omega)
    (fun j _ l => t.tr_word i (l.trans_le u)) R.r
  rw [Nat.add_sub_cancel] at a
  unfold east mapRow;unfold forth at a
  rw [a]
  have b := mul_dvd_mul_left (R.p^(k-1)) (o.right (t.atN i (m+(k-1))))
  rwa [←pow_succ,Nat.sub_add_cancel g] at b

lemma west_ok (o : Orbit R t D) (s : Sym t z) (i n N m k) (g : R.off≤k)
    (h : m≤N) (u : N-m+(k-R.off)≤n) :
    R.p^k∣dot (west R (t.word (s.r N i) n) (N-m) k) (o.x i m) := by
  let a := s.r N i
  let y := fun j => o.v (s.r j a)
  let b := N-m
  let M := b+(k-R.off)
  have ay : y b=o.x i m := by
    have f : s.r N i=s.r (N-m) (t.atN i m) := by
      unfold Sym.r; rw [←t.atA,Nat.add_sub_of_le h]
    unfold y a b Orbit.x;rw [f,s.rr]
  have step (j) : act (R.V (t.d (t.atN a j))) (y j) = sm R.p (y (j+1)) := by
    have w := o.bw (s.r (j+1) a)
    rw [s.rS,show t.d (s.r (j+1) a)=t.d (t.atN a j) by unfold Sym.r;rw [t.atS,s.db]] at w
    exact w
  let P := fun j => R.V (tr (t.word a n) (M-(j+1)))
  have f (r) (l : r≤M) :
      dot (slide P R.l r) (y (M-r))=R.p^r*dot R.l (y M) := by
    induction r with
    | zero => simp [slide]
    | succ r ih =>
      change dot (lin (slide P R.l r) (R.V (tr (t.word a n) (M-(r+1))))) _=_
      have : M≤n := u
      rw [dlin,t.tr_word a (by omega),step,show M-(r+1)+1=M-r by omega,dot_right,
        ih (by omega),pow_succ',mul_assoc]
  have l := f (k-R.off) (by unfold M;omega)
  rw [show M-(k-R.off)=b from Nat.add_sub_cancel _ _,ay] at l
  change R.p^k∣dot (slide P R.l (k-R.off)) _
  rw [l]
  have v := mul_dvd_mul_left (R.p^(k-R.off)) (o.left (s.r M a))
  rwa [←pow_add,Nat.sub_add_cancel g] at v

structure Poles (R : Rule) : Prop where
  off : R.off≤1
  sep : ∀ w v a b k,2≤k → ¬Dvd R.p (vc (west R w a k) (east R v b k))

def low (R : Rule) (N m : ℕ) := min (m+R.off) (N-m+1)
def highK (R : Rule) (N m : ℕ) := max (m+R.off) (N-m+1)
def extL (R : Rule) (N m : ℕ) := highK R N m-(m+R.off)
def extR (R : Rule) (N m : ℕ) := highK R N m-(N-m+1)
def pole (R : Rule) (w v N m : ℕ) :=
  mu R.wt (vc (west R v (N-m) (low R N m)) (east R w m (low R N m)))
lemma distant (o : Orbit R t D) (s : Sym t z) (p : Poles R) (i j : α) (N m e)
    (h : m≤N) (g : 2≤N)
    (u : ¬R.p∣Q R.wt (add (o.x i m) (o.x j m)))
    (a : t.word (s.r N i) (N+(extL R N m+e))=t.word (s.r N j) (N+(extL R N m+e)))
    (b : t.word i (N+(extR R N m+e))=t.word j (N+(extR R N m+e))) :
    Dvd (R.p^(highK R N m+e)) (sub (o.x i m) (o.x j m)) := by
  have d := p.off
  let k := highK R N m+e
  have hk : 2≤k := by unfold k highK;omega
  have l (x) := west_ok o s x (N+(extL R N m+e)) N m k (by omega) h
    (by unfold k extL highK;omega)
  have r (x) := east_ok o x (N+(extR R N m+e)) m k (by omega)
    (by unfold k extR highK;omega)
  have l' := l i
  have r' := r i
  rw [a] at l';rw [b] at r'
  exact midpoint o.prime _ _ _ _ u (p.sep _ _ _ _ _ hk) (by omega) l' r' (l j) (r j)
    ((o.xN i m).trans (o.xN j m).symm)

lemma close (o : Orbit R t D) (s : Sym t z) (p : Poles R) (i j : α) (N m e)
    (f : 1 ≤ m) (h : m≤N)
    (u : ¬R.p∣Q R.wt (add (o.x i m) (o.x j m)))
    (a : t.word (s.r N i) N=t.word (s.r N j) N)
    (b : t.word i N=t.word j N) (q : Vec)
    (d : Dvd (R.p^e) (sub (o.x i m) (o.x j m)))
    (v : Along (R.p^(low R N m)) q (pole R (t.word j N) (t.word (s.r N j) N) N m)) :
    R.p^e*R.p^(low R N m) ∣ dot q (sub (o.x i m) (o.x j m)) := by
  have g := p.off
  have l (x) := west_ok o s x N N m (low R N m) (by unfold low;omega) h (by unfold low;omega)
  have r (x) := east_ok o x N m (low R N m) (by unfold low;omega) (by unfold low;omega)
  have l' := l i
  have r' := r i
  rw [a] at l';rw [b] at r'
  exact liftPole o.prime _ _ _ _ u l' r' (l j) (r j) ((o.xN i m).trans (o.xN j m).symm) d v

structure Table where
  cap : ℕ → ℤ
  check : Vec → Bool
  shifts : ℕ
  geo : ℕ → ℕ
  radix : ℕ

def pick (t k r i : ℤ) := (t*r+k/2)%k-k/2+k*(i-16)
def probe (b : Table) (z : Vec) (k : ℤ) (c : ℕ) : Vec :=
  let x : ℤ := ↑(c%b.radix)
  let s := b.shifts >>> (15*(c/b.radix%64))
  ⟨pick z.x k x (s%32),pick z.y k x (s/32%32),pick z.z k x (s/1024%32)⟩
lemma along (b : Table) (z : Vec) (k : ℤ) (c : ℕ) : Along k (probe b z k c) z := by
  have l (t r i) : k∣pick t k r i-r*t := by
    unfold pick;rw [Int.emod_def]
    exact ⟨i-16-(t*r+k/2)/k,by ring⟩
  exact ⟨↑(c%b.radix),l _ _ _,l _ _ _,l _ _ _⟩
def middle (v : Vec) : Vec :=
  let r : ℤ := ↑(max v.x.natAbs (max v.y.natAbs v.z.natAbs))
  ⟨(v.x*67108864)/r,(v.y*67108864)/r,(v.z*67108864)/r⟩
def rowset (R : Rule) (w N m b n i : ℕ) : Vec :=
  row R w m (((b >>> (2+7*(i%n)))%128)%(8*(N+1)))
def center (A : ℕ → Vec) (n : ℕ) : Vec :=
  Nat.rec (⟨0,0,0⟩ : Vec) (fun i a => add a (middle (ray A i))) n
def baseL (u : ℕ) := (17-u)/6
def widthTest (R : Rule) (b : Table) (N m u : ℕ) (k W : ℤ) :=
  let l := baseL u
  decide (W^2*b.cap (u+6*l-12) < (Y*2*R.p^(highK R N m+l)*k)^2)
def passes (R : Rule) (b : Table) (V : Quad) (N m u g : ℕ) : Bool :=
  let r := low R N m
  let z := pole R V.a V.c N m
  let k := R.p^r
  let q := probe b z k g
  let v := probe b z k (g/(64*b.radix))
  let a := g/(64*b.radix)^2
  let n := a%4+3
  let A := rowset R V.a N m a n
  let c := center A n
  decide (1 ≤ m ∧ m≤N) && b.check q && b.check v &&
  clearRay n A c (mu R.wt (vc q v)) &&
  widthTest R b N m u k (max (spanQ R.wt c q n A) (spanQ R.wt c v n A))

structure Level (R : Rule) (b : Table) (D f : ℤ) (j k : ℕ) : Prop where
  fd : 0<f
  mono : Monotone b.cap
  step : ∀ i,b.cap (i+6)=b.cap i*(R.p^1)^2
  room : 4*D ≤ f^2*b.cap (j+1)*(R.p^k)^2
  size : j<42
  tail : k=0 ∨ Bins.tail j=true

variable {b : Table} {f : ℤ} {j k : ℕ}
lemma Level.shift (h : Level R b D f j k) (i a) :
    b.cap (i+6*a)=b.cap i*(R.p^a)^2 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.mul_succ,←add_assoc,h.step,ih,pow_succ R.p a,pow_one];ring
lemma Level.width (h : Level R b D f j k) (hp : 0<R.p) (N m u : ℕ) (c W : ℤ)
    (g : widthTest R b N m u c W=true) :
    W^2*D < (f*(R.p^(highK R N m+(stage j u+k))*c)*Y)^2 := by
  let l := baseL u
  let t := u+6*l-12
  have lt : W^2*b.cap t < (Y*2*R.p^(highK R N m+l)*c)^2 := of_decide_eq_true g
  have r := h.mono (show j+1+6*l≤t+6*stage j u by unfold t l baseL stage;omega)
  rw [h.shift,h.shift] at r
  have a := mul_le_mul_of_nonneg_right h.room
    (mul_nonneg (sq_nonneg W) (sq_nonneg (R.p^l)))
  have e := mul_le_mul_of_nonneg_left r (show 0≤W^2*f^2*(R.p^k)^2 by positivity)
  have d := h.fd
  have z := mul_lt_mul_of_pos_right lt (show 0<f^2*(R.p^k)^2*(R.p^(stage j u))^2 by positivity)
  apply lt_of_mul_lt_mul_right _ (show 0≤4*(R.p^l)^2 by positivity)
  rw [pow_add] at z
  rw [pow_add,pow_add R.p (stage j u)]
  linarith only [a,e,z]

structure Local {R : Rule} {t : Track α} {D : ℤ} (o : Orbit R t D) (b : Table) (f : ℤ) (M : ℕ) where
  label : α → ℕ
  bound : ∀ i,label i<M
  unit : ∀ i j,label i=label j → ¬R.p∣Q R.wt (add (o.v i) (o.v j))
  twice : ∀ i j q,b.check q=true → ∀ x y : ℕ,
    R.p^x*R.p^y ∣ dot q (sub (o.v i) (o.v j)) → f*(R.p^x*R.p^y) ∣ dot q (sub (o.v i) (o.v j))
variable {M : ℕ}
lemma narrow (o : Orbit R t D) (s : Sym t z) (p : Poles R) (l : Local o b f M)
    (h : Level R b D f j k) (V : Quad) (N m u g : ℕ)
    (hn : 2≤N) (ok : passes R b V N m u g=true)
    (i a : α) (i1 : s.pack N i=V) (a1 : s.pack N a=V)
    (c : l.label (t.atN i m)=l.label (t.atN a m))
    (d : t.word (s.r N i) (N+(extL R N m+(stage j u+k)))=t.word (s.r N a) (N+(extL R N m+(stage j u+k))))
    (e : t.word i (N+(extR R N m+(stage j u+k)))=t.word a (N+(extR R N m+(stage j u+k)))) :
    i=a := by
  subst V
  let r := low R N m
  let y := pole R (t.word a N) (t.word (s.r N a) N) N m
  let q := probe b y (R.p^r) g
  let v := probe b y (R.p^r) (g/(64*b.radix))
  let w := g/(64*b.radix)^2
  let n := w%4+3
  let A := rowset R (t.word a N) N m w n
  let Z := center A n
  rw [←a1] at ok
  change (decide (1 ≤ m ∧ m≤N) && b.check q && b.check v &&
    clearRay n A Z (mu R.wt (vc q v)) && widthTest R b N m u (R.p^r)
    (max (spanQ R.wt Z q n A) (spanQ R.wt Z v n A)))=true at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨f0,h0⟩,cq⟩,cv⟩,ca⟩,cw⟩ := ok
  have u1 : t.word i N=t.word a N := congrArg Quad.a a1.symm
  have u2 : t.word (s.r N i) N=t.word (s.r N a) N := congrArg Quad.c a1.symm
  have m0 := l.unit _ _ c
  have du := distant o s p i a N m _ h0 hn m0 d e
  have bq := l.twice _ _ q cq _ _
    (close o s p i a N m _ f0 h0 m0 u2 u1 q du (along _ _ _ _))
  have bv := l.twice _ _ v cv _ _
    (close o s p i a N m _ f0 h0 m0 u2 u1 v du (along _ _ _ _))
  have ha (x) (e : t.word x N=t.word a N) (t' : ℕ) (_ : t'<n) : 0<dot (A t') (o.x x m) := by
    unfold A rowset
    rw [←e]
    apply o.row_pos _ _ _ _ h0
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by decide)).mpr
      (by rw [mul_comm (N+1)];exact Nat.mod_lt _ (by omega)))
  have hn' : 0<n := by unfold n;omega
  have hp := o.pos
  have hf := h.fd
  apply t.atI m
  apply o.inj
  refine meet o.metric A n hn' (by intro x;simp [A,rowset,Nat.add_mod_right]) (o.x i m) (o.x a m)
    q v Z (ha i u1) (ha a rfl) ((o.xN i m).trans (o.xN a m).symm) _ (by positivity) bq bv ca ?_
  rw [o.xN]
  exact h.width hp N m u _ _ cw
namespace Machine
variable {g : Machine}
lemma capacity (o : Orbit R t D) (s : Sym t z) (p : Poles R) (l : Local o b f M)
    (h : Level R b D f j k) (c : g.Covers R t)
    (V : Quad) (N m u x q : ℕ) (hn : 2≤N) (ok : passes R b V N m u x=true)
    (S : Finset α) (hs : ∀ i∈S,s.pack N i=V ∧ g.takeTo i t N=q) :
    S.card ≤ g.qty (extL R N m+(stage j u+k)) (g.back V.c N/2) *
      (g.qty (extR R N m+(stage j u+k)) (q/2)*M) := by
  apply qtyBound o c S (s.r N) N V.c
  · intro i hi
    have e : t.word (s.r N i) N=V.c := congrArg Quad.c (hs i hi).1
    exact ⟨e,by rw [←e,back_ok _ _ _ _ _ le_rfl]⟩
  intro T ht w hw
  apply qtyBound o c T id N V.a
  · intro i hi
    exact ⟨congrArg Quad.a (hs i (ht hi)).1,(hs i (ht hi)).2⟩
  intro U hu y hy
  apply le_trans _ (card_range M).le
  apply card_le_card_of_injOn (fun i => l.label (t.atN i m))
  · exact fun i _ => mem_range.mpr (l.bound _)
  intro i hi a ha v
  exact narrow o s p l h V N m u x hn ok i a (hs i (ht (hu hi))).1 (hs a (ht (hu ha))).1 v
    ((hw _ (hu hi)).trans (hw _ (hu ha)).symm) ((hy _ hi).trans (hy _ ha).symm)

def fee (g : Machine) (R : Rule) (s : Speed) (N r t m i : ℕ) (e : Bool) :=
  g.quote s r (extL R N m+i) e*g.quote s t (extR R N m+i) e
def charge (g : Machine) (R : Rule) (z : Scheme) (s : Speed) (b : Table) (V : Quad) (q : ℕ) : ℕ :=
  if V.a=V.lead then
    let d := V.toll z
    if d=0 then 0 else
    let y := b.geo V.a
    let m := y%16
    let u := y/16%64
    if passes R b V (z.h+1) m u (y/1024) then
      d*V.mult*normval (fun r => normval (fun t =>
        profile u (g.fee R s (z.h+1) r t m)) (q/2)) (g.back V.c (z.h+1)/2)
    else tier 43
  else 0
def priceAt (g : Machine) (R : Rule) (z : Scheme) (s : Speed) (b : Table) (j U : ℕ) (V : Quad) (q : ℕ) :=
  let y := b.geo V.a
  let m := y%16
  let u := y/16%64
  V.pay z * (if passes R b V (z.h+1) m u (y/1024) then
    g.fee R s (z.h+1) (g.back V.c (z.h+1)/2) (q/2) m (stage j u) (tail j)
    else U)
lemma price_read (g : Machine) (R : Rule) (z : Scheme) (s : Speed) (b : Table) (j U : ℕ) (hj : j<42)
    (V : Quad) (q : ℕ) : Fund j (g.charge R z s b V q) (g.priceAt R z s b j U V q) := by
  by_cases e : V.a=V.lead
  · by_cases v : V.toll z=0
    · simp only [charge,e,if_true,v,priceAt,Quad.pay,zero_mul];exact empty _
    simp only [charge,priceAt,Quad.pay,e,if_true,if_neg v,nv]
    split
    · exact times (price hj _ _) _
    left;rw [tierB]
  simp only [charge,priceAt,Quad.pay,if_neg e,zero_mul];exact empty _
end Machine

namespace Machine
variable {g : Machine} {r : Speed}
lemma billing [Fintype α] (o : Orbit R t D) (s : Sym t z) (p : Poles R) (l : Local o b f M)
    (h : Level R b D f j k) (c : g.Covers R t) (st : g.steady r=true)
    (z1 : 1 ≤ z.h) (V : Quad) (q : ℕ) (S : Finset α)
    (hs : ∀ i∈S,s.pack (z.h+1) i=V ∧ g.takeTo i t (z.h+1)=q) :
    S.card*V.pay z*(128^2*(r.b^k)^2) ≤
      g.priceAt R z r b j (Fintype.card α*(128^2*(r.b^k)^2)) V q*((r.a^k)^2*M) := by
  obtain u|u := S.eq_empty_or_nonempty
  · simp [u]
  obtain ⟨i,hi⟩ := u
  let N := z.h+1
  let m := b.geo V.a%16
  let u := b.geo V.a/16%64
  let x := g.back V.c N/2
  have hx : x<2048 := by
    have e : t.word (s.r N i) N=V.c := congrArg Quad.c (hs i hi).1
    unfold x
    rw [←e,back_ok _ _ _ _ _ le_rfl]
    have := boundState o c (s.r N i) N
    omega
  have hy : q/2<2048 := by
    rw [←(hs i hi).2];have := boundState o c i (z.h+1);omega
  have hm : 0<M := lt_of_le_of_lt (Nat.zero_le _) (l.bound i)
  unfold priceAt
  dsimp only
  split
  next e =>
    have v := capacity o s p l h c V N m u _ q (by unfold N;omega) e S hs
    have w := Nat.mul_le_mul (quote_ok st x hx (extL R N m+stage j u) k (tail j) h.tail)
      (quote_ok st (q/2) hy (extR R N m+stage j u) k (tail j) h.tail)
    rw [add_assoc (extL R N m),add_assoc (extR R N m)] at w
    apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ v))
    unfold fee
    change _ ≤ V.pay z*(g.quote r x (extL R N m+stage j u) (tail j) *
      g.quote r (q/2) (extR R N m+stage j u) (tail j)) * _
    convert Nat.mul_le_mul_left (V.pay z*M) w using 1 <;> ring
  next =>
    have w : 1≤(r.a^k)^2*M := Nat.mul_pos (pow_pos (pow_pos r.pos _) _) hm
    apply le_trans _ (Nat.le_mul_of_pos_right _ w)
    rw [mul_comm S.card, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (card_le_univ S))

theorem bound [Fintype α] (o : Orbit R t D) (s : Sym t z) (p : Poles R) (l : Local o b f M)
    (h : Level R b D f j k) (c : g.Covers R t) (st : g.steady r=true)
    (z1 : 1 ≤ z.h) (lt : ∀ i,t.s i<limit z) {X}
    (check : g.pool z (g.charge R z r b)=X)
    (hx : X<B^43) :
    2*Fintype.card α*(128^2*(r.b^k)^2) ≤ readAt j X*((r.a^k)^2*M) := by
  subst X
  rw [poolRead (price_read g R z r b j (Fintype.card α*(128^2*(r.b^k)^2)) h.size) hx]
  exact collect o s c lt _ _ _ (billing o s p l h c st z1)
end Machine
open Machine
namespace EvenNet
def trit : Nat → Mat
| 0 => ⟨⟨1,2,-2⟩,⟨2,1,2⟩,⟨2,-2,-1⟩⟩
| 1 => ⟨⟨-2,2,1⟩,⟨-1,-2,2⟩,⟨2,1,2⟩⟩
| _ => ⟨⟨-2,-1,-2⟩,⟨2,-2,-1⟩,⟨-1,-2,2⟩⟩
def unitA : Vec := ⟨1,0,0⟩
def patch : Nat → List Vec
  | 0 => [⟨-1,0,1⟩,⟨-1,0,-1⟩,⟨0,-1,1⟩,⟨0,-1,-1⟩]
  | 1 => [⟨1,0,2⟩,⟨1,0,-2⟩,⟨0,1,2⟩,⟨0,1,-2⟩,⟨2,-1,0⟩,⟨-1,2,0⟩]
  | 2 => [⟨2,-1,0⟩,⟨-1,2,0⟩,⟨-1,0,1⟩,⟨0,-1,1⟩]
  | 3 => [⟨2,-1,0⟩,⟨-1,2,0⟩,⟨-1,0,-1⟩,⟨0,-1,-1⟩]
  | 4 => [⟨1,0,1⟩,⟨-2,0,-1⟩,⟨2,-1,0⟩,⟨0,1,2⟩]
  | 5 => [⟨0,1,1⟩,⟨0,-2,-1⟩,⟨-1,2,0⟩,⟨1,0,2⟩]
  | 6 => [⟨1,0,-1⟩,⟨-2,0,1⟩,⟨2,-1,0⟩,⟨0,1,-2⟩]
  | _ => [⟨0,1,-1⟩,⟨0,-2,1⟩,⟨-1,2,0⟩,⟨1,0,-2⟩]

def face (c i : Nat) : Vec := (patch c).getD (i%8) ((patch c).getD 0 unitA)

def turn (R : Mat) : Mat :=
  ⟨⟨R.a.x,R.b.x,R.c.x⟩,⟨R.a.y,R.b.y,R.c.y⟩,⟨R.a.z,R.b.z,R.c.z⟩⟩
def sys : Rule := ⟨3,⟨1,1,1⟩,trit,fun i => turn (trit i),face,⟨0,0,1⟩,⟨0,0,1⟩,1⟩
def roof (t : ℕ) : ℤ := 450000000000*3^(t/3)*(if t%3=0 then 20 else if t%3=1 then 28 else 41)
def sp : Speed := ⟨5,3,18,by decide,by decide⟩
def Pass (d s : ℤ) := 0 < d ∧ (d ≤ s ∨ d ≤ -s)

def Angle (a b e : ℤ) : Prop :=
  Pass (a+e) (a-b-e) ∨ Pass (a-e) (a-b+e) ∨
  Pass (b+e) (b-a-e) ∨ Pass (b-e) (b-a+e) ∨
  Pass (-a-b) (b-a+e) ∨ Pass (-a-b) (b-a-e)
def H (v : Vec) := Angle v.x v.y v.z
def J (v : Vec) : Vec := ⟨v.y,v.x,v.z⟩
def K (v : Vec) : Vec := ⟨v.y,v.x,-v.z⟩
def shade (v : Vec) : ℕ :=
  if 0<v.x then if v.x<v.z then 2 else if v.x< -v.z then 3 else 1
  else if -v.x<v.z then 4 else if -v.y<v.z then 5 else if v.z<v.x then 6 else if v.z<v.y then 7 else 0
set_option maxHeartbeats 2400000 in
lemma basic {a b e : ℤ} (x : a%3≠0) (y : b%3≠0) (z : e%3=0) (g : ¬Angle a b e) :
    let v : Vec := ⟨a,b,e⟩
    shade v<8 ∧ shade (K v)=flipC (shade v) ∧ shade (J v)=revC (shade v) ∧
    ∀ i,0<dot (face (shade v) i) v := by
  unfold Angle Pass at g
  dsimp only [shade,J,K]
  split_ifs <;> try omega
  all_goals
    refine ⟨by decide,by decide,by decide,?_⟩
    intro i
    unfold face
    have hi := Nat.mod_lt i (show 0<8 by decide)
    interval_cases i%8 <;> norm_num [dot,patch,List.getD] <;> omega
variable {m u : ℤ}
abbrev Frm (m u : ℤ) := { v : Vec // Q sys.wt v=m ∧ v.x%3=u%3 ∧ v.y%3=u%3 ∧ v.z%3=0 }
def A (i : Frm m u) : Frm m u :=
  ⟨K i,by simp [K,sys,Q,dot,mu] at *;have h:=i.prop;simp [sys,Q,dot,mu] at h; exact ⟨by linarith,h.2.2.1,h.2.1,by omega⟩⟩
def Bk (i : Frm m u) : Frm m u :=
  ⟨J i,by have h:=i.prop;simp [J,sys,Q,dot,mu] at h ⊢;exact ⟨by linarith,h.2.2.1,h.2.1,h.2.2.2⟩⟩
def edge (i : Frm m u) (d : ℕ) (j : Frm m u) :=
  d<3 ∧ act (trit d) i=sm 3 j
lemma move (r : u%3≠0) (i : Frm m u) : ∃ d j,edge i d j := by
  obtain ⟨⟨a,b,e⟩,f,x,y,z⟩ := i
  simp [sys,Q,dot,mu] at f x y z
  let s := 2*((a-b+e)/3)
  have hs : 3*s=2*(a-b+e) := by unfold s;omega
  have n : (a-s)^2+(b+s)^2+(s-e)^2=m := by
    linear_combination f+s*hs
  have q : s%3=0 ∨ s%3=(-b)%3 ∨ s%3=a%3 := by omega
  rcases q with q|q|q
  · refine ⟨0,⟨⟨a-s,b+s,s-e⟩,?_,?_,?_,?_⟩,by decide,?_⟩
    all_goals simp [sys,Q,dot,mu,trit,act,sm,Vec.mk.injEq] <;> first | omega | linarith only [n]
  · refine ⟨1,⟨⟨e-s,s-a,b+s⟩,?_,?_,?_,?_⟩,by decide,?_⟩
    all_goals simp [sys,Q,dot,mu,trit,act,sm,Vec.mk.injEq] <;> first | omega | linarith only [n]
  · refine ⟨2,⟨⟨-b-s,s-e,s-a⟩,?_,?_,?_,?_⟩,by decide,?_⟩
    all_goals simp [sys,Q,dot,mu,trit,act,sm,Vec.mk.injEq] <;> first | omega | linarith only [n]
variable {i j k : Frm m u} {d e : ℕ}
lemma vext {v w : Vec} (a : v.x=w.x) (b : v.y=w.y) (c : v.z=w.z) : v=w := by cases v;cases w;simp_all
set_option maxHeartbeats 1000000 in
lemma unique (r : u%3≠0) (h : edge i d j) (g : edge i e k) : d=e ∧ j=k := by
  obtain ⟨a,b⟩ := h
  obtain ⟨c,l⟩ := g
  have x := i.prop.2
  have y := j.prop.2
  have z := k.prop.2
  suffices eq : d=e by
    subst e
    have s := b.symm.trans l
    simp [sm] at s
    exact ⟨rfl,Subtype.ext (by apply vext <;> omega)⟩
  interval_cases d <;> interval_cases e <;> first | rfl | simp [trit,act,sm,dot] at b l;omega
lemma reflect (h : edge i d j) : edge (A i) (flipD d) (A j) ∧ edge (Bk j) d (Bk i) ∧
    act (sys.V d) j=sm 3 i := by
  obtain ⟨a,b⟩ := h
  interval_cases d <;> simp [edge,A,Bk,J,K,sys,turn,flipD,trit,act,sm,dot] at b ⊢ <;> omega
lemma walks (s : Scheme) (sb : s.both=true) (r : u%3≠0) (h : ∀ i : Frm m u,¬H i) :
    ∃ (t : Track (Frm m u)) (o : Orbit sys t m), (∀ i,o.v i=i) ∧ Nonempty (Sym t s) := by
  choose d f e using move (m:=m) r
  have g (i : Frm m u) := reflect (e i)
  have ur (i : Frm m u) := unique r (e _) (g i).2.1
  have ul (i : Frm m u) := unique r (e _) (g i).1
  have j (i : Frm m u) := basic (a:=i.val.x) (b:=i.val.y) (e:=i.val.z)
    (by rw [i.prop.2.1];exact r) (by rw [i.prop.2.2.1];exact r) i.prop.2.2.2 (h i)
  let p : Equiv.Perm (Frm m u) := ⟨f,fun i => Bk (f (Bk i)),
    fun i => by dsimp only;rw [(ur i).2];rfl,fun i => (ur (Bk i)).2⟩
  let t : Track (Frm m u) := ⟨p,fun i => shade i,d,fun i => (j i).1,fun i => (e i).1⟩
  have u0 (i : Frm m u) : (3:ℤ)∣dot sys.r i := by
    simp [sys,dot,Int.dvd_iff_emod_eq_zero,i.prop.2.2.2]
  refine ⟨t,⟨Subtype.val,Subtype.val_injective,fun i => i.prop.1,fun i => (e i).2,fun i => (g i).2.2,
    fun i => (j i).2.2.2,u0,u0,by norm_num [sys],by decide,by unfold Pos;decide⟩,fun _ => rfl,⟨?_⟩⟩
  exact ⟨⟨A,A,fun i => Subtype.ext (by simp [A,K]),fun i => Subtype.ext (by simp [A,K])⟩,
    ⟨Bk,Bk,fun _ => rfl,fun _ => rfl⟩,fun i => Subtype.ext (by simp [A,K]),fun _ => rfl,fun _ => rfl,
    fun i => (ul i).2.symm,fun i => (ur i).2,fun i => (j i).2.1,fun i => (j i).2.2.1,
    fun i => by rw [Scheme.mu,sb];exact (ul i).1,fun i => (ur i).1⟩
def pattern (b : Bool) (w : Vec) :=
  w.x%3=(if b then 2 else 1) ∧ w.y%3=(if b then 1 else 2) ∧ w.z%3=2
lemma period3 (b : Bool) (M : ℕ → Mat) (e : ∀ i,∃ d<3,M i=(if b then trit d else turn (trit d))) (k) :
    pattern b (slide M ⟨0,0,1⟩ (k+1)) := by
  induction k with
  | zero =>
    obtain ⟨d,h,r⟩ := e 0
    change pattern b (lin ⟨0,0,1⟩ (M 0))
    rw [r]
    cases b <;> interval_cases d <;> unfold pattern <;> decide
  | succ k ih =>
    obtain ⟨d,h,r⟩ := e (k+1)
    change pattern b (lin (slide M ⟨0,0,1⟩ (k+1)) (M (k+1)))
    rw [r]
    generalize slide M _ (k+1)=v at ih ⊢
    cases b <;> interval_cases d <;> norm_num [pattern,lin,trit,turn,add,sm] at ih ⊢ <;> omega
lemma poles : Poles sys := by
  refine ⟨by decide,?_⟩
  rintro w v a b (_|_|k) l u
  · omega
  · omega
  have h (x : ℕ) : ∃ d<3,trit x=trit d := by
    refine ⟨min 2 x,by omega,?_⟩
    cases x with
    | zero => rfl
    | succ m => cases m <;> rfl
  have ww : pattern false (west sys w a (k+2)) := by
    refine period3 false (fun i => turn (trit (tr w (a+(k+1)-(i+1))))) ?_ k
    intro i
    obtain ⟨d,h,u⟩ := h (tr w (a+(k+1)-(i+1)))
    exact ⟨d,h,congrArg turn u⟩
  have vv : pattern true (east sys v b (k+2)) := by
    exact period3 true (fun i => trit (tr v (b+(k+1)-(i+1)))) (fun i => h _) k
  have c := Int.emod_eq_zero_of_dvd u.1
  dsimp only [vc] at c
  rw [show sys.p=(3:ℤ) from rfl,Int.sub_emod,Int.mul_emod,Int.mul_emod (west sys w a (k+2)).z,ww.2.1,ww.2.2,vv.2.1,vv.2.2] at c
  contradiction
def fct (D : ℤ) : ℤ := if D%4=3 then 2 else 1
lemma idn (v : Vec) : Q sys.wt v=N v := by simp [sys,Q,mu,N,dot]
lemma par4 (a : ℤ) : a^2%4=a%2 := by
  rw [sq,Int.mul_emod]
  have l : a%4=0 ∨ a%4=1 ∨ a%4=2 ∨ a%4=3 := by omega
  rcases l with l|l|l|l <;> rw [l] <;> norm_num <;> omega
lemma par3 (a : ℤ) : a%3=0 ∧ a^2%3=0 ∨ a%3≠0 ∧ a^2%3=1 := by
  rw [sq,Int.mul_emod]
  have l : a%3=0 ∨ a%3=1 ∨ a%3=2 := by omega
  rcases l with l|l|l <;> rw [l] <;> decide
lemma par (v : Vec) : (N v)%4=v.x%2+v.y%2+v.z%2 := by
  simp only [N,dot,← sq]
  have := par4 v.x
  have := par4 v.y
  have := par4 v.z
  omega
lemma local3 (r : u%3≠0) {t : Track (Frm m u)} (o : Orbit sys t m) (k : ∀ i,o.v i=i)
    (b : Table) : Nonempty (Local o b (fct m) 1) := by
  refine ⟨⟨fun _ => 0,fun _ => by decide,?_,?_⟩⟩
  · intro i j _
    rw [k,k,idn]
    have x := i.prop.2
    have y := j.prop.2
    simp only [N,add,dot,← sq]
    have a := par3 (i.val.x+j.val.x)
    have b := par3 (i.val.y+j.val.y)
    have c := par3 (i.val.z+j.val.z)
    change ¬(3:ℤ) ∣ _
    omega
  intro i j q _ x y div
  unfold fct
  split
  · rename_i h
    apply IsRelPrime.mul_dvd _ _ div
    · rw [← pow_add]
      apply IsRelPrime.pow_right
      exact (show Prime (2:ℤ) by decide).irreducible.isRelPrime_iff_not_dvd.mpr (by change ¬(2:ℤ)∣3;decide)
    have a := par (o.v i)
    have c := par (o.v j)
    rw [← idn,o.norm] at a c
    unfold dot sub;dsimp
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right (by omega) _) (dvd_mul_of_dvd_right (by omega) _))
      (dvd_mul_of_dvd_right (by omega) _)
  simpa using div
end EvenNet
open Ham (cyc cyc_mag)
open Ham.Rows (total congruent Maximal)
namespace EvenNet
lemma finiteNorm {β : Type} {p : Vec} (pos : Pos p) (v : β → Vec) (inj : Function.Injective v)
    (n : ℤ) (e : ∀ i,Q p (v i)=n) : Finite β := by
  let P := Set.Icc (-n) n
  have one (a b : ℤ) (h : 0<b) (l : b*a*a≤n) : a∈P := by
    have t : a*a ≤ b*a*a := by nlinarith [mul_nonneg (show 0≤b-1 by omega) (sq_nonneg a)]
    have s := t.trans l
    change -n≤a ∧ a≤n
    constructor <;> by_contra r <;> nlinarith
  have val (i : β) : (v i).x∈P ∧ (v i).y∈P ∧ (v i).z∈P := by
    have h := e i
    obtain ⟨x,y,z⟩ := pos
    simp only [Q,dot,mu] at h
    refine ⟨one _ _ x ?_,one _ _ y ?_,one _ _ z ?_⟩
    all_goals nlinarith [mul_nonneg x.le (sq_nonneg (v i).x),mul_nonneg y.le (sq_nonneg (v i).y),
        mul_nonneg z.le (sq_nonneg (v i).z)]
  haveI : Finite P := Set.finite_Icc _ _
  let f : β → P × P × P := fun i => (⟨_,(val i).1⟩,⟨_,(val i).2.1⟩,⟨_,(val i).2.2⟩)
  apply Finite.of_injective f
  intro i j h
  simp [f] at h
  exact inj (vext h.1 h.2.1 h.2.2)
instance : Finite (Frm m u) :=
  finiteNorm (p:=sys.wt) (by unfold Pos;decide) Subtype.val Subtype.val_injective m fun i => i.prop.1
def sg (b : Bool) (x : ℤ) := if b then -x else x
def varied (v : Vec) (i j : Bool) := (⟨sg i v.x,sg j v.y,v.z⟩ : Vec)
def rot (v : Vec) (k : Fin 3) := if k=0 then v else if k=1 then cyc v else cyc (cyc v)
abbrev Tag := Bool × Bool × Fin 3
def variant (a : Frm m u × Tag) := rot (varied a.1 a.2.1 a.2.2.1) a.2.2.2
lemma orient (r : u%3≠0) (h : m%3=2) (v : Vec) (n : N v=m) :
    ∃ a : Frm m u × Tag,variant a=v := by
  have aux (x y z : ℤ) (e : x^2+y^2+z^2=m) (f : z%3=0) :
      ∃ a : Frm m u,∃ i j,varied a i j=⟨x,y,z⟩ := by
    have := par3 x
    have := par3 y
    have := par3 z
    have sign (b : ℤ) (t : b%3≠0) : ∃ i,(sg i b)%3=u%3 := by
      by_cases s : b%3=u%3
      · exact ⟨false,s⟩
      exact ⟨true,show (-b)%3=u%3 by omega⟩
    obtain ⟨i,hi⟩ := sign x (by omega)
    obtain ⟨j,hj⟩ := sign y (by omega)
    refine ⟨⟨⟨sg i x,sg j y,z⟩,?_,hi,hj,f⟩,i,j,?_⟩
    · rw [idn]
      cases i <;> cases j <;> simp [sg,N,dot] <;> linarith only [e]
    cases i <;> cases j <;> simp [varied,sg]
  obtain ⟨x,y,z⟩ := v
  simp only [N,dot,← sq] at n
  have := par3 x
  have := par3 y
  have := par3 z
  rcases (by omega : z%3=0 ∨ x%3=0 ∨ y%3=0) with e|e|e
  · obtain ⟨a,i,j,q⟩ := aux x y z n e
    exact ⟨(a,i,j,0),q⟩
  · obtain ⟨a,i,j,q⟩ := aux y z x (by linarith) e
    exact ⟨(a,i,j,2),congrArg (fun w => cyc (cyc w)) q⟩
  obtain ⟨a,i,j,q⟩ := aux z x y (by linarith) e
  exact ⟨(a,i,j,1),congrArg cyc q⟩
lemma sphere [Fintype (Frm m u)] (r : u%3≠0) (h : m%3=2) (W : Finset Vec) (hw : ∀ w∈W,N w=m) :
    W.card≤12*Fintype.card (Frm m u) := by
  have s : W ⊆ univ.image (@variant m u) := fun w hw' =>
    let ⟨a,g⟩ := orient r h w (hw w hw')
    mem_image.mpr ⟨a,mem_univ _,g⟩
  apply (card_le_card s).trans
  apply card_image_le.trans
  simp [Tag,mul_comm]
variable {D : ℕ} {v : Vec}
def multD (D : ℕ) := if D%4=3 then 6 else 4
lemma quota [Fintype (Frm D u)] (d : D%4=3 ∨ D%4=2)
    (r : u%3≠0) (h : (D:ℤ)%3=2) (n : N v=D) :
    Maximal v D (multD D * Fintype.card (Frm D u)) := by
  intro W g
  have p := par v
  rw [n] at p
  have l (w) (a : w∈W) := (g w a).1
  unfold multD
  split
  · rename_i h3
    have dist : Disjoint W (W.image neg) := by
      rw [disjoint_left]
      intro w hw hz
      obtain ⟨z,j,rfl⟩ := mem_image.mp hz
      have f (w) (b : w∈W) := (g w b).2.2.2.2 (by omega) (by omega) (by omega)
      have e := f z j
      have a := f _ hw
      simp only [Ham.Rows.total,neg,sm] at e a
      omega
    have j := sphere r h (W ∪ W.image neg) (by
      intro w hw
      rcases mem_union.mp hw with m|m
      · exact l _ m
      obtain ⟨z,b,rfl⟩ := mem_image.mp m
      rw [← l z b];simp [N,dot,neg,sm])
    rw [card_union_of_disjoint dist,card_image_of_injective _ (by intro a b e;cases a;cases b;simp [neg,sm] at e ⊢;exact e)] at j
    omega
  have fi : Function.Injective cyc := by
    rintro ⟨a,b,c⟩ ⟨x,y,z⟩
    simp [cyc,and_comm,and_left_comm]
  have far (w) (a : w∈W) (b : cyc w∈W) : False := by
    obtain ⟨x,y,z,_⟩ := (g _ a).2
    obtain ⟨i,j,k,_⟩ := (g _ b).2
    dsimp [cyc] at i j k
    omega
  let F := W.image cyc
  let G := F.image cyc
  have d1 : Disjoint W F := by
    rw [disjoint_left]
    intro w a b
    obtain ⟨z,f,rfl⟩ := mem_image.mp b
    exact far z f a
  have d2 : Disjoint (W ∪ F) G := by
    rw [disjoint_left]
    intro w a b
    obtain ⟨z,i,rfl⟩ := mem_image.mp b
    obtain ⟨y,j,rfl⟩ := mem_image.mp i
    rcases mem_union.mp a with a|a
    · exact far _ a j
    obtain ⟨b,k,e⟩ := mem_image.mp a
    exact far _ j (fi e ▸ k)
  have j := sphere r h ((W ∪ F) ∪ G) (by
    intro w hw
    simp only [G,F,mem_union,mem_image] at hw
    rcases hw with (a|⟨y,a,rfl⟩)|⟨_,⟨y,a,rfl⟩,rfl⟩ <;> simpa only [cyc_mag] using l _ a)
  rw [card_union_of_disjoint d2,card_union_of_disjoint d1] at j
  simp only [G,F,card_image_of_injective _ fi] at j
  omega
end EvenNet
namespace Levels
def lo : ℕ := 9000000000000
lemma logLo {x : ℝ} (h : lo≤x) : 29≤log x := by
  have e := log_le_log (by norm_num : (0:ℝ)<2^42) (show (2:ℝ)^42≤x by exact le_trans (by norm_num [lo]) h)
  rw [log_pow] at e
  norm_num at e
  linarith [Real.log_two_gt_d9]
structure Grid (A : ℕ → ℕ) (p d : ℕ) (s : Speed) : Prop where
  start : A 0 = lo
  mono : Monotone A
  step : ∀ j,A (j+6)=A j*p^2
  big : 1 < p
  gain : s.a^2*(290+2*d) ≤ s.b^2*(p*290)
  lg : Real.log (p:ℝ) ≤ (d:ℝ)/10
variable {A : ℕ → ℕ} {p d E j k : ℕ} {s : Speed}
lemma shift (g : Grid A p d s) (i k : ℕ) : A (i+6*k)=A i*(p^k)^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,←add_assoc,g.step,ih,pow_succ];ring
lemma cover (g : Grid A p d s) (h : lo≤E) :
    ∃ j k : ℕ, j<42 ∧ (k=0 ∨ Bins.tail j=true) ∧ A j*(p^k)^2≤E ∧ E<A (j+1)*(p^k)^2 := by
  have e : ∃ n,A n>E := by
    obtain ⟨n,_,hn⟩ := exists_nat_pow_near ((by decide : 1≤lo).trans h) g.big
    refine ⟨0+6*(n+1),?_⟩
    rw [shift g,g.start]
    exact hn.trans_le ((Nat.le_pow (by decide : 0<2)).trans (Nat.le_mul_of_pos_left _ (by decide : 0<lo)))
  have i := Nat.find_spec e
  have u : Nat.find e≠0 := by intro a;rw [a,g.start] at i;omega
  obtain ⟨n,eq⟩ := Nat.exists_eq_succ_of_ne_zero u
  rw [eq] at i
  have b := le_of_not_gt (Nat.find_min e (show n<Nat.find e by omega))
  by_cases j : n<36
  · exact ⟨n,0,by omega,.inl rfl,by simpa using b,by simpa using i⟩
  let k := (n-36)/6
  let r := 36+(n-36)%6
  have q : n=r+6*k := by unfold k r;omega
  refine ⟨r,k,by unfold r;omega,.inr (by unfold Bins.tail;dsimp [r];simp),?_,?_⟩
  · rwa [←shift g,←q]
  rwa [← shift g,show r+1+6*k=n+1 by omega]
def bits (A : ℕ → ℕ) (j : ℕ) := (A (j+1)).log2+1
def rate (A : ℕ → ℕ) (j : ℕ) : ℕ := 7*bits A j
def check (A : ℕ → ℕ) (x M a b : ℕ) :=
  allN 42 fun j => decide (A (j+1)≤2^bits A j ∧ 290≤rate A j ∧
    (rate A j * b * readAt j x * M)^2 ≤ A j * (10*a*32768)^2)
lemma decay (g : Grid A p d s) (r k : ℕ) (h : 290≤r) :
    (s.a^k)^2*(r+2*d*k) ≤ (s.b^k)^2*p^k*r := by
  induction k with
  | zero => simp
  | succ k ih =>
    let y := r+2*d*k
    have w : 290≤y := h.trans (Nat.le_add_right _ _)
    have f : s.a^2*(y+2*d) ≤ s.b^2*p*y := by
      have a := Nat.mul_le_mul_right y g.gain
      nlinarith only [a,Nat.mul_le_mul_left (s.a^2*(2*d)) w]
    calc
      _ = (s.a^k)^2*(s.a^2*(y+2*d)) := by unfold y;rw [pow_succ];ring
      _ ≤ (s.a^k)^2*(s.b^2*p*y) := Nat.mul_le_mul_left _ f
      _ = (s.a^k)^2*y*(s.b^2*p) := by ring
      _ ≤ ((s.b^k)^2*p^k*r)*(s.b^2*p) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ,pow_succ];ring
lemma logcap (g : Grid A p d s) (h : lo≤E) (u : E<A (j+1)*(p^k)^2)
    (v : A (j+1)≤2^bits A j) : 10*log E ≤ (↑(rate A j+2*d*k):ℝ) := by
  have q := u.trans_le (Nat.mul_le_mul_right _ v)
  have e : 0<E := lt_of_lt_of_le (by decide : 0<lo) h
  have p0 : (0:ℝ)<p := Nat.cast_pos.mpr (by have := g.big;omega)
  have f := log_le_log (Nat.cast_pos.mpr e : (0:ℝ)<E) (show (E:ℝ) ≤ 2^bits A j*((p:ℝ)^k)^2 by exact_mod_cast q.le)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at f
  unfold rate
  push_cast at *
  nlinarith only [f,mul_le_mul_of_nonneg_left g.lg (Nat.cast_nonneg k : (0:ℝ)≤k),
    mul_le_mul_of_nonneg_left (show log 2≤7/10 by linarith [Real.log_two_lt_d9]) (Nat.cast_nonneg (bits A j) : (0:ℝ)≤_)]
lemma upper {x M a b F : ℕ} (g : Grid A p d s) (h : lo≤E) (t : check A x M a b=true)
    (l : ∀ j k : ℕ, j<42 → (k=0 ∨ Bins.tail j=true) → E<A (j+1)*(p^k)^2 →
      2*F*(128^2*(s.b^k)^2) ≤ readAt j x*((s.a^k)^2*M)) :
    (b:ℝ)*F*log E≤(a:ℝ)*√E := by
  obtain ⟨j,k,hj,z,le,lt⟩ := cover g h
  obtain ⟨v,w,r⟩ := of_decide_eq_true (all_ok t j hj)
  have gt := decay g _ k w
  have q := l j k hj z lt
  let c := rate A j+2*d*k
  have f : 32768*F*(b*c) ≤ rate A j*b*readAt j x*M*p^k := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos (pow_pos s.good k) 2)
    calc
      _ = 2*F*(128^2*(s.b^k)^2)*(b*c) := by ring
      _ ≤ readAt j x*((s.a^k)^2*M)*(b*c) := Nat.mul_le_mul_right _ q
      _ = (s.a^k)^2*c*(b*readAt j x*M) := by ring
      _ ≤ ((s.b^k)^2*p^k*rate A j)*(b*readAt j x*M) := Nat.mul_le_mul_right _ gt
      _ = _ := by ring
  have r2 : (32768*F*(b*c))^2 ≤ E*(10*a*32768)^2 := calc
    _ ≤ (rate A j*b*readAt j x*M*p^k)^2 := Nat.pow_le_pow_left f _
    _ = (rate A j*b*readAt j x*M)^2*(p^k)^2 := mul_pow _ _ _
    _ ≤ A j*(10*a*32768)^2*(p^k)^2 := Nat.mul_le_mul_right _ r
    _ = A j*(p^k)^2*(10*a*32768)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ le
  have r3 : 32768*(F:ℝ)*(b*c)≤√E*(10*a*32768) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow (√E),sq_sqrt (by positivity)]
    exact_mod_cast r2
  have ll : 10*log E ≤ c := logcap g h lt v
  nlinarith only [r3,mul_le_mul_of_nonneg_left ll (show 0≤(b:ℝ)*F by positivity)]
structure Verified (R : Rule) (g : Machine) (z : Scheme) (s : Speed) (b : Table) (A : ℕ → ℕ) (M a c : ℕ) : Prop where
  large : 1≤z.h
  covers : ∃ ban k,∀ i<limit z,g.audit R ban k 0 (4*i) (root i) 8193=true
  steady : g.steady s=true
  total : ∃ x,g.pool z (g.charge R z s b)=x ∧ x<B^43 ∧ check A x M a c=true
lemma conclusion [Fintype α] {C : ℤ} {M a c} {mach : Machine} (o : Orbit R t D)
    (q : Sym t z) (pl : Poles R) (l : Local o b f M)
    (u : Verified R mach z s b A M a c) (lt : ∀ i,t.s i<limit z)
    (g : Grid A p d s) (rp : R.p=p) (h : lo≤E)
    (hf : 0<f) (hc : 0<C) (rel : C*D=f^2*E)
    (eq : ∀ i,C*b.cap i=4*A i) :
    (c:ℝ)*Fintype.card α*log E≤(a:ℝ)*√E := by
  obtain ⟨z1,⟨ban,n,hb⟩,st,x,x1,x2,x3⟩ := u
  apply upper g h x3
  intro j k hj t1 t2
  refine Machine.bound o q pl l ⟨hf,?_,?_,?_,hj,t1⟩ ⟨ban,n,fun i => hb _ (lt i)⟩ st z1 lt x1 x2
  · intro i j h
    apply le_of_mul_le_mul_left _ hc
    rw [eq,eq]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast g.mono h) (by decide)
  · intro i
    apply mul_left_cancel₀ hc.ne'
    rw [eq,←mul_assoc,eq,rp,g.step,pow_one]
    push_cast;ring
  apply le_of_mul_le_mul_left _ hc
  rw [rp]
  have y : (E:ℤ)≤(A (j+1):ℤ)*((p:ℤ)^k)^2 := by exact_mod_cast t2.le
  linear_combination 4*rel + (f^2*((p:ℤ)^k)^2)*(eq (j+1)).symm + 4*f^2*y

def boxes (p r w i : ℕ) : ℕ :=
  450000000000*p^(i/3)*(if i%3=0 then 20 else if i%3=1 then r else w)
lemma table {r w} (pr : 1<p) (hr : 20≤r) (hw : r≤w) (hp : w≤20*p)
    (hc : s.a^2*(290+2*d) ≤ s.b^2*(p*290)) (hl : log p≤(d:ℝ)/10) : Grid (boxes p r w) p d s := by
  refine ⟨by simp [boxes,lo],?_,?_,pr,hc,hl⟩
  · apply monotone_nat_of_le_succ
    intro i
    unfold boxes
    by_cases a : i%3=2
    · rw [if_neg (by omega),if_neg (by omega),if_pos (by omega),show (i+1)/3=i/3+1 by omega,pow_succ]
      exact (Nat.mul_le_mul_left _ hp).trans (le_of_eq (by ring))
    rw [show (i+1)/3=i/3 by omega]
    apply Nat.mul_le_mul_left
    split_ifs <;> omega
  intro i
  unfold boxes
  rw [show (i+6)/3=i/3+2 by omega,show (i+6)%3=i%3 by omega,pow_add]
  ring
end Levels
open Levels
namespace EvenNet
lemma grid : Grid (boxes 3 28 41) 3 11 sp :=
  table (by decide) (by decide) (by decide) (by decide) (by decide)
    (by norm_num;linarith [Real.log_three_lt_d9])
def energy (D : ℕ) := if D%4=3 then D else 4*D
lemma key {D : ℕ} {u : ℤ} (hd : D%4=3 ∨ D%4=2) (hl : lo≤energy D)
    (h3 : D%3=2) (hu : u%3≠0)
    {g z b} (v : Verified sys g z sp b (boxes 3 28 41) 1 19 40)
    (bz : z.both=true) (bc : b.cap=roof)
    (lower : ∀ c, (∀ w : Vec,N w=D → Maximal w D c) →
      19/5*√D < c*log (4*D:ℕ)) :
    ∃ i : Frm D u,H i := by
  classical
  by_contra! no
  letI := Fintype.ofFinite (Frm D u)
  obtain ⟨t,o,k,⟨s⟩⟩ := walks z bz hu no
  obtain ⟨l⟩ := local3 hu o k b
  have w : 4*(D:ℤ)=fct D^2*energy D := by
    unfold fct energy;split_ifs <;> push_cast <;> first | omega | ring
  have e (i) : 4*b.cap i=4*boxes 3 28 41 i := by
    rw [bc];unfold roof boxes
    split_ifs <;> norm_cast
  have a := conclusion o s poles l v (by intro i;unfold limit;rw [bz];exact t.lt _) grid rfl hl
    (by unfold fct;split <;> decide) (show (0:ℤ)<4 by decide) w e
  have j := lower (multD D * Fintype.card (Frm D u)) (fun _ => quota hd hu (by omega))
  have q : 0<D := by omega
  have m := Real.sqrt_nonneg (D:ℝ)
  unfold energy at hl a
  unfold multD at j
  split at hl
  next f =>
    rw [if_pos f] at a j
    have r := logLo (show (lo:ℝ) ≤ D by exact_mod_cast hl)
    rw [Nat.cast_mul 4 D, log_mul (by norm_num) (by positivity)] at j
    have b4 := Real.log_two_lt_d9
    have g4 : log 4≤2 := by rw [show (4:ℝ)=2^2 by norm_num,log_pow];norm_num;linarith
    push_cast at a j
    nlinarith only [a,j,m,mul_le_mul_of_nonneg_left (show log 4≤log D/3 by linarith)
      (Nat.cast_nonneg (Fintype.card (Frm D u)) : (0:ℝ)≤_)]
  next f =>
    rw [if_neg f] at a j
    rw [Nat.cast_mul,Real.sqrt_mul (by positivity),show √(↑(4:ℕ):ℝ)=2 by norm_num] at a
    push_cast at a j
    linarith
end EvenNet
namespace Machine
def piece (g : Machine) (z : Scheme) (F : Quad → ℕ → ℕ)
    (k n : ℕ) (part : ℕ → ℕ) (i : ℕ) : ℕ :=
  Nat.rec 0 (fun b u => u+
    g.cost z (fun w q => if part w.a%n=i then
      g.cost z F (z.h+1-k) (32^(k+1)) w q else 0) k 32 (start b) (root b)) (limit z)
def collectN (n : ℕ) (S : ℕ → ℕ) : ℕ := Nat.rec 0 (fun i a => a+S i) n
lemma splitSum {g : Machine} {z : Scheme} (F : Quad → ℕ → ℕ) {k n : ℕ} (part : ℕ → ℕ) (S : ℕ → ℕ)
    (hk : k≤z.h+1) (hn : 0<n)
    (h : ∀ i : ℕ,i<n → g.piece z F k n part i=S i) :
    g.pool z F=collectN n S := by
  let f (i) := fun w : Quad => fun q =>
    if part w.a%n=i then g.cost z F (z.h+1-k) (32^(k+1)) w q else 0
  have e (l : ℕ) (hl : l≤k) (w q) :
      ∑ i∈range n,g.cost z (f i) l (32^(k+1-l)) w q =
        g.cost z F (z.h+1-k+l) (32^(k+1-l)) w q := by
    induction l generalizing w q with
    | zero =>
      change ∑ i∈range n,f i w q=_
      simp [f, Nat.mod_lt _ hn]
    | succ l ih =>
      rw [← Nat.add_assoc]
      simp only [costS]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      have u := ih (by omega) (w.push z (32^(k+1-(l+1))) (g.arc q i%32)) (g.arc q i/32)
      rw [show k+1-l=k+1-(l+1)+1 by omega,pow_succ] at u
      exact u
  rw [poolS,collectN,rsum,←sum_congr rfl (fun i hi => h i (mem_range.mp hi))]
  unfold piece
  simp only [rsum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simpa only [show k+1-k=1 by omega, pow_one,Nat.sub_add_cancel hk] using (e k le_rfl (start i) (root i)).symm
end Machine
end Beam
end PowerEight.Fan
namespace PowerEight.Fan
namespace Beam
open EvenNet
structure Atlas where
  q : ℕ
  p : Vec
  a : ℤ
  b : ℤ
  code : ℕ → ℕ
namespace Atlas
def line (F : Atlas) (i : ℕ) : Vec :=
  let k : ℤ := i
  let x := F.p.y*k^2
  if i=F.q then ⟨1,F.a,F.b⟩
  else ⟨1+x,(x-1)*F.a-2*F.p.y*k*F.b,(x-1)*F.b+2*k*F.a⟩
def split (F : Atlas) (D : ℤ) := ∃ k : ℤ,(F.q:ℤ)∣k^2+F.p.x*F.p.y*D
def conic (F : Atlas) := (F.q:ℤ)∣F.p.y+F.p.x*F.a^2+F.p.x*F.p.y*F.b^2
lemma algebra {K : Type} [Field K] (a b u v x y z r : K)
    (d : v+u*a^2+u*v*b^2=0)
    (e : r^2+u*v*(u*x^2+v*y^2+z^2)=0)
    (nu : u≠0) (nv : v≠0) :
    x+a*y+b*z=0 ∨ ∃ i : K,(1+v*i^2)*x+((v*i^2-1)*a-2*v*i*b)*y+((v*i^2-1)*b+2*i*a)*z=0 := by
  by_cases h : x+a*y+b*z=0
  · exact Or.inl h
  let L := x+a*y+b*z
  let J := a*z-v*b*y
  have t : u*v*L≠0 := mul_ne_zero (mul_ne_zero nu nv) h
  let i := (r-u*J)/(u*v*L)
  have m : u*v*L*i=r-u*J := mul_div_cancel₀ _ t
  refine Or.inr ⟨i,?_⟩
  apply (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero t nu)
  have q := congrArg (fun w => (w+u*J)^2) m
  unfold L J at q
  linear_combination q + e - u*(z^2+v*y^2)*d

variable {F : Atlas}
lemma cover (hp : F.q.Prime) (h : F.conic) (hz : F.p.z=1)
    (x : ¬ (F.q:ℤ)∣F.p.x) (u : ¬ (F.q:ℤ)∣F.p.y) (v : Vec) (d : F.split (Q F.p v)) :
    ∃ i≤F.q,(F.q:ℤ)∣dot (F.line i) v := by
  let : Fact F.q.Prime := ⟨hp⟩
  obtain ⟨r,e⟩ := d
  have a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ F.q).mpr h
  have b := (ZMod.intCast_zmod_eq_zero_iff_dvd _ F.q).mpr e
  rw [show Q F.p v=F.p.x*v.x^2+F.p.y*v.y^2+v.z^2 by simp only [Q,mu,dot,hz];ring] at b
  push_cast at a b
  rcases algebra _ _ _ _ _ _ _ _ a b (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp x)
    (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp u) with l|⟨s,l⟩
  · refine ⟨F.q,le_rfl,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
    simpa [dot,line] using l
  refine ⟨s.val,(ZMod.val_lt s).le,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
  simpa [dot,line,(ZMod.val_lt s).ne,ZMod.natCast_zmod_val] using l

def parallel (q : ℤ) (a b : Vec) : Bool := decide (¬Dvd q b ∧ Dvd q (vc a b))
lemma par {q : ℤ} (p : Prime q) (a b v : Vec)
    (h : parallel q a b=true) (e : q∣dot b v) : q∣dot a v := by
  obtain ⟨f,g⟩ := of_decide_eq_true h
  have z : sm (dot a v) b=add (sm (dot b v) a) (vc (vc a b) v) := by
    simp only [sm,dot,add,vc,Vec.mk.injEq]
    exact ⟨by ring,by ring,by ring⟩
  have u : Dvd q (sm (dot a v) b) := by
    rw [z]
    exact dplus (dscale e _) ⟨dvd_sub (dvd_mul_of_dvd_left g.2.1 _) (dvd_mul_of_dvd_left g.2.2 _),
      dvd_sub (dvd_mul_of_dvd_left g.2.2 _) (dvd_mul_of_dvd_left g.1 _),
      dvd_sub (dvd_mul_of_dvd_left g.1 _) (dvd_mul_of_dvd_left g.2.1 _)⟩
  by_contra w
  exact f ⟨(p.dvd_or_dvd u.1).resolve_left w,(p.dvd_or_dvd u.2.1).resolve_left w,
    (p.dvd_or_dvd u.2.2).resolve_left w⟩

def ratio (v : Vec) (u : ℤ) : Vec := ⟨v.x/u,v.y/u,v.z/u⟩
def spin (q i : ℕ) : Mat :=
  let a : ℤ := ↑(i%20)*3-29
  let b : ℤ := ↑(i/20%20)*3-31+q%3
  let c : ℤ := (↑(i/400%19)-9)*3
  let d : ℤ := (↑(i/7600%19)-9)*3
  let u := ratio ⟨a*a+b*b-c*c-d*d,2*(b*c-a*d),2*(b*d+a*c)⟩ 4
  let v := ratio ⟨2*(b*c+a*d),a*a+c*c-b*b-d*d,2*(c*d-a*b)⟩ 4
  let w := ratio ⟨2*(b*d-a*c),2*(c*d+a*b),a*a+d*d-b*b-c*c⟩ 4
  if q%3=1 then ⟨u,v,w⟩ else ⟨u,w,neg v⟩
end Atlas
def nn (n i v : Nat) := (v >>> (n*i)) % (2^n)
end Beam
end PowerEight.Fan

namespace PowerEight
open Fan Fan.Beam
def Ordered (n : ℕ) := ∃ u v w : ℕ, u ≤ v ∧ n=w^2+2*v^2+3*u^2
namespace FilterN
structure Task where
  L : List ℕ
  a : ℕ
  step : ℕ
  witness : ℕ → Bool

def byte (a i : Nat) := (a >>> (8*i))%256

structure Jump where
  q : Nat
  inv : Nat
  count : Nat
  digits : Nat
  proof : Nat

structure Mask where
  q : Nat
  inv : Nat
  bits : Nat
  depth : Nat
  root : Nat
def fill (m : Mask) : Nat :=
  Nat.rec m.bits (fun i v => v ||| (1 <<< (((m.q - i^2%m.q)*m.root)%m.q))) m.q
def jumpValid (t : Task) (S : Nat) (m : Jump) :=
  decide (m.q ∈ t.L ∧ 1 < m.q ∧ S*m.inv%m.q=1 ∧ 0 < m.count) &&
  allN m.q (fun u =>
    let d := byte m.proof u
    decide ((d^2+t.a*(S*u))%m.q=0 ∨ (d < m.count ∧ byte m.digits d=u)))
def maskValid (t : Task) (S width : Nat) (m : Mask) :=
  decide (m.q ∈ t.L ∧ 1 < m.q ∧ S*m.inv%m.q=1 ∧ t.a*S*m.root%m.q=1 ∧
    width+m.q ≤ m.q <<< m.depth ∧ fill m=(1 <<< m.q)-1)

def jumpsValid (t : Task) : Nat → List Jump → Bool
  | _,[] => true
  | S,m::ms => jumpValid t S m && jumpsValid t (S*m.q) ms

def stride : Nat → List Jump → Nat
  | S,[] => S
  | S,m::ms => stride (S*m.q) ms

def size : List Jump → Nat
  | [] => 1
  | m::ms => m.count * size ms

def offset (m : Jump) (r i : Nat) :=
  (byte m.digits (i%m.count)+m.q-(r*m.inv)%m.q)%m.q

def base : Nat → List Jump → Nat → Nat → Nat
  | _,[],r,_ => r
  | S,m::ms,r,i => base (S*m.q) ms (r+S*offset m r i) (i/m.count)

structure Pack where
  q : Nat
  inv : Nat
  depth : Nat
  group : List Mask
def packValid (t : Task) (S w : Nat) (g : Pack) :=
  decide (1 < g.q ∧ S*g.inv%g.q=1 ∧ w+g.q ≤ g.q <<< g.depth) &&
  g.group.all (fun m => decide (g.q%m.q=0) && maskValid t S g.q m)
structure Plan where
  jumps : List Jump
  width : Nat
  masks : List Pack

def good (t : Task) (p : Plan) :=
  jumpsValid t t.step p.jumps &&
  p.masks.all (packValid t (stride t.step p.jumps) p.width)

def spread (q bits z : Nat) : Nat :=
  Nat.rec bits (fun i a => a ||| (a <<< (q <<< i))) z

def mask (L : List Mask) (x : Nat) : Nat :=
  L.foldl (fun y m => y &&& spread m.q m.bits m.depth) x
def keep (m : Pack) (r : Nat) :=
  spread m.q (mask m.group ((1 <<< m.q)-1)) m.depth >>> (r*m.inv%m.q)

def sieve (r : Nat) : List Pack → Nat → Nat
  | [],x => x
  | m::ms,x => if x=0 then 0 else sieve r ms (x &&& keep m r)

def loc (x : Nat) : Nat :=
  Nat.rec (motive:=fun _ => Nat → Nat) (fun _ => 0)
   (fun i f n =>
     let w := 1 <<< i
     let m := n >>> w
     if m=0 then f n else w + f m) 25 x

def safe (t : Task) (S r x : Nat) : Bool :=
  if x=0 then true else
    let k := loc x
    let a := x ^^^ (1 <<< k)
    let l := loc a
    t.witness (r+S*k) && (a==0 || (a == (1 <<< l) && t.witness (r+S*l)))

def line (t : Task) (p : Plan) (r i : Nat) :=
  let a := base t.step p.jumps r i
  safe t (stride t.step p.jumps) a (sieve a p.masks ((1 <<< p.width)-1))

def batch (t : Task) (p : Plan) (r start len : Nat) :=
  allN len (fun i => line t p r (start+i))

def Covers (t : Task) (p : Plan) (r start len : Nat) :=
  ∀ i, i<len → line t p r (start+i)=true

theorem part {t : Task} {p : Plan} {r start len : Nat} (h : batch t p r start len=true) :
    Covers t p r start len :=
  fun _ hi => all_ok h _ hi

theorem join {t : Task} {p : Plan} {r s a b : Nat}
    (x : Covers t p r s a) (y : Covers t p r (s+a) b) : Covers t p r s (a+b) := by
  intro i hi
  by_cases f : i<a
  · exact x i f
  · have e := y (i-a) (by omega)
    rw [show s+a+(i-a)=s+i by omega] at e
    exact e

variable {n r S i j q b w z : ℕ} {t : Task}

def Avoid (t : Task) (n : ℕ) := ∀ q ∈ t.L, ∀ d : ℕ,(d^2+t.a*n)%q ≠ 0
lemma restore (hq : 1<q) (hi : S*b%q=1) (e : n=r+S*i) :
    S*((r*b%q+i)%q) ≡ n [MOD q] := by
  have a := (Nat.mod_modEq (r*b%q+i) q).trans ((Nat.mod_modEq (r*b) q).add_right i)
  have h1 : S*b ≡ 1 [MOD q] := Nat.ModEq.symm
    (by unfold Nat.ModEq;rw [Nat.mod_eq_of_lt hq,hi])
  calc
    _ ≡ S*(r*b+i) [MOD q] := a.mul_left _
    _ = (S*b)*r+S*i := by ring
    _ ≡ 1*r+S*i [MOD q] := (h1.mul_right _).add_right _
    _ = n := by rw [one_mul,e]

lemma no_square (a : Avoid t n) (hq : q ∈ t.L) (e : S*j ≡ n [MOD q]) (d : ℕ) :
    (d^2+t.a*(S*j))%q≠0 := by
  intro h
  have E := (e.mul_left t.a).add_left (d^2)
  unfold Nat.ModEq at E
  exact a q hq d (E.symm.trans h)

lemma restore_digit (hq : 0<q) (a i : ℕ) :
    ((a%q+i)%q+q-a%q)%q=i%q := by
  let u := (a%q+i)%q
  have h : u+q-a%q+a%q=u+q := Nat.sub_add_cancel (by have := Nat.mod_lt a hq;omega)
  apply Nat.ModEq.add_right_cancel' (a%q)
  change (u+q-a%q+a%q)%q=(i+a%q)%q
  rw [h,Nat.add_mod_right,add_comm i]
  exact Nat.mod_mod _ _

lemma advance (a : Avoid t n) (e : n=r+S*i) {m : Jump} (h : jumpValid t S m=true) :
    ∃ d, d < m.count ∧ ∀ k, n=r+S*offset m r (d+m.count*k)+S*m.q*(i/m.q) := by
  simp only [jumpValid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hq,qp,hi,hc⟩,allv⟩ := h
  have hp : 0 < m.q := Nat.zero_lt_of_lt qp
  let u := (r*m.inv%m.q+i)%m.q
  have t := all_ok allv _ (show u < m.q from Nat.mod_lt _ hp)
  simp only [decide_eq_true_eq] at t
  obtain ⟨small,ok⟩ := t.resolve_left (no_square a hq (restore qp hi e) _)
  refine ⟨_,small,?_⟩
  intro k
  rw [offset,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small,ok]
  unfold u
  rw [restore_digit hp,e]
  have t := congrArg (fun j => S*j) (Nat.mod_add_div i m.q)
  linarith only [t]

lemma path (a : Avoid t n) (e : n=r+S*i) {ms : List Jump} (h : jumpsValid t S ms=true) :
    ∃ j, j<size ms ∧ ∃ k, n=base S ms r j + stride S ms*k := by
  induction ms generalizing r S i with
  | nil => exact ⟨0,by decide,i,e⟩
  | cons m ms ih =>
    rw [jumpsValid,Bool.and_eq_true] at h
    obtain ⟨d,hd,y⟩ := advance a e h.1
    obtain ⟨j,hj,k,hk⟩ := ih (y 0) h.2
    have hc : 0 < m.count := lt_of_le_of_lt (Nat.zero_le d) hd
    refine ⟨d+m.count*j,?_,k,?_⟩
    · rw [size]
      calc
        _ < m.count + m.count*j := Nat.add_lt_add_right hd _
        _ = m.count*(j+1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hj
    · have q : offset m r (d+m.count*j)=offset m r (d+m.count*0) := by
        simp only [offset,Nat.add_mul_mod_self_left]
      rw [base,q,Nat.add_mul_div_left _ _ hc,Nat.div_eq_of_lt hd,zero_add,stride]
      exact hk



variable {n r S i j q b w z : ℕ}
lemma spread_at (h : i<q <<< z) (a : b.testBit (i%q)=true) :
    (spread q b z).testBit i=true := by
  induction z generalizing i with
  | zero =>
    have g : i<q := by simpa using h
    rw [Nat.mod_eq_of_lt g] at a
    exact a
  | succ z ih =>
    change (spread q b z ||| (spread q b z <<< (q <<< z))).testBit i=true
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
    rcases lt_or_ge i (q <<< z) with t|t
    · exact .inl (ih t a)
    have f : q <<< (z+1)=2*(q <<< z) := by simp only [Nat.shiftLeft_eq,pow_succ];ring
    rw [f] at h
    refine .inr ⟨t,ih (by omega) ?_⟩
    have e : (i-(q <<< z))%q=i%q := by
      calc
        _ = (i-(q <<< z)+q*(2^z))%q := (Nat.add_mul_mod_self_left _ _ _).symm
        _ = _ := by rw [← Nat.shiftLeft_eq,Nat.sub_add_cancel t]
    rw [e]; exact a

lemma filled {m : Mask} (h : fill m=(1 <<< m.q)-1) (hi : i < m.q) :
    m.bits.testBit i=true ∨ ∃ d : ℕ,i=(m.q-d^2%m.q)*m.root%m.q := by
  have u : (fill m).testBit i=true := by
    rw [h,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq];exact hi
  suffices ∀ n : ℕ, (Nat.rec m.bits (fun r v => v ||| (1 <<< (((m.q-r^2%m.q)*m.root)%m.q))) n : ℕ).testBit i=true →
      m.bits.testBit i=true ∨ ∃ d : ℕ,i=(m.q-d^2%m.q)*m.root%m.q from this m.q u
  intro n
  induction n with
  | zero => exact fun w => .inl w
  | succ n ih =>
    intro u
    simp only [Nat.rec_add_one,Nat.testBit_or,Bool.or_eq_true] at u
    rcases u with u|u
    · exact ih u
    rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at u
    exact .inr ⟨n,u.symm⟩

lemma mask_at (a : Avoid t n) (e : S*i ≡ n [MOD q]) (hi : i<q)
    {m : Mask} (h : maskValid t S q m=true) (d : m.q∣q) :
    (spread m.q m.bits m.depth).testBit i=true := by
  obtain ⟨hq,qp,hb,hr,hw,hv⟩ := of_decide_eq_true h
  have hp : 0 < m.q := by omega
  apply spread_at (by omega)
  rcases filled hv (Nat.mod_lt (i) hp) with x|⟨d,x⟩
  · exact x
  apply (no_square a hq (((Nat.mod_modEq _ _).mul_left _).trans (e.of_dvd ‹m.q∣q›)) d _).elim
  have c : t.a*S*m.root ≡ 1 [MOD m.q] := by
    unfold Nat.ModEq;rw [Nat.mod_eq_of_lt qp,hr]
  change d^2+t.a*(S*((i)%m.q)) ≡ 0 [MOD m.q]
  rw [x]
  calc
    _ ≡ d^2+t.a*(S*((m.q-d^2%m.q)*m.root)) [MOD m.q] :=
      ((Nat.mod_modEq _ _).mul_left _|>.mul_left _).add_left _
    _ = d^2+(m.q-d^2%m.q)*(t.a*S*m.root) := by ring
    _ ≡ d^2%m.q+(m.q-d^2%m.q)*1 [MOD m.q] :=
      (Nat.mod_modEq _ _).symm.add (c.mul_left _)
    _ = m.q := by rw [mul_one,Nat.add_sub_of_le (Nat.mod_lt _ hp).le]
    _ ≡ 0 [MOD m.q] := by simp [Nat.ModEq]
lemma keep_at (a : Avoid t n) (e : n=r+S*i) (hi : i<w) {m : Pack}
    (h : packValid t S w m=true) : (keep m r).testBit i=true := by
  simp only [packValid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hq,hb,hw⟩,hv⟩ := h
  have l := Nat.mod_lt (r*m.inv) (by omega : 0 < m.q)
  rw [keep,Nat.testBit_shiftRight]
  apply spread_at (by omega)
  let k := (r*m.inv%m.q+i)%m.q
  have g : k < m.q := Nat.mod_lt _ (by omega)
  suffices ∀ (L : List Mask) x, L.all (fun z => decide (m.q%z.q=0) && maskValid t S m.q z)=true →
      Nat.testBit x k=true → (mask L x).testBit k=true by
    apply this _ _ hv
    rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq];exact g
  intro L
  induction L with
  | nil => exact fun _ _ j => j
  | cons z L ih =>
    intro x u b
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at u
    apply ih _ u.2
    rw [Nat.testBit_and,b,mask_at a (restore hq hb e) g u.1.2 (Nat.dvd_of_mod_eq_zero u.1.1)]
    rfl

lemma sieve_at (a : Avoid t n) (e : n=r+S*i) (hi : i<w)
    {L : List Pack} (h : L.all (packValid t S w)=true) {x : ℕ} (hx : x.testBit i=true) :
    (sieve r L x).testBit i=true := by
  induction L generalizing x with
  | nil => exact hx
  | cons m ms ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    have h0 : x≠0 := by intro k;rw [k,Nat.zero_testBit] at hx;contradiction
    rw [sieve,if_neg h0]
    apply ih h.2
    rw [Nat.testBit_and,hx,keep_at a e hi h.1];rfl

lemma safe_at (e : n=r+S*i) {x : ℕ} (h : safe t S r x=true) (hx : x.testBit i=true) :
    t.witness n=true := by
  have h0 : x≠0 := by intro k;rw [k,Nat.zero_testBit] at hx;contradiction
  let k := loc x
  let y := x ^^^ (1 <<< k)
  change (if x=0 then true else t.witness (r+S*k) &&
    (y==0 || (y == (1 <<< loc y) && t.witness (r+S*loc y))))=true at h
  simp only [if_neg h0,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  by_cases u : k=i
  · rw [e,←u];exact h.1
  have j : y.testBit i=true := by
    rw [show y=x ^^^ (1 <<< k) from rfl,Nat.testBit_xor,hx,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,
      decide_eq_false u];rfl
  rcases h.2 with a|⟨a,b⟩
  · rw [a,Nat.zero_testBit] at j;contradiction
  have g := congrArg (fun z => Nat.testBit z i) a
  rw [j,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow] at g
  rw [e,←of_decide_eq_true g.symm];exact b

theorem single (a : Avoid t n) (e : n%t.step=r) (p : Plan)
    (h : good t p=true) (l : n<stride t.step p.jumps*p.width)
    (u : Covers t p r 0 (size p.jumps)) : t.witness n=true := by
  obtain ⟨f,v⟩ := (Bool.and_eq_true _ _).mp h
  have eq : n=r+t.step*(n/t.step) := by rw [← e,Nat.mod_add_div]
  obtain ⟨j,c,k,g⟩ := path a eq f
  have y := u j c
  rw [zero_add,line] at y
  have hh : k<p.width := Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt
    (Nat.le_add_left _ (base t.step p.jumps r j)) (by rw [← g];exact l))
  apply safe_at g y
  apply sieve_at a g hh v
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  exact hh
end FilterN
namespace FilterN
lemma gather {t : Task} {p : Plan} {r b l : Nat}
    (h : ∀ i : ℕ, i<b → batch t p r (i*l) l=true) :
    Covers t p r 0 (b*l) := by
  intro i hi
  have u : 0<l := Nat.pos_of_ne_zero (by rintro rfl; simp at hi)
  have j := part (h (i/l) ((Nat.div_lt_iff_lt_mul u).mpr hi)) _ (Nat.mod_lt i u)
  rw [mul_comm, Nat.div_add_mod] at j
  rwa [zero_add]
def shortPairA (k : Nat) : Nat := ((fun k => if k<64 then 0x34700042c00400000851400000020c0901c90000081c080000400300042020438027043418612001910600280060400300000800200582 else 0x21800300e00250c042bab2205000405900744a29c044d3944a9c207) k >>> (7*(k%64)))%128
def shortPairB (k : Nat) : Nat := ((fun k => if k<128 then if k<64 then 0x32d25e943d299162c2426b4266028476ee5774dcb83f50ce6464c00000002dd4287ce6f86e400000000000000039fe2b64d4186d162c6530c88299df0d8e761d521818b208a34c471182cf0000000000000000000000054100e100000000d8993253de24f4c00000001cca23fcca28263556a6e0c591056912e6020ca8c8f592e2e303814d8c8f31223fbeec8b4975f6616b80000000033e2564b079cbb444e332d48b8ab514ae6aac9b18449076a2084be28353000000000000000000000002048a9d0d8c045d470810d5dc26b6c000000024ce0ca567db12500000000c7d1283099e2b581388443000000000000000 else 0x23840ca486788270f0e8c856e386e9693e44fc51c8c0b07f419ac74d8fdd0cfe8bc478c85211bf01519bb490737e92787444d94d5a0524c049c08c7d133a5a7400f8f95466a0b0c38301d935de6aadbd881a936da656c00000002f6c335cca10b03255e0c7451513c7238a01640f08c95360e3405c149e714ffaa1fd6e681370d0a329da0a814f3f3e6104000000072aa1c7c48389d719bc0330b018c59589a590c0000000243e03ecab090790000000074d8d971b3266d49cf96555a323ddcae3824b6bba39a4ce199312d621ec9962839b2582235407587bb1efe0aace3a8d0a00744a6c00000000000000100b9943 else if k<192 then 0x6b666d4f8978455ea0e0bb40ff82cf32663f3805a825741ae010514396f71cf4392d75884851172233c20aa8a9238a288962c9df3030e068cc5487c179fa23a84c107c11fe80a2dfe68bdb014610c4d508d2516ee27d40d895c56b8af0a4327a88b440c3374423bb93079e084c1c781ea672202cc18b06b90926185e1cf88031b3204645b58d6d0e36257d461acff061a6f8c537b593403a6404f90815e7b7a032d9418ca795c64e5d1c489950176263c8528cc52fcc11b51ee8aaf708e74cd374820337e224d40938b15202a11e477e830f28821d84c5507cd20a22b642948bb703025b4ca3e8413148a34ad4b5a6c3 else 0x124887df27e6611ec85947500000000000000027c212bc0000000352a22f4000000057563a34606049d062c22658e7c16379168aec69607fd063244fc74d8cad3bc671840728c6b130a3645e3686590ef60c2cb52824b6cf27a86ed7a8f76d5223e54af9103225e59b49b79bd7058a149c3e486292276374d5b18b811a2a053dbdb9769a3eea46d2c6a1773d6a4c1c7c8803574f629b4cf0a7e3) k >>> (30*(k%64)))%1073741824
def shortPair (w : Nat) := shortPairB ((w+shortPairA (w%97))%233)

def rt (n : Nat) : Nat :=
  Nat.rec (1 <<< ((loc n / 2) + 1)) (fun _ g => (g+n/g)/2) 7
def zWin (n : Nat) :=
  let x := shortPair n%32768
  let y := shortPair n/32768
  let z := rt (n-3*x^2-2*y^2)
  decide (x≤y ∧ 3*x^2+2*y^2+z^2=n)
def zT : Task := ⟨[11,13,17,19,23,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157],6,30,zWin⟩
def zP : Plan := ⟨[⟨11,7,5,0x905040301,0x204010403030201050000⟩,⟨13,8,6,0xb0807060502,0x2050504040302010601000300⟩,⟨17,3,8,0xe0c0b0a07060503,0x602070506050404010302010300080700⟩],20567668,[⟨695267,185395,5,[⟨19,12,0x4f50c,16,2⟩,⟨23,15,0x7acca0,15,14⟩,⟨37,25,0x165e211e9a,15,35⟩,⟨43,22,0x4a77c5c11ac,14,18⟩]⟩,⟨162073,90988,7,[⟨41,9,0x1b382b50736,12,22⟩,⟨59,10,0x22b62183e7b92ba,12,41⟩,⟨67,2,0x4a63d7e45d81439ac,12,45⟩]⟩,⟨164641,146556,7,[⟨31,19,0x6de2b848,13,29⟩,⟨47,10,0x7bcae4d8ac20,12,33⟩,⟨113,108,0x58a17651dede0cc1edee29ba1468,11,18⟩]⟩,⟨326533,260416,6,[⟨53,27,0x12dd703303aed2,13,31⟩,⟨61,7,0x8ec196bf5a60dc4,13,52⟩,⟨101,38,0x1391b7f0d30552a832c3fb6272,12,40⟩]⟩,⟨669191,613760,5,[⟨73,49,0x14dd38bd86f472eca0,14,69⟩,⟨89,16,0x1b3c3b902a6b59502770f36,13,62⟩,⟨103,86,0x16380e9115bd964257768fe396,13,83⟩]⟩,⟨701599,338351,5,[⟨79,73,0x6cf4bf618aae7902d0c8,14,78⟩,⟨83,43,0x26873a80b1372fea31e9a,14,21⟩,⟨107,17,0x27816ea9821633397be6a897e1a,13,92⟩]⟩,⟨750683,154223,5,[⟨71,11,0x7ee9b8d68e94e26880,14,61⟩,⟨97,90,0x1eb628b476067981b8b451b5e,13,15⟩,⟨109,97,0x1752639f4e85b003685cbe7192ba,13,107⟩]⟩,⟨20413,4524,10,[⟨137,3,0x58b036d543de7d88cc46f9ef0aadb03468,8,69⟩,⟨149,54,0xc2fc94428b62e7e98edc65f9d1b4508a4fd0c,8,9⟩]⟩,⟨20567,14063,10,[⟨131,46,0x5d5d8c587b5ecd3fc034c8521e5ce4544,8,95⟩,⟨157,90,0x161fb414d76af63826461899071bd5baca0b7e1a,8,15⟩]⟩,⟨20989,19982,10,[⟨139,105,0x4f5488cf3e6f5b41f507d2509830ceed50c,8,87⟩,⟨151,50,0x6cf0fe45afbd61328caaceb379420a5d80f0c8,8,109⟩]⟩,⟨127,4,18,[⟨127,4,0x68d5f663be69680e8fe96982399054e8,1,43⟩]⟩]⟩
set_option maxHeartbeats 512000000 in
set_option maxRecDepth 6000 in
theorem ledger :
    good zT zP=true ∧
    Covers zT zP 1 0 (8*30) ∧
    Covers zT zP 11 0 (8*30) ∧
    Covers zT zP 19 0 (8*30) ∧
    Covers zT zP 29 0 (8*30) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · apply gather
    intro i h
    interval_cases i <;> decide +kernel
  · apply gather
    intro i h
    interval_cases i <;> decide +kernel
  · apply gather
    intro i h
    interval_cases i <;> decide +kernel
  · apply gather
    intro i h
    interval_cases i <;> decide +kernel
lemma zwon {n : ℕ} (h : Avoid zT n) (l : n<1500000000000)
    (s : n%30=1 ∨ n%30=11 ∨ n%30=19 ∨ n%30=29) :
    ∃ x y z : ℕ, x≤y ∧ 3*x^2+2*y^2+z^2=n := by
  obtain ⟨okzP,z1,z11,z19,z29⟩ := ledger
  have b : n<stride zT.step zP.jumps*zP.width := lt_trans l (by decide +kernel)
  have k : zWin n=true := by
    rcases s with r|r|r|r
    · exact single h r zP okzP b z1
    · exact single h r zP okzP b z11
    · exact single h r zP okzP b z19
    · exact single h r zP okzP b z29
  simp only [zWin,decide_eq_true_eq] at k
  exact ⟨_,_,_,k⟩
end FilterN
end PowerEight
namespace PowerEight
open Fan
namespace Fan.Beam.Dawn
open Real Finset Levels

set_option maxHeartbeats 2000000 in
def mass (v : Vec) : ℤ := 3*v.x^2+2*v.y^2+v.z^2
set_option maxHeartbeats 2000000 in
def plane (v : Vec) : Prop := 5 ∣ v.x+2*v.y+v.z
set_option maxHeartbeats 2000000 in
def upright (v : Vec) := 0 < v.x ∧ plane v
set_option maxHeartbeats 2000000 in
def dirs : List Vec := [⟨1,1,0⟩,⟨1,-1,0⟩,⟨1,-3,-4⟩,⟨7,-1,2⟩]
set_option maxHeartbeats 2000000 in
def sign (i : ℕ) (v : Vec) : Vec :=
  ⟨v.x, if i=2 then -v.y else v.y, if i=1 then -v.z else v.z⟩
set_option maxHeartbeats 2000000 in
def T (i : ℕ) : Mat :=
  ⟨⟨4,-2,-1⟩,if i=2 then ⟨-3,-1,-3⟩ else ⟨3,1,3⟩,
             if i=1 then ⟨-3,-6,2⟩ else ⟨3,6,-2⟩⟩
set_option maxHeartbeats 2000000 in
def rev (i : ℕ) : Mat :=
  ⟨⟨4,if i=2 then -2 else 2,if i=1 then -1 else 1⟩,
   ⟨-3,if i=2 then -1 else 1,if i=1 then -3 else 3⟩,
   ⟨-3,if i=2 then -6 else 6,if i=1 then 2 else -2⟩⟩

structure Stuck (n : ℕ) : Prop where
  mod5 : n%5=1 ∨ n%5=4
  fail : ¬Ordered n

variable {n : ℕ} {v w : Vec}
set_option maxHeartbeats 2000000 in
lemma tilt (g : Stuck n) (h : mass v=n) : |v.y| < |v.x| := by
  by_contra! e
  apply g.fail
  refine ⟨v.x.natAbs,v.y.natAbs,v.z.natAbs,by simpa only [← Int.ofNat_le,Int.natCast_natAbs] using e,?_⟩
  have hh : (n:ℤ) = (v.z.natAbs:ℤ)^2+2*(v.y.natAbs:ℤ)^2+3*(v.x.natAbs:ℤ)^2 := by
    simp only [Int.natCast_natAbs,sq_abs];unfold mass at h;linarith
  exact_mod_cast hh

set_option maxHeartbeats 2000000 in
lemma bad_add (g : Stuck n) (h : mass v=n) (d : 5∣v.x+v.y) : False := by
  let A := (v.x-4*v.y)/5
  let B := (6*v.x+v.y)/5
  have ha : 5*A=v.x-4*v.y := by unfold A; omega
  have hb : 5*B=6*v.x+v.y := by unfold B; omega
  have he : mass ⟨A,B,v.z⟩=n := by
    simp only [mass] at h ⊢
    have u := congrArg (fun i : ℤ => i^2) ha
    have w := congrArg (fun i : ℤ => i^2) hb
    linarith only [h,u,w]
  have u := tilt g h
  have w := tilt g he
  change |B| < |A| at w
  rcases abs_choice v.x with a|a <;> rcases abs_choice A with b|b <;>
    rw [a,abs_lt] at u <;> rw [b,abs_lt] at w <;> omega

set_option maxHeartbeats 2000000 in
lemma bad_sub (g : Stuck n) (h : mass v=n) (d : 5∣v.x-v.y) : False := by
  exact bad_add (v:=⟨v.x,-v.y,v.z⟩) g (by simpa [mass] using h) (by dsimp; omega)

set_option maxHeartbeats 2000000 in
lemma signs (g : Stuck n) (h : mass v=n) : ∃ i : ℕ, i<3 ∧ plane (sign i v) := by
  have fin : ∀ x y z : Fin 5,
      let a := (x.val : ℤ)
      let b := (y.val : ℤ)
      let c := (z.val : ℤ)
      let m := 3*a^2+2*b^2+c^2
      (m%5=1 ∨ m%5=4) → ¬5∣a+b → ¬5∣a-b →
        (5∣a+2*b+c ∨ 5∣a+2*b-c ∨ 5∣a-2*b+c) := by decide +kernel
  let f (i : ℤ) : Fin 5 := ⟨(i%5).toNat,by omega⟩
  have e (i : ℤ) : ((f i).val:ℤ)=i%5 := by simp only [f];omega
  have a := fin (f v.x) (f v.y) (f v.z)
  simp only [e] at a
  have m : mass v%5=1 ∨ mass v%5=4 := by rw [h];have := g.mod5;omega
  unfold mass at m
  have p : (3*(v.x%5)^2+2*(v.y%5)^2+(v.z%5)^2)%5=1 ∨
           (3*(v.x%5)^2+2*(v.y%5)^2+(v.z%5)^2)%5=4 := by
    have r (a : ℤ) : a%5 ≡ a [ZMOD 5] := Int.emod_emod _ _
    have H := (((Int.ModEq.refl (n:=5) 3).mul ((r v.x).pow 2)).add
      ((Int.ModEq.refl (n:=5) 2).mul ((r v.y).pow 2))).add ((r v.z).pow 2)
    unfold Int.ModEq at H
    rw [H]; exact m
  have u := bad_add g h
  have t := bad_sub g h
  rcases a p (by intro b;apply u;omega) (by intro b;apply t;omega) with l|l|l
  · exact ⟨0,by decide,by simp [plane,sign];omega⟩
  · exact ⟨1,by decide,by simp [plane,sign];omega⟩
  · exact ⟨2,by decide,by simp [plane,sign];omega⟩
variable {i : ℕ}
set_option maxHeartbeats 2000000 in
lemma tmass (hi : i<3) (v : Vec) : mass (act (T i) v) = 25*mass v := by
  interval_cases i <;> simp [T,act,dot,mass] <;> ring

set_option maxHeartbeats 2000000 in
lemma backwards (hi : i<3) (v : Vec) : act (rev i) (act (T i) v) = sm 25 v := by
  interval_cases i <;> simp [rev,T,act,dot,sm] <;> refine ⟨?_,?_,?_⟩ <;> ring

set_option maxHeartbeats 2000000 in
lemma rev_eq (hi : i<3) (e : act (T i) v=sm 5 w) : act (rev i) w=sm 5 v := by
  have h := backwards hi v
  rw [e,act_sm] at h
  generalize act (rev i) w=u at *
  cases u; simp only [sm,Vec.mk.injEq] at h ⊢; omega

set_option maxHeartbeats 2000000 in
lemma rot (h : mass v=n) (a : plane v) : ∃ w, act (T 0) v=sm 5 w ∧ mass w=n := by
  let u := act (T 0) v
  let w : Vec := ⟨u.x/5,u.y/5,u.z/5⟩
  have r : act (T 0) v=sm 5 w := by
    unfold plane at a
    simp [w,u,T,sm,act,dot];omega
  have t := tmass (i:=0) (by decide) v
  rw [r,h] at t
  refine ⟨w,r,?_⟩
  simp only [mass,sm] at t ⊢; linarith only [t]

set_option maxHeartbeats 2000000 in
lemma rotate_positive (g : Stuck n) (h : mass v=n) (p : 0<v.x) (hw : mass w=n)
    (e : act (T 0) v=sm 5 w) :
    0<w.x ∧ ∀ i∈dirs,0<dot i v := by
  have u := tilt g h
  have k := tilt g hw
  rw [abs_of_pos p,abs_lt] at u
  simp [T,act,dot,sm] at e
  simp [dirs,dot]
  rcases abs_choice w.x with a|a <;> rw [a,abs_lt] at k <;> omega

set_option maxHeartbeats 2000000 in
lemma strip (g : Stuck n) (hw : mass w=n) (hi : i<3)
    (e : act (T i) v=sm 5 w) (hc : Lane.Clean v) : Lane.Clean w := by
  intro p hp hg
  have h5 : ¬(p:ℤ)∣5 := by
    intro d
    have eq : p=5 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp
      (by exact_mod_cast d)
    subst p
    have f : (5:ℤ)∣mass w := by
      simp only [mass,sq]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hg.1 _) _)
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hg.2.1 _) _))
        (dvd_mul_of_dvd_left hg.2.2 _)
    rw [hw] at f
    have := g.mod5
    omega
  have h := dvd_act (rev i) hg
  rw [rev_eq hi e] at h
  have c {x : ℤ} (q : (p:ℤ)∣5*x) : (p:ℤ)∣x := ((Eleven.iPrime hp).dvd_or_dvd q).resolve_left h5
  exact hc p hp ⟨c h.1,c h.2.1,c h.2.2⟩

set_option maxHeartbeats 2000000 in
def wt : Vec := ⟨3,2,1⟩
set_option maxHeartbeats 2000000 in
lemma qwt (v : Vec) : Q wt v=mass v := by simp only [wt,Q,mu,dot,mass];ring
set_option maxHeartbeats 2000000 in
abbrev Pt (n : ℕ) := {v : Vec // mass v=n ∧ upright v}
set_option maxHeartbeats 2000000 in
instance : Finite (Pt n) :=
  EvenNet.finiteNorm (p:=wt) (by unfold Pos wt;decide) Subtype.val Subtype.val_injective n
    fun x => (qwt _).trans x.prop.1
set_option maxHeartbeats 2000000 in
def flip (v : Vec) : Vec := ⟨v.x,-v.y,-v.z⟩
set_option maxHeartbeats 2000000 in
def raw (v : Vec) : Vec := ⟨(4*v.x-2*v.y-v.z)/5,-((3*v.x+v.y+3*v.z)/5),-((3*v.x+6*v.y-2*v.z)/5)⟩
set_option maxHeartbeats 2000000 in
lemma raw_eq (a : plane v) : act (T 0) v=sm 5 (flip (raw v)) := by
  unfold plane at a
  simp [act,T,dot,sm,raw,flip];omega
set_option maxHeartbeats 2000000 in
lemma raw_ok (g : Stuck n) (x : Pt n) : mass (raw x)=n ∧ upright (raw x) := by
  have e := raw_eq x.prop.2.2
  have q := tmass (i:=0) (by decide) x
  rw [e,x.prop.1] at q
  have m : mass (flip (raw x))=n := by simp only [mass,sm] at q ⊢;linarith only [q]
  refine ⟨by simpa [mass,flip] using m,(rotate_positive g x.prop.1 x.prop.2.1 m e).1,?_⟩
  have a := x.prop.2.2
  simp [T,act,sm,flip,dot] at e
  unfold plane at *
  omega
set_option maxHeartbeats 2000000 in
def Bk (g : Stuck n) (x : Pt n) : Pt n := ⟨_,raw_ok g x⟩
set_option maxHeartbeats 2000000 in
lemma BkBk (g : Stuck n) (x : Pt n) : Bk g (Bk g x)=x := by
  have a := raw_eq x.prop.2.2
  have b := raw_eq (Bk g x).prop.2.2
  simp [T,act,sm,flip,dot,Bk] at a b
  apply Subtype.ext
  apply EvenNet.vext <;> simp only [Bk] <;> omega
set_option maxHeartbeats 2000000 in
def d0 (v : Vec) := if 5∣v.x then 0 else if 5∣v.y then 1 else 2
set_option maxHeartbeats 2000000 in
lemma ub (v : Vec) : d0 v<3 := by unfold d0;split_ifs <;> decide
set_option maxHeartbeats 2000000 in
def modS (v : Vec) := sign (d0 v) (flip v)
set_option maxHeartbeats 2000000 in
lemma sign_ok (g : Stuck n) (x : Pt n) : mass (modS x)=n ∧ upright (modS x) := by
  have i : mass (flip x)=n := by simpa [mass,flip] using x.prop.1
  obtain ⟨j,b,q⟩ := signs g i
  refine ⟨by simpa [mass,modS,sign,flip] using x.prop.1,x.prop.2.1,?_⟩
  have z := x.prop.2.2
  interval_cases j <;> simp [plane,modS,sign,flip,d0] at q z ⊢ <;> split_ifs <;> omega
set_option maxHeartbeats 2000000 in
def S (g : Stuck n) (x : Pt n) : Pt n := ⟨_,sign_ok g x⟩
set_option maxHeartbeats 2000000 in
lemma dsame (g : Stuck n) (x : Pt n) : d0 (S g x)=d0 x := by
  change d0 (sign (d0 x) (flip x))=d0 x
  have z (i : ℕ) : d0 (sign i (flip x))=d0 x := by
    by_cases b : i=2 <;> simp [d0,sign,flip,b]
  exact z _
set_option maxHeartbeats 2000000 in
lemma SS (g : Stuck n) (x : Pt n) : S g (S g x)=x := by
  apply Subtype.ext
  change sign (d0 (S g x)) (flip (S g x))=_
  rw [dsame]
  simp only [S,modS,sign,flip]
  split_ifs <;> simp
set_option maxHeartbeats 2000000 in
def tick (g : Stuck n) (x : Pt n) := d0 (Bk g x)
set_option maxHeartbeats 2000000 in
def jump (g : Stuck n) (x : Pt n) := S g (Bk g x)
set_option maxHeartbeats 2000000 in
lemma fw (g : Stuck n) (x : Pt n) : act (T (tick g x)) x=sm 5 (jump g x) := by
  have a := raw_eq x.prop.2.2
  have b := ub (Bk g x)
  unfold tick jump
  change act (T (d0 (Bk g x))) x=sm 5 (sign (d0 (Bk g x)) (flip (Bk g x)))
  interval_cases d0 (Bk g x) <;> simp [T,act,dot,sm,sign,Bk,flip] at a ⊢ <;> omega
set_option maxHeartbeats 2000000 in
def wall (a j : Nat) : Vec := if a=0 then dirs.getD (j%8) ⟨1,1,0⟩ else ⟨0,0,0⟩
set_option maxHeartbeats 2000000 in
def sys : Rule := ⟨5,wt,T,rev,wall,⟨1,0,0⟩,⟨1,2,1⟩,0⟩
set_option maxHeartbeats 2000000 in
lemma room (g : Stuck n) (v : Pt n) (j : ℕ) : 0<dot (wall 0 j) v := by
  obtain ⟨w,a,b⟩ := rot v.prop.1 v.prop.2.2
  have t := (rotate_positive g v.prop.1 v.prop.2.1 b a).2
  apply t
  have h := Nat.mod_lt j (show 0<8 by decide)
  unfold wall
  interval_cases j%8 <;> decide
set_option maxHeartbeats 2000000 in
lemma walks (s : Scheme) (sb : s.both=false) (g : Stuck n) :
    ∃ (t : Track (Pt n)) (o : Orbit sys t n), (∀ i,o.v i=i) ∧
      (∀ i,t.s i=0) ∧ Nonempty (Sym t s) := by
  let p : Equiv.Perm (Pt n) := ⟨jump g,fun x => Bk g (S g x),
    fun x => by simp only [jump,SS,BkBk],fun x => by simp only [jump,BkBk,SS]⟩
  let t : Track (Pt n) := ⟨p,fun _ => 0,tick g,fun _ => by decide,fun _ => ub _⟩
  refine ⟨t,⟨Subtype.val,Subtype.val_injective,fun i => (qwt _).trans i.prop.1,fw g,
    fun i => rev_eq (ub _) (fw g i),room g,fun i => by simp [sys],
    fun i => by simpa [sys,dot,plane] using i.prop.2.2,
    by norm_num [sys],by decide,by unfold Pos sys wt;decide⟩,fun _ => rfl,fun _ => rfl,⟨?_⟩⟩
  refine ⟨Equiv.refl _,⟨Bk g,Bk g,BkBk g,BkBk g⟩,fun _ => rfl,BkBk g,fun _ => rfl,fun _ => rfl,
    ?_,fun _ => rfl,fun _ => rfl,fun i => by rw [Scheme.mu,sb];rfl,?_⟩
  · intro i
    change jump g (Bk g (jump g i))=Bk g i
    simp only [jump,BkBk,SS]
  · intro i
    change tick g (Bk g (jump g i))=tick g i
    simp only [tick,jump,BkBk,dsame]
set_option maxHeartbeats 2000000 in
def residue (v : Vec) : ℤ := (2*v.x+v.y)%5
set_option maxHeartbeats 2000000 in
lemma res (a : plane v) : mass v%5=residue v^2%5 := by
  have w : 5∣mass v-(2*v.x+v.y)^2 := by
    rw [show mass v-(2*v.x+v.y)^2=(v.x+2*v.y+v.z)*(v.z-v.x-2*v.y)+5*v.y^2 by unfold mass;ring]
    exact dvd_add (dvd_mul_of_dvd_left a _) (dvd_mul_right _ _)
  rw [residue,sq ((2*v.x+v.y)%5),← Int.mul_emod,←sq]
  omega
set_option maxHeartbeats 2000000 in
lemma local5 (g : Stuck n) {t : Track (Pt n)} (o : Orbit sys t n) (k : ∀ i,o.v i=i)
    (b : Table) : Nonempty (Local o b 1 2) := by
  refine ⟨⟨fun i => if residue i<3 then 0 else 1,fun i => by split <;> decide,?_,?_⟩⟩
  · intro i j e
    rw [k,k]
    change ¬(5:ℤ)∣Q wt _
    rw [qwt,Int.dvd_iff_emod_eq_zero,res (v:=add i j) (by
      have a := i.prop.2.2;have b := j.prop.2.2
      simp only [plane,add] at *;omega)]
    have r (v : Pt n) : residue v=1 ∨ residue v=2 ∨ residue v=3 ∨ residue v=4 := by
      have u := res v.prop.2.2
      rw [v.prop.1] at u
      have := g.mod5
      have f : residue v≠0 := by intro t;rw [t] at u;norm_num at u;omega
      unfold residue at *;omega
    have a := r i
    have c := r j
    have f : residue (add i j)≠0 := by
      by_cases l : residue i<3 <;> by_cases t : residue j<3 <;>
        simp [l,t] at e <;> simp only [residue,add] at * <;> omega
    intro d
    have z := ((show Prime (5:ℤ) by decide).dvd_of_dvd_pow (Int.dvd_of_emod_eq_zero d))
    exact f (by unfold residue at z ⊢;omega)
  · intros;simpa
set_option maxHeartbeats 2000000 in
def E (v : Vec) := ¬5∣v.x ∧ 5∣v.y-2*v.x ∧ 5∣v.z-v.x
set_option maxHeartbeats 2000000 in
def W (v : Vec) := ¬5∣4*v.x-3*v.y-3*v.z ∧ ¬(5∣v.y-2*v.x ∧ 5∣v.z-v.x)
set_option maxHeartbeats 2000000 in
lemma fro (a : ℕ → ℕ) (k : ℕ) : E (slide (fun j => T (a j)) ⟨1,2,1⟩ k) := by
  induction k with
  | zero => change E ⟨1,2,1⟩;unfold E;decide
  | succ k ih =>
    change E (lin (slide _ _ k) _)
    generalize slide (fun j => T (a j)) ⟨1,2,1⟩ k=v at ih ⊢
    simp only [T,lin,add,sm,E] at ih ⊢
    split_ifs <;> simp only <;> omega
set_option maxHeartbeats 2000000 in
lemma bac (a : ℕ → ℕ) (k : ℕ) : W (slide (fun j => rev (a j)) ⟨1,0,0⟩ (k+1)) := by
  induction k with
  | zero =>
    change W (lin ⟨1,0,0⟩ (rev (a 0)))
    simp only [rev,lin,add,sm,W]
    split_ifs <;> first | decide | omega
  | succ k ih =>
    change W (lin (slide _ _ (k+1)) _)
    generalize slide (fun j => rev (a j)) ⟨1,0,0⟩ (k+1)=v at ih ⊢
    simp only [rev,lin,add,sm,W] at ih ⊢
    split_ifs <;> omega
set_option maxHeartbeats 2000000 in
lemma apart (x y : Vec) (a : W x) (b : E y) (h : Dvd 5 (vc x y)) : False := by
  have m {z : ℤ} (g : 5∣z*y.x) : 5∣z :=
    ((show Prime (5:ℤ) by decide).dvd_or_dvd g).resolve_right b.1
  apply a.2
  constructor
  · apply m
    rw [show (x.y-2*x.x)*y.x=x.x*(y.y-2*y.x)-(vc x y).z by simp only [vc];ring]
    exact dvd_sub (dvd_mul_of_dvd_right b.2.1 _) h.2.2
  · apply m
    rw [show (x.z-x.x)*y.x=(vc x y).y+x.x*(y.z-y.x) by simp only [vc];ring]
    exact dvd_add h.2.1 (dvd_mul_of_dvd_right b.2.2 _)
set_option maxHeartbeats 2000000 in
lemma poles : Poles sys := by
  refine ⟨by decide,?_⟩
  rintro w v a b (_|_|k) l h
  · omega
  · omega
  have x : W (west sys w a (k+2)) := bac (fun j => Track.tr w (a+(k+2)-(j+1))) (k+1)
  have y : E (east sys v b (k+2)) := fro (fun j => Track.tr v (b+(k+1)-(j+1))) (k+1)
  exact apart _ _ x y h
set_option maxHeartbeats 2000000 in
def G : Machine := ⟨fun k => if k<128 then if k<64 then 0x892110421584280834100c1f583d307760ea81c9838906e60da41a9833b06620c88185830105f20b8c16582b305440a48144827304c409641250233044408480fd81ea03b407440e101b9034606640c8817b02c605640a181320244044808480f301c4034805d80a3011601cc0348061009600cc00d8003 else 0x10d6214c41d88311052208440c881110041fc83f107cb0f821eac3c9877b0ec61d4839d87230e321c2837986db0d941b0435c86b10d361a2834086720cc4192c31d062a0c42182c2fd05ea0bb417282e085b90b46162c2bd056a0ab4154429d85230a2413ec27504d30976128c24c849108f6118c22c8451 else if k<192 then 0x1924320863c8c7118c431486210c32184430486010bf217c42f645e50bc117642e885c90b7b16d42d4c59d8b2316162c045758ad315922ae85588aa215322a285408a7214b629445210a32143628284f989db138626e44d18999131425cc4b4895a128624ac48d090a11f423c447108cb117422a844d0883 else 0x19f433a866d0cd1198432e46588ca2,
fun k => if k<192 then if k<64 then 0x14001b081a020cc206400310418040bc005c082d08080203c0058082b0415040a4100e0028081382098004a0824080e0208c003610220410840601040081f000f020742038080a000d8406810321018040b84058102a0009080a0201c002610120402000442020080f0007020341018100b04050002420100807000304014100800030801020040 else if k<128 then 0xbc1012040200174204e0826001d8417010b6005a0802000d420380859002c0215c20a00856002a8215020a60852002884140109e004e04268207c0098101c04258012810920848080b020540054102904238011820380823000d841141088101804218210820820840000c840fc107c083d081e000ec20740839001c04010006e0836001a840701 else 0x30088404418020820820821083c02204102c0880083f821f800fa107c0402001ec2082081b083d021e420f00877041d841d810ea007408208219800321073042a041c810e20070041b001bc2020086e0036840481008006c08208210000d6086a082a041a4107200680833821980068086504320218c10a21062043080180202c082a082f8216c0 else if k<320 then if k<256 then 0x541086044e040481136106204330026811001099044c0025c20f80804001d8425810b60095080e0212c00f21018044a0409c104c0093084902198012208900830800a8211e085b00470407010b2001b0846820601118088b042a041fc10fc001b081e021e011141066004384224105010270433002202082088708430204810ba10270433002142 else 0x82083c005b04070104600b5080e0216400780854085a022cc008208870859022c42082083c0058022bc103e0054083b021d4015c101c0425800a4115a006c082000120207800890456040f00156107f043f002a8200800a9081e002a0106c00a7080b02054005410a6042d802942024080400520409c104c00a30451042841140109f044f022740 else if k<384 then 0x5410a604528404810520835082c8021010761075005b8410410da1004004804140109e00c7080b02318204e082600628418810cc003b085e0216c00de10c404330030c112810c2043300118208208c10060022d420cc00bf042884184017c08bd085e022ec20501066005d0407010b2004d045c042981172101204520409c10cc00b80843022dc2 else 0x1bc20cc00460820822e82038082204148211c008a083f0434820e400fe087e003b021d400c01086042e84098006a101c044a0419800901015004d8419800d810410458841041⟩
set_option maxHeartbeats 2000000 in
def badCode (x : Nat) : Nat :=
  let j := x%61
  let i := (x + ((fun k => 0x18d443b9de0fc111a40d20c001001502ce00840023404305003b040004c21b08738c0043c06) j >>> (5*(j%64)))%32)%191
  ((fun k => if k<64 then 0x744988449894298640983529894298840988409894098940987405006e98072988449824e9804040740986409894098040400000000000940980000000000040400000000000020d8840989509884498940980000024058032987409864098840580000000000040407449804040940985509884ad834498946d8000007409800000040400404004040440980729814058000006469807098844980000000000 else if k<128 then 0x25098652980000006c980000025098940980309834098840980000084098740985449894a980404006e9802e9864a9894c9844e9844e9864e98020d00404064e9806e98152985409864e98840981405802e9844098000000000094a9884098000003489874298740501529874050024980669834098040400404025098740984409806c98040400404094098040400000006e980000007098340982529874898 else 0x940589409815298840980309884ad84429894c98842980269894ad884098000009409807298148986449874c988405800000040580404004040020d8950980000000000840980709894098660509469802a908429884a98660509409844098032980404002a9864098040589405864a9802a9094ad804040000009429854098040409409825098740980404000000240509509894098020d875098) i >>> (20*(i%64)))%1048576
set_option maxHeartbeats 2000000 in
def bankP (k : Nat) : Nat := ((fun k => if k<192 then if k<64 then 0x8f8037cb2d9322e640000000032b39009d009e500a00934a000034a803c008b00000000044da690004c0ac0000c80363 else if k<128 then 0xda8303a000000d9300003603500088000f08059a00900000000064400001b88003c000d490007ea0190800197402f5 else 0xe1300001b9fddc04cb0008bb391bc000703d000a1c8fc000da903a3c09800320005c2036f607a700000e47ec24106500 else if k<256 then 0x44cdf89a09e7fa4e2bcda2eb543469d5d03a5f73809c2e49f3700fe40eb10000006009cfb07ce9a7080093b17202a640 else if k<320 then 0x1d468066a3670371008176c5fb6d1bac0039013acd600882027da6fd86eacf0bdbbd30f778ee00e63020004ac093a6a8 else 0x2dcd7240b45352a00842dc0f8c9dfb4c140254b10b00cb16da038840000fdb3e4f14b40c5dde9d0eec0e80) k >>> (6*(k%64)))%64
set_option maxHeartbeats 2000000 in
def potCode (w : Nat) := (bankP (w%103)+bankP (103+w%141)+bankP (244+w%133))%64
set_option maxHeartbeats 2000000 in
def geoCodeA (k : Nat) : Nat := ((fun k => 0x3c00000000000000100000002c0000009100000000000000010000001c0000000d0000000b000000070000008000000017) k >>> (8*(k%64)))%256
set_option maxHeartbeats 2000000 in
def geoCodeB (k : Nat) : Nat := ((fun k => if k<128 then if k<64 then 0x264b55a7079e50a500000000000000000000000001e974e49739e9925cd3000000000000000000000001872b9b930f74ecd020550000064539f0065ed988a500000655155b38309228e500000000000000000000000000000000000000000000000000521d42b79f79688500000000000000000000000003a4dcb46412c1ce98a600003baf104a45ae8cb065000000000000000000000000032aa0934ba753163c85000000000000000000000000000000000000000000000000000000000000000000000026bceac4cb875b4ce6000000000000000000000000000000000000000000000001e44a5b82e6b1e42c7500029587c1b40e9ac3789500032a8b9ee0ab9f1ce4a5000025485a0646123bc0950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032aa0934ba0cabf5085000000000000000000000000003011aea235d97534840000000000000000000000000315d115c936827e7c45000000000000000000000053f0b26fca26d225365c45000000000000000000000000032a8b46689f6041191600000518e49a1a33e940a500000000000000000000000003abcd9a46a3b2aeb0a600014f47bafcbb2e2660550000000000000000000000000000000000000000000000a7e16b757155fad938350000074e40eea1bdbc50c500028c5ceed2de0e1d1c45000000000000000000000000000000000000000000000005626c872661cd658035000000000000000000000000000000000000000000000000000000000000000000000000136074f75d86c8e500000870d18545ba21a8d50000000000000000000000000000000000000000000000000000000000000000000002799a1c12ed6aa4e0859eb5c7ebaaf7ff3e973c450000000000000000000000000280a92a9f9e77dedca5 else 0x3112910a19571abf0640000074e61f706249234e50000000000000000000000000000000000000000000000032a8b466d5471b4cd2600000000000000000000000000004aad26219c3a7cb300032bb546888adb8e1906000000000000000000000000000aca1696318f1e3c3500000000000000000000000000000806bb009fb164a500000013610a2f8de604d50000005b68a4d465404d1600032aa0934ba320d49c95000323a1daf7a25e2b2875000000000000000000000000000000000000000000000000cd1cb84d97113740a50000000000000000000000000000000000000000000000000000b21d8ed3307ca50003159e42a0c726591c650001e44a5b82d863ca30550004d4a6e7c74f2b3668f40000000000000000000000000000000000000000000000028c02fbe3882d1508850003abcae470cb011490e70003159ddc2ec812f070c5000000000000000000000000027f6c3524e11460ec8500032aa0934bb162c0d485000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000315d10b4f040dc21cd500000000000000000000000000000000000000000000000000000000000000000001955042f5a2093648f4b50004cdd6e50ca50a66b45500000000000000000000000000000000000000000000000003de845c91e672542500000000000000000000000001ef21b2e0882020649500000518dff222cdb07cd500032aa0934ba29a9294950004d82092b6da1cce6845000000000000000000000000000000000000000000000001e47fdf4421a309252600000000000000000000000000000000000000000000014a39c044699b9a3c6c9500027f6c3524df6918c8850001e9728b292e4ba42845000008a4eedcdacf49e86500028e8c8b84d514a548550000000000000000000000 else if k<192 then 0x2c9aa36a1b5cdf6cf50001ea74e06047ba56e0840001ede5087c3a919994e30000000000000000000000000006576a8cc317fb04f6000000000000000000000000000000000000000000000003228ab600dc5cd8e035000000000000000000000000000000000000000000000000004fdbdac8cdfd9c85000000000000000000000000000000000000000000000003159ddc2eb223b2ecb50190a815f89af45f5c0c550000000306be7eaab6b495000000000000000000000000000059353195dce9f4e40003159ddc2ed6f4a1048500000000000000000000000000000000000000000000000315d115c93e23a390750000000000000000000000000002b487bac05d9a10e600031814d96d25963b18a500056c07179a1a931ce855000000000000000000000000000000000000000000000000000000000000000000000280a92a9fbc454fc4b5000005180515b0e8f840950000029eb3cb74f9e0c9250000000000000000000000000000000000000000000000032aa034ffe45e02a0650003ae443114c9d92ea4e600a8686f8ce4e64888ac350000062b2c80f36e18289500016371914e017d816d0400014f91584cb261a0a095000004f5f7e7b5926c88f400000000000000000000000000000000000000000000000000133b37d281f829a600f7a36be1d49475b450a40001ede7609b3f032b04450000000000000000000000000009a019cf229e9a10e6000280a91c124e3101b495000000000000000000000000030e62d6997e9f52949600032bc7e6e5e5b640f435000000000000000000000000000000000000000000000000074e61f734353881350000000000000000000000018acb700244306555ac8501d1d6fe992061b82e5033006032dd74768af6d6744500031914a34c7a814ef8b50000000c56593476c2b9150000000000000000000000000564faa1c8bb75b7dcf60000099ab2369bd51434a5 else if k<256 then 0x4e0465f33113a2a5885000000000000000000000000000187de94c8f2eff0f50000000000000000000000000006576962dbcdcd7d450000000000000000000000000000000000000000000000000000000000000000000001530f60d25a55d5f83502b285770f6f79645b3455e8f1e8b8003499068a8c8600000621e248c1cd63c8a500000000000000000000000000000000000000000000000000000000000000000000032aa052af835d1ce46500000000000000000000000000000000000000000000000009c04b6e8a505ebcb500032aa052af67905f046500000000000000000000000000000000000000000000000564fb0014c48f6444850195da5994e1464e28647500043b09b7fe250e5e98c7018acb700244391263e88500000000000000000000000003abe8cc8052bd8ea91600000000000000000000000000040383ec6a41a050130003a5f8ddff4cf9afa0860000076cf07e23126fe4d500015324ea405d33553c650000000000000000000000000000000000000000000000032aa048ca261a8fe84500000015a71dce36b499050000000000000000000000000315d10ab9ff511f84a50000000000000000000000000026caf5ac93d1f8c0350000000000000000000000000000000000000000000000000000000000000000000000074e40eec907c0fcc500032bc592da0d342b8c750003a72065fc95da590ce60001e5cf25f62bd3d29cf600000000000000000000000001568e5b7cfb8903c0e300000000000000000000000000000000000000000000000000000000000000000000028c5cef67e645d6a09400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032a8b4094bb46a0f1060000000c56592ea6bce4e500000000000000000000000000000000000000000000 else 0x29eb3cb5267b904550000000000000000000000) k >>> (88*(k%64)))%309485009821345068724781056
set_option maxHeartbeats 2000000 in
def geoCode (w : Nat) := geoCodeB ((w+geoCodeA (w%52))%258)
set_option maxHeartbeats 2000000 in
def sch : Scheme := ⟨false,8,potCode⟩
set_option maxHeartbeats 2000000 in
def sp : Speed := ⟨21,10,8,by decide,by decide⟩
set_option maxHeartbeats 2000000 in
def tab : Table := ⟨fun i => 300000000000*5^(i/3)*(if i%3=0 then 20 else if i%3=1 then 34 else 60),
  fun _ => true,0x422f7be4f7c6317c1ef7c23083e1184610842307c5f084210,geoCode,3125⟩
set_option maxHeartbeats 2000000 in
def bill : Nat := 0x4dfb20e6800000000d768146000000000c35e6860000000009e3645b2000000007b54953200000000659942a200000000458e22a20000000042946280000000003c6d0f000000000030b7e2800000000025d97d00000000001f2e14800000000014fdd080000000001430e58000000000129b4600000000000f1e0280000000000bc5dc800000000009da998000000000068af10000000000064cb6800000000005c844000000000004b827800000000003afaf00000000000316a50000000000021223000000000001fb5a000000000001c96b80000000000176aa8000000000011f1d800000000000e9b60000000000009ce400000000000095e000000000000086e18000000000006afd80000000000051a58000000000004091800000000000296a80000000000027b300000000000024328000000000001caf000000000000161f00000000000011890000000000000aa90000
set_option maxHeartbeats 2000000 in
lemma grid : Grid (boxes 5 34 60) 5 17 sp := by
  apply table (by decide) (by decide) (by decide) (by decide) (by decide)
  have v : log 4=2*log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow];norm_num
  have a := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5/4)
  rw [Real.log_div (by norm_num) (by norm_num)] at a
  norm_num;linarith [Real.log_two_lt_d9]
set_option maxHeartbeats 2000000 in
lemma key (g : Stuck n) (hn : 1500000000000≤n)
    (m : Machine) (z : Scheme) (b : Table) (v : Verified sys m z sp b (boxes 5 34 60) 2 3 20)
    (bz : z.both=false) (bc : ∀ i,6*b.cap i=4*boxes 5 34 60 i)
    (l : ∀ c, (∀ w : Vec,N w=6*n → w.x%2=0 → Ham.Rows.Maximal w (6*n) c) →
        19/5*√(6*n:ℕ) < (c:ℝ)*(3/2)*log (4*(6*n):ℕ))
    (q : ∀ [Fintype (Pt n)] (w : Vec), N w=6*n → w.x%2=0 →
      Ham.Rows.Maximal w (6*n) (16*Fintype.card (Pt n))) : False := by
  classical
  letI := Fintype.ofFinite (Pt n)
  obtain ⟨t,o,k,a,⟨s⟩⟩ := walks z bz g
  obtain ⟨f⟩ := local5 g o k b
  have w : 6*(n:ℤ)=1^2*↑(6*n:ℕ) := by push_cast;ring
  have d : lo≤6*n := by unfold lo;omega
  have x := conclusion o s poles f v (by intro i;unfold Machine.limit;rw [bz,a];decide) grid rfl d (by decide)
    (show (0:ℤ)<6 by decide) w bc
  have j := l _ q
  have h := logLo (show (lo:ℝ)≤↑(6*n:ℕ) by exact_mod_cast d)
  have u : log 4≤7/5 := by rw [show (4:ℝ)=2^2 by norm_num,log_pow];norm_num;linarith [Real.log_two_lt_d9]
  rw [Nat.cast_mul 4 (6*n),log_mul (by norm_num) (by positivity)] at j
  push_cast at x j h
  have k0 : 0≤(Fintype.card (Pt n):ℝ) := Nat.cast_nonneg _
  nlinarith only [x,j,mul_le_mul_of_nonneg_left (show log 4≤log (6*n)/20 by linarith) k0,
    Real.sqrt_nonneg (6*n)]
set_option maxHeartbeats 2000000 in
def flipA (a : Bool) (v : Vec) : Vec := ⟨EvenNet.sg a v.x,v.y,v.z⟩
set_option maxHeartbeats 2000000 in
def flipB (b : Bool) (v : Vec) : Vec :=
  if b then if 5∣v.z then ⟨v.x,-v.y,v.z⟩ else ⟨v.x,v.y,-v.z⟩ else v
set_option maxHeartbeats 2000000 in
lemma inv (a b : Bool) (v : Vec) :
    flipA a (flipB b (flipB b (flipA a v)))=v := by
  by_cases h : 5∣v.z <;> cases a <;> cases b <;> simp [flipA,flipB,h,EvenNet.sg]
set_option maxHeartbeats 2000000 in
lemma flMass (a b : Bool) (v : Vec) : mass (flipB b (flipA a v))=mass v := by
  unfold flipA flipB;split_ifs <;> cases a <;> simp [mass,EvenNet.sg]
set_option maxHeartbeats 2000000 in
lemma fitB (g : Stuck n) (h : mass v=n) : ∃ b,plane (flipB b v) := by
  obtain ⟨i,t,q⟩ := signs g h
  obtain ⟨j,r,w⟩ := signs g (v:=sign 1 v) (by simpa [mass,sign] using h)
  by_cases p : plane v
  · exact ⟨false,p⟩
  refine ⟨true,?_⟩
  interval_cases i <;> interval_cases j <;> simp [sign,plane,flip,flipB] at p q w ⊢ <;>
    split_ifs <;> simp only <;> omega
set_option maxHeartbeats 2000000 in
lemma fit (g : Stuck n) (h : mass v=n) : ∃ a b, upright (flipB b (flipA a v)) := by
  have l := tilt g h
  have k : ∃ a, 0<(flipA a v).x := by
    by_cases x : 0<v.x
    · exact ⟨false,x⟩
    refine ⟨true,?_⟩
    rw [abs_of_nonpos (by omega : v.x≤0)] at l
    simp [flipA,EvenNet.sg];have := abs_nonneg v.y;omega
  obtain ⟨a,p⟩ := k
  obtain ⟨b,c⟩ := fitB g ((flMass a false v).trans h)
  refine ⟨a,b,?_,c⟩
  unfold flipB;split_ifs <;> exact p
set_option maxHeartbeats 2000000 in
def unfoldV (t : Vec) (j k : Bool) : Vec :=
  ⟨2*t.y-2*t.z,EvenNet.sg j (3*t.x+2*t.y+t.z), EvenNet.sg k (-3*t.x+2*t.y+t.z)⟩
set_option maxHeartbeats 2000000 in
def paint (x : Pt n × Bool × Bool × Bool × Bool) : Vec :=
  unfoldV (flipA x.2.1 (flipB x.2.2.1 x.1)) x.2.2.2.1 x.2.2.2.2
set_option maxHeartbeats 2000000 in
lemma adjust {t x : ℤ} (ht : t%3 ≠ 0) (hx : x%3 ≠ 0) :
    ∃ u : ℤ, u%3=t%3 ∧ ∃ b, EvenNet.sg b u=x := by
  by_cases h : x%3=t%3
  · exact ⟨x,h,false,rfl⟩
  · exact ⟨-x,by omega,true,by simp [EvenNet.sg]⟩
set_option maxHeartbeats 2000000 in
lemma coord {v : Vec} (h : N v=6*(n:ℤ)) (j : ¬3∣n) (e : v.x%2=0) (o : n%2=1) :
    ∃ a : Vec, mass a=n ∧ ∃ b c,unfoldV a b c=v := by
  obtain ⟨x,y,z⟩ := v
  simp only [N,dot,←sq] at h
  have r := sq_three x
  have s := sq_three y
  have t := sq_three z
  have u : x%3≠0 ∧ y%3≠0 ∧ z%3≠0 := by
    by_contra l
    have d (i : ℤ) (c : i%3=0) : 9∣i^2 := by
      obtain ⟨k,f⟩ := Int.dvd_of_emod_eq_zero c
      exact ⟨k^2,by rw [f];ring⟩
    have := d x (by omega)
    have := d y (by omega)
    have := d z (by omega)
    omega
  obtain ⟨a,f,i,l⟩ := adjust u.1 u.2.1
  obtain ⟨b,m,k,p⟩ := adjust u.1 u.2.2
  have g : x^2+a^2+b^2=6*(n:ℤ) := by
    rw [←l,←p] at h
    cases i <;> cases k <;> simpa [EvenNet.sg] using h
  have q := EvenNet.par4 x
  have w := EvenNet.par4 a
  have d := EvenNet.par4 b
  dsimp at e
  let A := (a-b)/6
  let B := (x+a+b)/6
  let C := (a+b-2*x)/6
  have X : 2*B-2*C=x := by unfold B C;omega
  have Y : 3*A+2*B+C=a := by unfold A B C;omega
  have Z : -3*A+2*B+C=b := by unfold A B C;omega
  refine ⟨⟨A,B,C⟩,?_,i,k,?_⟩
  · rw [←X,←Y,←Z] at g
    simp only [mass];linarith only [g]
  · simp only [unfoldV,X,Y,Z,l,p]
set_option maxHeartbeats 2000000 in
lemma quota (g : Stuck n) (j : ¬3∣n) (o : n%2=1) [Fintype (Pt n)]
    (v : Vec) (_ : N v=6*n) (p : v.x%2=0) :
    Ham.Rows.Maximal v (6*n) (16*Fintype.card (Pt n)) := by
  classical
  intro L k
  have f : L ⊆ univ.image (@paint n) := by
    intro w t
    obtain ⟨u,h⟩ := k w t
    push_cast at u
    obtain ⟨z,e,x,y,l⟩ := coord u j (h.1.trans p) o
    obtain ⟨a,b,r⟩ := fit g e
    let i : Pt n := ⟨_,(flMass a b z).trans e,r⟩
    apply mem_image.mpr
    refine ⟨(i,a,b,x,y),mem_univ _,?_⟩
    simpa only [paint,i,inv] using l
  exact (card_le_card f).trans (card_image_le.trans (by simp [mul_comm]))
set_option maxHeartbeats 2000000 in
lemma evenP (three : Three) (o : n%2=1) :
    ∃ v : Vec, Lane.Clean v ∧ N v=6*n ∧ v.x%2=0 := by
  obtain ⟨⟨x,y,z⟩,c,h⟩ := Lane.primitive three (n:=6*n) (by omega)
  have a := EvenNet.par ⟨x,y,z⟩
  push_cast at h
  simp only [N,dot] at h a
  rcases (show x%2=0 ∨ y%2=0 ∨ z%2=0 by omega) with l|l|l
  · exact ⟨_,c,h,l⟩
  · exact ⟨⟨y,z,x⟩,fun p b d => c p b ⟨d.2.2,d.1,d.2.1⟩,by simp only [N,dot];linarith,l⟩
  · exact ⟨⟨z,x,y⟩,fun p b d => c p b ⟨d.2.1,d.2.2,d.1⟩,by simp only [N,dot];linarith,l⟩
set_option maxHeartbeats 2000000 in
lemma widest (three : Three) (g : Stuck n) (o : n%2=1) (j : ¬3∣n) (d : 1500000000000≤n)
    (c : Verified sys G sch sp tab (boxes 5 34 60) 2 3 20) : False := by
  refine key g d G sch tab c rfl ?_ ?_ (quota g j o)
  · intro i
    change 6*(300000000000*5^(i/3)*(if i%3=0 then 20 else if i%3=1 then 34 else 60):ℤ)=_
    unfold boxes
    split_ifs <;> push_cast <;> ring
  intro c f
  obtain ⟨v,k,h,p⟩ := evenP three o
  have l : lo ≤ 4*(6*n) := by unfold lo;omega
  have t := Ham.Rows.lower (D:=6*n) (by push_cast;exact h) k (by omega) (by omega)
    (logLo (by exact_mod_cast l)) (f v h p)
  simpa only [Ham.Rows.loss,if_pos (show (6*n)%3=0 by omega)] using t
set_option maxHeartbeats 240000000 in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma passed : Verified sys G sch sp tab (boxes 5 34 60) 2 3 20 := by
  refine ⟨by decide,⟨badCode,9,?_⟩,?_,bill,?_,?_,?_⟩
  · intro i e
    change i<1 at e
    interval_cases i
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
set_option maxHeartbeats 2000000 in
lemma big (three : Three) (o : n%2=1) (j : ¬3∣n) (d : 1500000000000≤n)
    (s : n%5=1 ∨ n%5=4) : Ordered n := by
  by_contra e
  exact widest three ⟨s,e⟩ o j d passed
end Fan.Beam.Dawn
namespace Fan.Beam
namespace Atlas
variable {F : Atlas}
set_option maxHeartbeats 2000000 in
def addr (F : Atlas) (v : Vec) :=
  let r := F.a*v.x-v.y
  let s := F.b*v.x-v.z
  let m := F.a*r+F.p.y*F.b*s
  if m%F.q=0 then F.q else
    (((F.b*r-F.a*s)*(m%F.q)^(F.q-2))%F.q).toNat
set_option maxHeartbeats 2000000 in
def next (F : Atlas) (R : Rule) (i d : ℕ) := F.addr (lin (F.line i) (R.V d))
set_option maxHeartbeats 2000000 in
def twist (i : ℕ) : Mat :=
  let a : ℤ := ↑(i%20)
  let b : ℤ := ↑(i/20%29)-14
  let c : ℤ := ↑(i/580%23)-11
  let d : ℤ := ↑(i/13340%17)-8
  let j := i/226780
  let s : ℤ := ↑(j%2+1)
  ⟨ratio ⟨a*a+2*b*b-3*c*c-6*d*d,4*(b*c-a*d),2*(2*b*d+a*c)⟩ s,
    ratio ⟨6*(b*c+a*d),a*a-2*b*b+3*c*c-6*d*d,2*(3*c*d-a*b)⟩ (if j/2%2=0 then s else -s),
    ratio ⟨6*(2*b*d-a*c),4*(3*c*d+a*b),a*a-2*b*b-3*c*c+6*d*d⟩ (if j/4%2=0 then s else -s)⟩
set_option maxHeartbeats 2000000 in
def mat (F : Atlas) (i : ℕ) : Mat :=
  if F.p.x=1 then spin F.q (F.code i) else twist (F.code i)
set_option maxHeartbeats 2000000 in
def gram (p : Vec) (q : ℤ) (M : Mat) : Bool :=
  let u : Vec := ⟨M.a.x,M.b.x,M.c.x⟩
  let v : Vec := ⟨M.a.y,M.b.y,M.c.y⟩
  let w : Vec := ⟨M.a.z,M.b.z,M.c.z⟩
  decide (Q p u=q^2*p.x ∧ Q p v=q^2*p.y ∧ Q p w=q^2*p.z ∧
    dot (mu p u) v=0 ∧ dot (mu p v) w=0 ∧ dot (mu p w) u=0)
set_option maxHeartbeats 2000000 in
lemma gram_ok (p : Vec) (q : ℤ) (M : Mat) (h : gram p q M=true) (x) :
    Q p (act M x)=q^2*Q p x := by
  obtain ⟨u,v,w,a,b,c⟩ := of_decide_eq_true h
  simp only [act,Q,dot,mu] at *
  linear_combination x.x^2*u + x.y^2*v + x.z^2*w + 2*x.x*x.y*a + 2*x.y*x.z*b + 2*x.z*x.x*c

set_option maxHeartbeats 2000000 in
def node (F : Atlas) (i : ℕ) :=
  let m := F.mat i
  let l := F.line i
  gram F.p F.q m && parallel F.q m.a l && parallel F.q m.b l && parallel F.q m.c l
set_option maxHeartbeats 2000000 in
def leg (F : Atlas) (R : Rule) (i d : ℕ) :=
  let j := F.next R i d
  decide (j≤F.q) && parallel F.q (lin (F.line j) (R.T d)) (F.line i)
set_option maxHeartbeats 2000000 in
def base (F : Atlas) (R : Rule) :=
  allN (F.q+1) (fun i => F.node i && allN 3 (fun d => F.leg R i d))

set_option maxHeartbeats 2000000 in
def On (F : Atlas) (i : ℕ) (v : Vec) := i≤F.q ∧ (F.q:ℤ)∣dot (F.line i) v
structure Valid (F : Atlas) (R : Rule) : Prop where
  prime : F.q.Prime
  large : 3<F.q
  form : F.p=R.wt
  cn : F.conic
  base : F.base R=true
  unit : ¬(F.q:ℤ)∣R.p
namespace Valid
set_option maxHeartbeats 2000000 in
theorem pr (c : Valid F R) : Prime (F.q:ℤ) := Nat.prime_iff_prime_int.mp c.prime
set_option maxHeartbeats 2000000 in
lemma move (c : Valid F R) {i d : ℕ} {x y : Vec} (h : F.On i x) (u : d<3)
    (e : act (R.T d) x=sm R.p y) : F.On (F.next R i d) y := by
  have s := all_ok c.base i (Nat.lt_succ_of_le h.1)
  have b := all_ok (Bool.and_eq_true _ _|>.mp s).2 d u
  obtain ⟨j,v⟩ := (Bool.and_eq_true _ _).mp b
  have l := par c.pr _ _ _ v h.2
  rw [dlin,e,dot_right] at l
  exact ⟨of_decide_eq_true j,(c.pr.dvd_or_dvd l).resolve_left c.unit⟩
set_option maxHeartbeats 2000000 in
lemma img (c : Valid F R) {i} {x : Vec} (h : F.On i x) :
    ∃ y, act (F.mat i) x=sm F.q y ∧ Q R.wt y=Q R.wt x := by
  have g := ((Bool.and_eq_true _ _).mp (all_ok c.base i (Nat.lt_succ_of_le h.1))).1
  simp only [node,Bool.and_eq_true] at g
  obtain ⟨⟨⟨q,a⟩,b⟩,w⟩ := g
  obtain ⟨y,e⟩ := Bound.mul_witness (p:=(F.q:ℤ)) (v:=act (F.mat i) x)
    ⟨par c.pr _ _ _ a h.2,par c.pr _ _ _ b h.2,par c.pr _ _ _ w h.2⟩
  refine ⟨y,e,?_⟩
  have r := gram_ok _ _ _ q x
  rw [e,show Q F.p (sm F.q y)=(F.q:ℤ)^2*Q F.p y by simp only [Q,dot,mu,sm];ring,c.form] at r
  exact mul_left_cancel₀ (pow_ne_zero _ c.pr.ne_zero) r
end Valid
end Atlas
namespace Dawn
variable {n : ℕ}
structure MapQ where
 q : Nat
 a : Nat
 b : Nat
 h : Nat
 cnt : Nat
 matrix : Nat
 bits : Nat
 R : Nat
 D : Nat
 d : Nat
 lenA : Nat
 lenB : Nat
 A : Nat
 B : Nat
 axes : Nat
 offsets : Nat
 payload : Nat
namespace MapQ
variable (P : MapQ)
set_option maxHeartbeats 2000000 in
def F : Atlas := ⟨P.q,wt,P.a,P.b,fun i => nn 21 i P.matrix⟩
set_option maxHeartbeats 2000000 in
def M (s : Nat) := P.F.mat (s/2)
set_option maxHeartbeats 2000000 in
def L : Vec := ⟨1,2,1⟩
set_option maxHeartbeats 2000000 in
def mis (s : Nat) := Atlas.parallel 5 (lin ⟨1,1,0⟩ (P.M s)) L ||
  Atlas.parallel 5 (lin ⟨1,-1,0⟩ (P.M s)) L
set_option maxHeartbeats 2000000 in
def eps (s : Nat) : Int := if s%2=0 then 1 else -1
set_option maxHeartbeats 2000000 in
def row (s : Nat) (u : Vec) := sm (eps s) (lin u (P.M s))
set_option maxHeartbeats 2000000 in
def front (s : Nat) := sm (eps s) (P.M s).a
set_option maxHeartbeats 2000000 in
def link (s e : Nat) :=
 let y := 2*P.F.next sys (s/2) e
 if P.row s (T 0).a = lin (P.front y) (T e) then y else y+1
set_option maxHeartbeats 2000000 in
def test (s : Nat) :=
 P.mis s || (Atlas.parallel 5 (lin L (P.M s)) L &&
 allN 3 fun e => decide (P.row s (T 0).a = lin (P.front (P.link s e)) (T e)))
set_option maxHeartbeats 2000000 in
def face (s j : Nat) :=
 if j%8<4 then wall 0 j else P.row s (wall 0 (j%8-4))
set_option maxHeartbeats 2000000 in
def findK (s w : Nat) :=
 let k := s+(2*P.q+2)*w
 let i := (k+nn P.d (k%P.lenA) P.A)%P.lenB
 nn P.D i P.B
set_option maxHeartbeats 2000000 in
def rank (k : Nat) := k%2^P.R
set_option maxHeartbeats 2000000 in
def axis (k : Nat) : Vec :=
 let f := fun i => (nn P.bits (3*(k/2^P.R-1)+i) P.axes : Int) - 2^(P.bits-1)
 ⟨f 0,f 1,f 2⟩
set_option maxHeartbeats 2000000 in
def traceA (e k l : Nat) :=
 let a := P.axis k
 let b := P.axis l
 decide (0 < mass a ∧ mass a<830123 ∧
   (act (T e) a=sm 5 b ∨ act (T e) a=sm (-5) b))
set_option maxHeartbeats 2000000 in
def easy (s w : Nat) :=
 let k := P.findK s (w%3^(P.h-1))
 let l := P.findK (P.link s (w%3)) (w/3)
 decide (P.rank l<P.rank k) || (decide (P.rank l=P.rank k) && P.traceA (w%3) k l)
set_option maxHeartbeats 2000000 in
def clash (f : Nat → Vec) (m u : Nat) :=
 let v := fun i => f (nn m i (u/2))
 conflict (v 0) (v 1) (v 2) (v 3)
set_option maxHeartbeats 2000000 in
def extend (f : Nat → Vec) (b : Vec → Vec) (s t i : Nat) :=
 if i/8=t then b (P.face s i) else f i
set_option maxHeartbeats 2000000 in
abbrev Scan := Nat → Nat → Nat → Nat → (Nat → Vec) → (Vec → Vec) → Option Nat
set_option maxHeartbeats 2000000 in
def gate (s t u : Nat) (g : Nat → Vec) (w : Option Nat) :=
  if P.mis s then some u else
  if u%2=1 then
    let m := Nat.log2 (8*(t+1)-1)+1
    if clash g m u then some (u >>> (1+4*m)) else none
  else w
set_option maxHeartbeats 2000000 in
def many (f : Nat → Nat → Option Nat) (u : Nat) :=
 (f 0 (u/2)).bind fun i => (f 1 i).bind (f 2)
set_option maxHeartbeats 2000000 in
def tree (r : Nat) (a : Nat) : Scan :=
 Nat.rec (motive:=fun _ => Scan)
 (fun t s w u f b => P.gate s t u (P.extend f b s t) (if P.easy r w then some (u/2) else none))
 (fun _ prev t s w u f b =>
    let g := P.extend f b s t
    P.gate s t u g (many (fun e v => prev (t+1) (P.link s e) (w+3^t*e) v g
      (fun x => b (lin x (T e)))) u)) a
set_option maxHeartbeats 2000000 in
def check (s : Nat) :=
 (P.tree s P.h 0 s 0 (P.payload >>> nn P.cnt s P.offsets) (fun _ => ⟨1,0,0⟩) id).isSome
set_option maxHeartbeats 2000000 in
def board := allN (2*P.q+2) fun s => P.test s && P.check s
structure Right : Prop where
 valid : P.F.Valid sys
 p5 : ¬ (5:ℤ)∣P.q
 size : 0<P.h
 cert : P.board=true
variable {P : MapQ} {s : ℕ} {x : Pt n}
set_option maxHeartbeats 2000000 in
lemma Right.pos (k : P.Right) : 0<(P.q:ℤ) := by
  exact_mod_cast (show 0<P.q from k.valid.prime.pos)
structure At (P : MapQ) (x : Pt n) (s : ℕ) : Prop where
 onLine : P.F.On (s/2) x
 positive : 0<dot (P.front s) x
set_option maxHeartbeats 2000000 in
lemma At.lt (l : P.At x s) : s<2*P.q+2 := by
  have f : s/2≤P.q := l.onLine.1
  omega
set_option maxHeartbeats 2000000 in
lemma At.info (l : P.At x s) (k : P.Right) : P.test s=true ∧ P.check s=true :=
  (Bool.and_eq_true _ _).mp (all_ok k.cert s l.lt)
set_option maxHeartbeats 2000000 in
lemma leftSm (u v : Vec) (i : ℤ) : dot (sm i u) v=i*dot u v := by
  simp only [dot,sm];ring
set_option maxHeartbeats 2000000 in
lemma At.image (l : P.At x s) (k : P.Right) (g : Stuck n) :
    P.mis s≠true ∧ ∃ y : Pt n, ∀ u, dot (P.row s u) x=(P.q:ℤ)*dot u y := by
  obtain ⟨y,r,o⟩ := k.valid.img l.onLine
  change act (P.M s) x=sm P.q y at r
  change Q wt y=Q wt x at o
  rw [qwt,qwt,x.prop.1] at o
  have pr : Prime (5:ℤ) := by decide
  have b (u : Vec) (h : Atlas.parallel 5 (lin u (P.M s)) L=true) : 5∣dot u y := by
    have e := Atlas.par pr _ _ x h (by simpa [dot,L,plane] using x.prop.2.2)
    rw [dlin,r,dot_right] at e
    exact (pr.dvd_or_dvd e).resolve_left k.p5
  have m : P.mis s≠true := by
    intro e
    rcases Bool.or_eq_true _ _|>.mp e with e|e
    · exact bad_add g o (by simpa [dot] using b ⟨1,1,0⟩ e)
    · exact bad_sub g o (by simpa [dot,sub_eq_add_neg] using b ⟨1,-1,0⟩ e)
  have h := ((Bool.and_eq_true _ _).mp (((Bool.or_eq_true _ _).mp (l.info k).1).resolve_left m)).1
  have e : plane y := by simpa [dot,L,plane] using b L h
  have z := l.positive
  rw [front,leftSm,show dot (P.M s).a x=(P.q:ℤ)*y.x from congrArg Vec.x r,mul_left_comm] at z
  have a := pos_of_mul_pos_right z k.pos.le
  have t : mass (sm (eps s) y)=n ∧ upright (sm (eps s) y) := by
    refine ⟨?_,a,?_⟩
    · unfold eps;split <;> simpa [mass,sm] using o
    · unfold plane at e ⊢
      unfold eps;split <;> simp [sm] <;> omega
  refine ⟨m,⟨_,t⟩,fun u => ?_⟩
  change _=(P.q:ℤ)*dot u (sm (eps s) y)
  rw [row,leftSm,dlin,r,dot_right,dot_right,mul_left_comm]
set_option maxHeartbeats 2000000 in
lemma At.facepos (l : P.At x s) (k : P.Right) (g : Stuck n) (j : ℕ) :
    0<dot (P.face s j) x := by
  unfold face
  split
  · exact room g x j
  obtain ⟨_,y,e⟩ := l.image k g
  rw [e];exact mul_pos k.pos (room g _ _)
set_option maxHeartbeats 2000000 in
lemma At.step (l : P.At x s) (k : P.Right) (g : Stuck n) :
    P.At (jump g x) (P.link s (tick g x)) := by
  obtain ⟨m,y,e⟩ := l.image k g
  have h := ((Bool.and_eq_true _ _).mp (((Bool.or_eq_true _ _).mp (l.info k).1).resolve_left m)).2
  have u : tick g x<3 := ub _
  have w : (P.link s (tick g x))/2=P.F.next sys (s/2) (tick g x) := by
    simp only [link];split <;> omega
  constructor
  · rw [w];exact k.valid.move l.onLine u (fw g x)
  have a := e (T 0).a
  rw [of_decide_eq_true (all_ok h _ u),dlin,fw,dot_right] at a
  have z : dot (T 0).a y=5*(jump g y).val.x := congrArg Vec.x (fw g y)
  rw [z] at a
  have := mul_pos k.pos (mul_pos (by decide : (0:ℤ)<5) (jump g y).prop.2.1)
  omega
structure Run (P : MapQ) (g : Stuck n) where
 x : ℕ → Pt n
 s : ℕ → ℕ
 ok : ∀ i,P.At (x i) (s i)
 clean : ∀ i,Lane.Clean (x i)
 succ : ∀ i,x (i+1)=jump g (x i)
 turn : ∀ i,s (i+1)=P.link (s i) (tick g (x i))
namespace Run
variable {g : Stuck n} (X : Run P g)
set_option maxHeartbeats 2000000 in
def d (i : ℕ) := tick g (X.x i)
set_option maxHeartbeats 2000000 in
lemma digit (i : ℕ) : X.d i<3 := ub _
set_option maxHeartbeats 2000000 in
lemma move (i : ℕ) : act (T (X.d i)) (X.x i)=sm 5 (X.x (i+1)) := by
  rw [X.succ];exact fw g _
set_option maxHeartbeats 2000000 in
def word : ℕ → ℕ → ℕ
 | 0,_ => 0
 | t+1,i => X.d i+3*word t (i+1)
set_option maxHeartbeats 2000000 in
lemma short (t i : ℕ) : X.word t i<3^t := by
  induction t generalizing i with
  | zero => simp [word]
  | succ t ih =>
    rw [word,pow_succ]
    have := ih (i+1)
    have := X.digit i
    omega
set_option maxHeartbeats 2000000 in
lemma more (t i : ℕ) : X.word t i+3^t*X.d (i+t)=X.word (t+1) i := by
  induction t generalizing i with
  | zero => simp [word]
  | succ t ih =>
    rw [word,word,←ih,pow_succ,show i+(t+1)=i+1+t by omega]
    ring
set_option maxHeartbeats 2000000 in
lemma cut (t i : ℕ) : X.word (t+1) i%3^t=X.word t i := by
  rw [←X.more,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (X.short t i)]
set_option maxHeartbeats 2000000 in
def cell (i : ℕ) := P.findK (X.s i) (X.word (P.h-1) i)
set_option maxHeartbeats 2000000 in
lemma notClash (x : Vec) (f : ℕ → Vec) (m u : ℕ) (h : ∀ j,0<dot (f j) x) : clash f m u≠true :=
  noConflict _ _ _ _ _ (h (nn m 0 (u/2))) (h (nn m 1 (u/2))) (h (nn m 2 (u/2))) (h (nn m 3 (u/2)))
set_option maxHeartbeats 2000000 in
lemma passedGate {s t u v : ℕ} {w : Option ℕ} {f : ℕ → Vec} {x : Vec}
    (m : P.mis s≠true) (D : ∀ j,0<dot (f j) x) (h : P.gate s t u f w=some v) : w=some v := by
  have H := notClash _ _ (Nat.log2 (8*(t+1)-1)+1) u D
  simp only [gate,if_neg m,if_neg H] at h
  split at h <;> first | exact h | contradiction
set_option maxHeartbeats 2000000 in
lemma branch {f : ℕ → ℕ → Option ℕ} {u v : ℕ} (h : many f u=some v) {j : ℕ} (e : j<3) :
    ∃ r w,f j r=some w := by
  obtain ⟨i,h0,H⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨i1,h1,h2⟩ := Option.bind_eq_some_iff.mp H
  interval_cases j
  · exact ⟨_,_,h0⟩
  · exact ⟨_,_,h1⟩
  · exact ⟨_,_,h2⟩
set_option maxHeartbeats 900000 in
set_option maxHeartbeats 2000000 in
lemma reach (k : P.Right) (i a t u v : ℕ) (f : ℕ → Vec) (b : Vec → Vec) (e : t+a=P.h)
    (A : ∀ j,0<dot (f j) (X.x i))
    (B : ∀ z,0<dot z (X.x (i+t)) → 0<dot (b z) (X.x i))
    (h : P.tree (X.s i) a t (X.s (i+t)) (X.word t i) u f b=some v) :
    P.easy (X.s i) (X.word P.h i)=true := by
  induction a generalizing t u v f b
  all_goals
    have l := X.ok (i+t)
    have D (j : ℕ) : 0<dot (P.extend f b (X.s (i+t)) t j) (X.x i) := by
      unfold extend;split
      · exact B _ (l.facepos k g j)
      · exact A _
  case zero =>
      have J := passedGate (t:=t) (u:=u) (w:=if P.easy (X.s i) (X.word t i) then some (u/2) else none)
        (v:=v) (l.image k g).1 D h
      have E : t=P.h := by omega
      rw [←E]
      split at J
      · assumption
      · contradiction
  case succ a ih =>
      let f' := P.extend f b (X.s (i+t)) t
      let go := fun j r => P.tree (X.s i) a (t+1) (P.link (X.s (i+t)) j) (X.word t i+3^t*j)
        r f' (fun z => b (lin z (T j)))
      have J := passedGate (t:=t) (u:=u) (v:=v) (w:=many go u) (l.image k g).1 D h
      obtain ⟨r,w,R⟩ := branch J (X.digit (i+t))
      have U : P.tree (X.s i) a (t+1) (X.s (i+(t+1))) (X.word (t+1) i) r
          f' (fun z => b (lin z (T (X.d (i+t)))))=some w := by
        rw [←X.more,←Nat.add_assoc,X.turn]
        exact R
      refine ih (t+1) r w _ _ (by omega) D ?_ U
      intro z p
      apply B
      rw [dlin,X.move,dot_right]
      exact mul_pos (by decide) p
set_option maxHeartbeats 2000000 in
lemma done (k : P.Right) (i : ℕ) :
    P.rank (X.cell (i+1))<P.rank (X.cell i) ∨
    P.rank (X.cell (i+1))=P.rank (X.cell i) ∧ P.traceA (X.d i) (X.cell i) (X.cell (i+1))=true := by
  obtain ⟨v,e⟩ := Option.isSome_iff_exists.mp ((X.ok i).info k).2
  have h := X.reach k i P.h 0 _ v (fun _ => ⟨1,0,0⟩) id (by omega)
    (fun j => by simpa [dot] using (X.x i).prop.2.1) (fun z p => p) e
  let b := P.h-1
  have z : P.h=b+1 := by have := k.size;unfold b;omega
  have w : X.word P.h i%3^(P.h-1)=X.word b i := by exact z.symm ▸ X.cut b i
  have t : X.word P.h i%3=X.d i ∧ X.word P.h i/3=X.word b (i+1) := by
    rw [z,word];have := X.digit i;omega
  simp only [easy,w,t.1,t.2,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  unfold cell;rw [X.turn]
  exact h
end Run
variable {a b y z : Vec} {i : ℕ} {r : ℤ}
set_option maxHeartbeats 2000000 in
def per (x a : Vec) := sub (sm (mass x) a) (sm (dot (mu wt x) a) x)
set_option maxHeartbeats 2000000 in
lemma per0 (x a : Vec) : dot (mu wt x) (per x a)=0 := by
  rw [per,ds,dot_right,dot_right,←qwt];unfold Q;ring
set_option maxHeartbeats 2000000 in
lemma len (x a : Vec) : mass (per x a)=mass x*(mass x*mass a-dot (mu wt x) a^2) := by
  simp only [mass,per,sub,sm,dot,mu,wt];ring
set_option maxHeartbeats 2000000 in
lemma perSize (c : Lane.Clean y) (p : 830123 ≤ mass y)
    (l : 0 < mass a) (t : mass a<830123) : 0 < mass (per y a) := by
  by_contra! q
  have w : per y a=⟨0,0,0⟩ := by
    generalize per y a=z at q ⊢
    simp only [mass] at q
    obtain ⟨u,v,r⟩ := z
    simp only [Vec.mk.injEq] at q ⊢
    constructor
    · nlinarith [sq_nonneg v,sq_nonneg r]
    constructor
    · nlinarith [sq_nonneg u,sq_nonneg r]
    · nlinarith [sq_nonneg u,sq_nonneg v]
  have j : Dvd (mass y) (sm (dot (mu wt y) a) y) := by
    have e : sm (dot (mu wt y) a) y=sm (mass y) a := by
      simp only [per,sub,Vec.mk.injEq,sub_eq_zero] at w
      exact (show sm (mass y) a=sm (dot (mu wt y) a) y by
        generalize sm (mass y) a=u at w ⊢
        generalize sm (dot (mu wt y) a) y=v at w ⊢
        cases u;cases v;simp only [Vec.mk.injEq];exact w).symm
    rw [e];exact dscale (dvd_refl _) _
  have h : 0<N y := by
    simp only [N,dot,←sq,mass] at p ⊢
    nlinarith [sq_nonneg y.y,sq_nonneg y.z]
  obtain ⟨k,hk⟩ := Ham.clean_dvd (a:=dot (mu wt y) a) c h j.1 j.2.1 j.2.2
  have e := len y a
  rw [w,hk,show mass ⟨0,0,0⟩=0 by decide,mul_pow,sq (mass y),mul_assoc,←mul_sub] at e
  have z := (mul_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left (by omega))).resolve_left (by omega)
  by_cases b : k=0
  · simp [b] at z;omega
  have : 1≤k^2 := by nlinarith [show k≤-1 ∨ k≥1 by omega]
  nlinarith
set_option maxHeartbeats 2000000 in
lemma polar (x a : Vec) : mass (add x a)=mass x+mass a+2*dot (mu wt x) a := by
  simp only [mass,add,dot,mu,wt];ring
set_option maxHeartbeats 2000000 in
lemma transport {x : Vec} (d : i<3) (u : act (T i) x=sm 5 y)
    (v : act (T i) a=sm r b) : act (T i) (per x a)=sm r (per y b) := by
  have t := tmass d x
  have j : ∀ k z,mass (sm k z)=k^2*mass z := by intros;simp only [mass,sm];ring
  rw [u,j] at t
  have m : mass y=mass x := by linarith only [t]
  have k := tmass d (add x a)
  rw [polar, show act (T i) (add x a)=add (act (T i) x) (act (T i) a) by
    simp only [act,da];rfl,polar,tmass d,tmass d,u,v] at k
  have e : 5*dot (mu wt x) a=r*dot (mu wt y) b := by
    simp only [dot,mu,sm] at k ⊢;linarith only [k]
  have q (c z : Vec) : act (T i) (sub c z)=sub (act (T i) c) (act (T i) z) := by
    simp only [act,ds];rfl
  rw [per,per,q,act_sm,act_sm,u,v,m]
  simp only [sub,sm,Vec.mk.injEq]
  exact ⟨by linear_combination -y.x*e,by linear_combination -y.y*e,by linear_combination -y.z*e⟩
set_option maxHeartbeats 2000000 in
lemma fifth (g : Stuck n) (x : Pt n) (d : i<3)
    (a : 5∣dot (rev i).a z) (b : 5∣dot (T 0).a z) (c : dot (mu wt x) z=0) :
    Dvd 5 z := by
  have h : ¬5∣2*x.val.x+x.val.y := by
    intro e
    have j := res x.prop.2.2
    rw [x.prop.1,residue,Int.emod_eq_zero_of_dvd e] at j
    norm_num at j
    have := g.mod5
    omega
  have l := x.prop.2.2
  simp [dot,T] at b
  have u : 5∣z.x+2*z.y+z.z := by omega
  have v : 5∣(2*x.val.x+x.val.y)*(2*z.x+z.y) := by
    rw [show (2*x.val.x+x.val.y)*(2*z.x+z.y)=dot (mu wt x) z -
        (x.val.x+2*x.val.y+x.val.z)*z.z+(x.val.x+2*x.val.y)*(z.x+2*z.y+z.z)-5*x.val.y*z.y by
          simp only [dot,mu,wt];ring,c]
    exact dvd_sub (dvd_add (dvd_sub (dvd_zero _) (dvd_mul_of_dvd_left l _))
      (dvd_mul_of_dvd_right u _)) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have j := ((show Prime (5:ℤ) by decide).dvd_or_dvd v).resolve_left h
  interval_cases i <;> simp [rev,dot] at a <;> unfold Dvd <;> omega
set_option maxHeartbeats 2000000 in
def travels (i : ℕ) (x y : Vec) := act (T i) x=sm 5 y ∨ act (T i) x=sm (-5) y
set_option maxHeartbeats 2000000 in
lemma backTravel (d : i<3) (h : travels i a b) :
    act (rev i) b=sm 5 a ∨ act (rev i) b=sm (-5) a := by
  rcases h with h|h
  · exact Or.inl (rev_eq d h)
  right
  have u := backwards d a
  rw [h,act_sm] at u
  generalize act (rev i) b=w at u ⊢
  cases w
  simp only [sm,Vec.mk.injEq] at u ⊢
  omega
set_option maxHeartbeats 2000000 in
lemma divmove {R : Mat} (p : 0<r) (k : act R (sm r z)=sm 5 y ∨ act R (sm r z)=sm (-5) y)
    (h : Dvd r y) : 5∣dot R.a z := by
  obtain ⟨u,rfl⟩ := Bound.mul_witness h
  rcases k with k|k <;> rw [act_sm] at k
  · exact ⟨u.x,mul_left_cancel₀ p.ne' ((congrArg Vec.x k).trans (mul_left_comm _ _ _))⟩
  · have w : r*dot R.a z=(-5)*(r*u.x) := congrArg Vec.x k
    exact ⟨-u.x,mul_left_cancel₀ p.ne' (by rw [w];ring)⟩
set_option maxHeartbeats 2000000 in
lemma grow5 {j : ℕ} (g : Stuck n) (x : Pt n) (d : i<3) (e : travels i a b) (f : travels j b y)
    (k : 0<r) (A : Dvd r a) (B : Dvd r b) (C : Dvd r y) (h : dot (mu wt x) b=0) :
    Dvd (5*r) b := by
  obtain ⟨w,t⟩ := Bound.mul_witness B
  have F := backTravel d e
  rw [t] at F f h ⊢
  rw [dot_right] at h
  have L := fifth g x d (divmove k F A) (divmove (R:=T j) k f C)
    ((mul_eq_zero.mp h).resolve_left k.ne')
  rw [mul_comm]
  exact ⟨mul_dvd_mul_left _ L.1,mul_dvd_mul_left _ L.2.1,mul_dvd_mul_left _ L.2.2⟩
set_option maxHeartbeats 2000000 in
lemma lowRank {k : ℕ} (f : ℕ → ℕ) (l : ∀ n≥k, f (n+1)≤f n) :
    ∃ m≥k,∀ n≥m,f (n+1)=f n := by
  classical
  have ex : ∃ a,∃ n≥k,f n=a := ⟨_,k,le_rfl,rfl⟩
  obtain ⟨m,b,e⟩ := Nat.find_spec ex
  have least (n : ℕ) (t : k≤n) : Nat.find ex≤f n := Nat.find_min' ex ⟨n,t,rfl⟩
  have d (n : ℕ) (t : m≤n) : f n=Nat.find ex := by
    induction n,t using Nat.le_induction with
    | base => exact e
    | succ n y ih => exact le_antisymm ((l n (by omega)).trans ih.le) (least _ (by omega))
  exact ⟨m,b,fun n t => (d _ (by omega)).trans (d _ t).symm⟩
set_option maxHeartbeats 2000000 in
lemma endgame {g : Stuck n} (X : Run P g) (k : P.Right) (e : 830123≤n) : False := by
  obtain ⟨s,_,l⟩ := lowRank (k:=0) (fun i => P.rank (X.cell i))
    fun i _ => (X.done k i).elim le_of_lt fun j => j.1.le
  let a := fun i => P.axis (X.cell i)
  let b := fun i => per (X.x i) (a i)
  have f (i : ℕ) (h : s ≤ i) : 0 < mass (a i) ∧ mass (a i)<830123 ∧ travels (X.d i) (a i) (a (i+1)) :=
    by unfold travels;exact of_decide_eq_true (((X.done k i).resolve_left (not_lt_of_ge (l i h).ge)).2)
  have u (i : ℕ) (h : s ≤ i) : travels (X.d i) (b i) (b (i+1)) := by
    rcases (f i h).2.2 with v|v
    · exact Or.inl (transport (X.digit i) (X.move i) v)
    · exact Or.inr (transport (X.digit i) (X.move i) v)
  have d (t i : ℕ) (h : s+t ≤ i) : Dvd ((5:ℤ)^t) (b i) := by
    induction t generalizing i with
    | zero => simp [Dvd]
    | succ t ih =>
      obtain _|i := i
      · omega
      rw [pow_succ']
      exact grow5 g (X.x (i+1)) (X.digit i) (u i (by omega)) (u (i+1) (by omega))
        (by positivity) (ih _ (by omega)) (ih _ (by omega)) (ih _ (by omega)) (per0 _ _)
  obtain ⟨t,h⟩ := pow_unbounded_of_one_lt ((n:ℤ)*(n*830123)) (show (1:ℤ)<5 by decide)
  let i := s+t
  obtain ⟨ha,hb,_⟩ := f i (by unfold i;omega)
  have j := (X.x i).prop.1
  have G := perSize (X.clean i) (by omega) ha hb
  have M : mass (b i)≤(n:ℤ)*(n*830123) := by
    unfold b;rw [len,j]
    exact mul_le_mul_of_nonneg_left ((sub_le_self _ (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hb.le (by omega))) (by omega)
  have E : (5:ℤ)^t∣mass (b i) := by
    rw [←qwt];exact dd _ (d t i le_rfl)
  exact (M.trans_lt h).not_ge (Int.le_of_dvd G E)
set_option maxHeartbeats 2000000 in
lemma first (three : Three) (o : n%2=1) (j : ¬3∣n) (g : Stuck n) :
    ∃ v : Pt n,Lane.Clean v := by
  obtain ⟨v,c,e,b⟩ := evenP three o
  obtain ⟨w,h,i,k,rfl⟩ := coord (by push_cast at e;exact e) j b o
  obtain ⟨s,t,l⟩ := fit g h
  refine ⟨⟨_,(flMass s t w).trans h,l⟩,?_⟩
  intro p hp u
  apply c p hp
  suffices q : Dvd p w by
    obtain ⟨a,b,d⟩ := q
    have K {z : ℤ} (i : Bool) (h : (p:ℤ)∣z) : (p:ℤ)∣EvenNet.sg i z := by
      cases i <;> simp [EvenNet.sg,h]
    exact ⟨dvd_sub (dvd_mul_of_dvd_right b _) (dvd_mul_of_dvd_right d _),
      K _ (dvd_add (dvd_add (dvd_mul_of_dvd_right a _) (dvd_mul_of_dvd_right b _)) d),
      K _ (dvd_add (dvd_add (dvd_mul_of_dvd_right a _) (dvd_mul_of_dvd_right b _)) d)⟩
  change Dvd p (flipB t (flipA s w)) at u
  unfold flipB at u;split_ifs at u <;> cases s <;> simpa [Dvd,flipA,EvenNet.sg] using u
set_option maxHeartbeats 2000000 in
lemma seed (k : P.Right) (g : Stuck n) (x : Pt n) {d : ℕ} (m : (d^2+6*n)%P.q=0) :
    ∃ s,P.At x s := by
  have h : P.F.split (Q P.F.p x) := by
    refine ⟨d,?_⟩
    change (P.q:ℤ)∣(d:ℤ)^2+3*2*Q wt x
    rw [qwt,x.prop.1]
    norm_num;exact_mod_cast Nat.dvd_of_mod_eq_zero m
  have f : (3:ℤ)<P.F.q := by exact_mod_cast k.valid.large
  obtain ⟨i,b,e⟩ := Atlas.cover k.valid.prime k.valid.cn rfl
    (fun h => f.not_ge (Int.le_of_dvd (by decide : (0:ℤ)<3) h))
    (fun h => (show (2:ℤ)<P.F.q by omega).not_ge (Int.le_of_dvd (by decide : (0:ℤ)<2) h)) _ h
  have l : P.F.On i x := ⟨b,e⟩
  obtain ⟨y,r,a⟩ := k.valid.img l
  change Q wt y=Q wt x at a
  rw [qwt,qwt,x.prop.1] at a
  have y0 := tilt g a
  have t : dot (P.F.mat i).a x=(P.q:ℤ)*y.x := congrArg Vec.x r
  have : y.x≠0 := by intro e;rw [e,abs_zero] at y0;exact (abs_nonneg _).not_gt y0
  rcases this.lt_or_gt with u|u
  · refine ⟨2*i+1,by rw [show (2*i+1)/2=i by omega];exact l,?_⟩
    rw [front,leftSm,M,show (2*i+1)/2=i by omega,t,eps,if_neg (by omega)]
    have := mul_neg_of_pos_of_neg k.pos u
    omega
  · refine ⟨2*i,by rw [show 2*i/2=i by omega];exact l,?_⟩
    rw [front,leftSm,M,show 2*i/2=i by omega,t,eps,if_pos (by omega),one_mul]
    exact mul_pos k.pos u
set_option maxHeartbeats 2000000 in
lemma close (k : P.Right) (three : Three) (o : n%2=1) (j : ¬3∣n)
    (e : 830123≤n) (s : n%5=1 ∨ n%5=4) {d : ℕ} (m : (d^2+6*n)%P.q=0) :
    Ordered n := by
  by_contra h
  let g : Stuck n := ⟨s,h⟩
  obtain ⟨x,c⟩ := first three o j g
  obtain ⟨r,l⟩ := seed k g x m
  let V : ℕ → Pt n := fun i => (jump g)^[i] x
  let S : ℕ → ℕ := Nat.rec r fun i z => P.link z (tick g (V i))
  have a (i) : V (i+1)=jump g (V i) := Function.iterate_succ_apply' _ _ _
  have ok (i) : P.At (V i) (S i) := by
    induction i with
    | zero => exact l
    | succ i ih => rw [a];exact ih.step k g
  have clean (i) : Lane.Clean (V i) := by
    induction i with
    | zero => exact c
    | succ i ih =>
      rw [a];exact strip g (jump g (V i)).prop.1 (ub _) (fw g (V i)) ih
  exact endgame ⟨V,S,ok,clean,a,fun _ => rfl⟩ k e
set_option maxHeartbeats 2000000 in
def z11 : MapQ := ⟨11,1,1,1,8,0x4381414cd04a5c82f94700dd6994bae43d950f926b2996486e1e10e9601f130,3,0,3,1,0,24,0,0x400001004003100400,0x8f7b2c713,0xbfb2b2b2b2b2a5a3a3a39694949487635654473a271a0d00,0x3eb8278479c27444e88beb87fd417444f10f58df5c17a47e43cc1⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma pass11 : z11.Right := by
  exact ⟨⟨by decide,by decide,rfl,by unfold Atlas.conic;decide,by decide +kernel,by decide⟩,
    by decide,by decide,by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def z13 : MapQ := ⟨13,0,2,1,9,0x37eda4fec35f565958b0c3e28c1ecbe99cf1af990ec8f5c1890e968d5e8a88f454e767985,3,0,2,1,0,28,0,0x100022001000,0x3cd0d,0x9bcde6f379545e2f178bc5e14fd78375a0bd55a7922843b990ae4a1e8c01a00,0x7c85f4a9750fd43e2173185e2178f05e3c173479c3d11f90f5384e88e447d67943fe20fd30dcb1⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
lemma pass13 : z13.Right := by
  exact ⟨⟨by decide,by decide,rfl,by unfold Atlas.conic;decide,by decide +kernel,by decide⟩,
    by decide,by decide,by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def z17 : MapQ := ⟨17,1,6,1,8,0x11b54e4feed7e4462f8644308b81bb0f0f64a3d8150ac53abef297e343bd793d14cee4fa652b5d4959c94abc22186b7,3,2,3,1,0,36,0,0x800e0000003020000040000000,286,0xcccabdab9e9b998c8c8c8c8c8c8c7f7c6f5d5b4e412f2210030000000000000000000000,0x1d6339c3f48374441cd1f998ea1f8f0472c7a87fc217a47d286e588⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
lemma pass17 : z17.Right := by
  exact ⟨⟨by decide,by decide,rfl,by unfold Atlas.conic;decide,by decide +kernel,by decide⟩,
    by decide,by decide,by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def z19 : MapQ := ⟨19,0,5,1,9,0xde962ec84ca6ef6f92192631994a82c3e7133729b0f53c966d4e5445686df95db4da1dc24a53c6596cb0dd9094de8cb2d46f9014,4,2,4,1,0,40,0,0x10000400000010000010c010c0200000200008,0x87ac897b8,0x8d46a0efa7d3e9daeb6cb3198cc6633172ac562b1348d3d1b4d65e258f8782f1607c3e1f0f87c380f0783c0400,0x1e9417acf9a27f085d43f4a29ce1f4a1be23fcc13a867347f8827444e888e708e88fc44⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
lemma pass19 : z19.Right := by
  exact ⟨⟨by decide,by decide,rfl,by unfold Atlas.conic;decide,by decide +kernel,by decide⟩,
    by decide,by decide,by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def z23 : MapQ := ⟨23,1,7,3,11,0xf79594baf73f5e21b64b2654887bb6c36ce798931294dcb21cc73f4f330ab52658494cb3731353305b50c351cc0684b36021bf5b2cb3c86fe0d90552872ab,6,2,5,4,6,19,0x10008,0x8001160c020a2a0040,0x1c9ea919a9096641b9a07e2,0xbbb742e1cd09872da5b4b696d2da5b4b695327247c8290520a2fc5288b0e215c087f6f61e5ad8596af9589bf364694cc0aa1542a84e8901061803006007a0c011800,0x3983f21e8887e5e0ffa102ffb42ffc207fa1025ec206ee902bda40dc3607e3f02f87408a88f50fa23f41c58f447ac43fc63750e223f11e58f970fda8af88fd387c782e6887f5e07e4f03f0e817c9e07fa1025e560ffa207ff1032f2206bd940de440ce88f387c23f5c13fe502f87c0feda05f0f81f87c087d5a24f8f40bfa102fea40ff42047347e8bd63fa409fd1017fc407e4f07fd1c55ec404ff880979101fe880fc7e07e1d023e67e21ea1f9507c782fa70fd085f11f08fd73feb8e⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
lemma pass23 : z23.Right := by
  exact ⟨⟨by decide,by decide,rfl,by unfold Atlas.conic;decide,by decide +kernel,by decide⟩,
    by decide,by decide,by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def z31 : MapQ := ⟨31,0,14,1,10,0x7c5c508836899e868dd3a7af1ed91fa91b164532a35d6c5d9e704983579f1437cb8cbf21e977646840aa112b1698b6c312941bf31cf90596490ecf2925921b299b5d91dc83d904fc6757b021698c0d078441c1b2,4,1,4,1,0,64,0,0x1000060000002000180a00080000002000000000100000140a000,0x87ac897b8958987,0x8560882208822087edee785be6c59e6458461184609755a145515454e1364a51c43cfb3e4ec3a8dd374dd36cce338ce338ce304bf2fcbf2c88f23c8f23c8f2086f1bc6f1883f0c81e0700f0340000000,0x3ac7cb1ee8f50fe23e5c3f4a0ba23e3c13963f1139a3e33f3e0ff105cc13983d53e88bc7821d113a227c879a27c87d287ef457785e9c5750ff883edc17385f4830f089d11⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
lemma pass31 : z31.Right := by
  exact ⟨⟨by decide,by decide,rfl,by unfold Atlas.conic;decide,by decide +kernel,by decide⟩,
    by decide,by decide,by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def z37 : MapQ := ⟨37,0,7,1,10,0x1144325cf830dc343f2cd51be0a496db0c13edbab3443d2a1bcf0b5c7b172bef37166fbfa60f55a95770ca0646503c324929ce886cad6b6c57b3cdca9860815eaedcc4a1b934b986365837ad014e250ab9aa357d4b9e66f62fd0c58a86e38092d168ab29,3,2,4,1,0,76,0,0x1000000500820000020100000000000000000002000000000005001000010080000,0x23d9c,0xde756d5b56d5b56ccf26c66f5bd6f5bd6f5b4ac5b0ab5aa2a6a8e96a5a96a266694e468ce268660c8320c7fdf2795d8719b96e5b9659895f1595655951939459093dcea3a8ea3a8ea3a8ea39cda334a92708f1b05f1303f0c8300c03008c00,0x3a23e541e6a0be903fc417447a87e3c17f105f5c1fae4ba223a23cd1078479c3e9c5f7a2bcb8672c5fc636447c43ee3f30f54fe43e31f4a2b9c3e3c1f1e0ba87d43f1a0f8f05f4c33983e943f4a0b9c3fc4172c47447e23e9437d21de65e58fa507d382f99f8f04ca1f444e70f1387fac2⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
lemma pass37 : z37.Right := by
  exact ⟨⟨by decide,by decide,rfl,by unfold Atlas.conic;decide,by decide +kernel,by decide⟩,
    by decide,by decide,by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def z41 : MapQ := ⟨41,2,5,4,13,0x17e762222f724d9c93eb65151f48a472111a3a372b037a348d8242e324cb353cac623a2ed724b5abe481eca129615ffd19ac972b56c2b5f950c9968acbe400b5250a188bc0dd9b959aa43eb499c2890bfea140dded5668bdd092b3cce55556673239c1990c21a4cd61cba7c3a1cb1,3,3,4,5,24,73,0x20185680e601007004a3782000006e,0x340020004000103100100014121241003001052200100031401032a0022110241010a2315,286,0x92e493e49f24f867430616900f8013ef9f62f6d7b6bdb5ec0ee47723b91daee5b66d3335980be15f0af856fcb715b8adc56c8ae1567ab09534a8d497248524292147ca3b10167fe3f89ea8f3a7093731b64db26d936c9b64d9862730217dcbd45432a1950ca8654329894907e23e41f20f904d425d12808243f8155099049423003901c80e401a000,0x4e3440c1fd0814f1040672a6029e2080cf104045c76049c1980ce2c4049ca9809f1e81f87408e58cf30406788202271a20738d3077fc40fe6d064e3441e798306ff861fcda1cf8f40cf104067982033c47017f420570d813a23d11f87c0fe5a349e238693c5301179583f87c0ff420473853c43892f2392fea0ba23f5c19e60408b8ec09d119e2080cf30a053851030bba40ddd604f88a7066029c1880ce0cc045e4a26f2b064e54c0670660227882033cc1017fc207fa1024f10406798202ff840ff4204f8fc0ff440e7884073953039c6883970d813a23f119c2981ced44741ff1019e60c1ce0c4047c7e0679a2023e3f03f0e8109e21c093873012f238371d813e43cb1f87c0ff42057b4835e560ffa207f0f811e9437447eb93791c339c24e0c40670e6033951017f42053c41014e14c0dfd0810f8fc0ce1cc06798a033c4101271a6033a53033e6f023a23f5c1bd8619d11f8bc1ff46040f9340fc9e0572581b924083e4d03f1f815c9606e490272c79c3fd4313873011791c93e233873019c6880bfe382fe820cf104067982021e7c1fae0bb83d119e628293c53011fb785fe8409ff0c3f9340af2b067970fe842e60f446e3b03754894f30c04fe8c4a70a60738d1037f5e147f085d43013cc10127882033cc9014e0c4067122027c3e04f9fc4ffc2049c1980cf1080c9c29818b9e449cd19e2101a78840aff882a7981033c41013fa10213cc5017c9a07e4f02b92c0dc92049ca8849f2681f93c0ae4b037248139a3d11b8ec084e0c4047d705e63ff840cf104047f5e1e7982033c4285177581b9e409f481fe40bac7f43ff840ff4705fd1c14e5440409e678acf14c149e2080cf10e05fd08117b081bc8209d11⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
lemma pass41 : z41.Right := by
  exact ⟨⟨by decide,by decide,rfl,by unfold Atlas.conic;decide,by decide +kernel,by decide⟩,
    by decide,by decide,by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def z43 : MapQ := ⟨43,0,10,2,10,0xb3ba23fe13183452188d42635594a96c308996afacb3f2694f00c98bc730a9197e79cc3a6d21e22c8693643addadad50ea081ea7d7fd288553d2dd118152e9b22b687c430316aa4ca6b26599bca78661ec65255b60f58b20b4e6273767dd54383e5ac090a5326c820b0f8c214ba65e4fb81c1b4,1,2,2,1,3,11,1,0x9084,0,0xf67c7eebade838ee3b8ee3b8ee3b8ee3b8ee0752d172ecbb2ecbb2ec870fc0af5ba2c5a8a95a226093a4187a11811d775dd7729bd6f5bd6ad9e6799e6457a5e97a5e97a5e97a5e97a5b56054d46519464e527455083d8e9370c52e08b1f84f13c4f1081a0681a0681a0340000000,0x3e43f5c1750f9a3cb1fa60ba237918917b1013a23791033a23f4c5758f963cd1f4e0fa505ef41f1e0be23f11fea0ddd204f1e0ba87f4e1f1e0be43f21bc8a4af69127887e67f4e77707c43795833bc3d11e60f54f9c3e5c378d05f11fea2be23cb1b86c09e21b86c0af6902754ee1b022e49027447fa937b2853dc3cc1⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
lemma pass43 : z43.Right := by
  exact ⟨⟨by decide,by decide,rfl,by unfold Atlas.conic;decide,by decide +kernel,by decide⟩,
    by decide,by decide,by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def z47 : MapQ := ⟨47,1,17,1,10,0x7e311933c7444f765a0050f8af3055dcb36fe1bd56b70d59649b43719c1f1360dc3f2eed358461f2a207b262714f1451b616843037e20f5b874c3d9acc7dad989a494a8de6e4ef64c26263079496a430e3730f3f7adf31306149961e839f32cb3f85384cb2deebadb5113c98612799168a4c6870ab9186f41a5f942f5deb,4,3,5,1,0,96,0,0x40000000000100000400000000000100804000000000080000c00000180000000000000000000000c0000000000000000800000060000000000001,0xedcef82d4,0xe3379d5b49d2749d2749d2749cf329ca729c7309bf2efb32bfafebfacaa0a4e809ce6094e408ce268660c8320c7fdfc7a9dd741bd6c1a368da3659835d9695a5695714f509354d5354d5354d5354a11b438fb3ecfb3b8dc328bd2c09e2789e2789e2447e1f87e1c45f1483f0fc3f0fc3f0fc3f0b42004c00,0x1d11fae09e3c1f6e3bc43d117d30dcc1fae29ea1ee0fbd17e842f90f58ff882e88ff534f90fad0cfa3ff294ee8f50fa23d63e588f6a0ba23d117f105d63e60f447e9026447c43d11e70f707dcb111f90fc45e9457387de8af2e1bd67d43fe31bc42f1e0ba23e9457d0ff88275085d11e68beb92⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
lemma pass47 : z47.Right := by
  exact ⟨⟨by decide,by decide,rfl,by unfold Atlas.conic;decide,by decide +kernel,by decide⟩,
    by decide,by decide,by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def z53 : MapQ := ⟨53,3,51,1,11,0x438784922f113bfcd0e46661fac4ecd0f64d2f9695e5d9e184627ff9f9588957d45a14dff629aa925adcabd124fadd2e9f2cd1e94a05f28dd2ab260906fefedc32e48da565d8b95acc437e3e184b265b47a28fd02ae1f2df6d2b35686d83e002884ff650db57852f311b1445c64d24d9edb879c9eca214e4f96462a2a1f25b6b255d990f8915931889eac2f30d4,3,1,4,1,0,108,0,0x10002000000000000000006000008004000010000000000000000000000400200000000000100000000000000010000000000,0xf6172c713,0x8550aa1542a83b04201bdf7a4f01d9ba0740e81c9b866e8d9db3b676aad21a4348676cb99732e642c398730e602bbd712cf59eb3d55a9e5229fd3926e4c295123a3a45a881102204268190320640c819032063f27b0ef9cd39a734d499c31e5f0b796227e4c8991322644c89913224a4848a1071f43b4700d31a634c630b91582684687b0dc1282504a0941281e8300600c006800,0x3ac7cc1fa0f970df4e17d17f9c2e88ff504e58f58f8502eb1f250dea1e60fc87962fae2ba23f4c97445fd457f515fd4f7c47d67fc4173843b83ee5f10fb97d43dc1eb1f847ac3e21e88ff515f5c17d71df11e88ff50cf08f58ff883fcc573079621d43f50f387a23d63e60fc87b83f21fa43ba23fc417887cb86f1e0ba23d63fae0fd705d11⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
lemma pass53 : z53.Right := by
  exact ⟨⟨by decide,by decide,rfl,by unfold Atlas.conic;decide,by decide +kernel,by decide⟩,
    by decide,by decide,by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def z59 : MapQ := ⟨59,1,3,3,12,0xaefb067a354363d65926f10e14118b443d4568df9341bb8585f204a9c0229c022f24a35a0c3e676150185a7088622a037696c904194a34860a4d08a104d419d6330e6149c3d8b1ac6d99bdc0e7fdf4b23ef364d90e0b06612bec9d965feb1b71d807c382d0e172ab110c0f986ea0cb3f1eb4989b439992f5c66eeeef8b38cff82ca9c1d8f3339e85d7c49997fca6c9c56184200906008944099e3f71c90,4,3,6,5,16,51,0x68810000200002a490a0,0x21400416c200280300600400540200100500600005b040082041048082043020042005a02c04,0xedce3cef89872d4234,0xc92c85c78c55c55c55c48c3bbb8babbabbabbabbabb9eb91b5ab4db40ae8a89a7ca7ca7ca7ca7ca6fa62a559cd9cd9cd99f99298597896b92d8c08b383082381678e75774a74a74a72471770a6bc6af67a6546476246175e95dc5dc5dc55954c53f5325254d74ca4a24a24a249543d43d43d3f63e93c63b93b93b93ac36e36e36e3403332ec2df2df2df25c24f2422352071fa17716a0fd0f00e30c00b30a60a60a609907107107107107106405204503800d000,0x2e3b02fae0ba23e65fa50f8f05d43f90ffc107fa102bbac0af6903fd103fe8828e58f747a8601ff1817c7a043c23d63f93c09ff4811fd0813e9ca7f4205ff0810f9b40be3d021d11e88f387e22f93c0aee9127fc205724815d5605fd08117b28f2f69027c47963f21e88ff107fed02bc8c197b285b9640be1183ff1815ed204f08fcde07e6d02ff840ff4204bd840dec204e88fc46f6506f874097b1017f44047fca157b4811ff6817f5e04007a47f90a3d68ae70f887e94379583baec0bc782f1085cd22c175d813e9823db86e88ff107de82f10ff4105fd0811e21f9340fc9e05ff4c1fe882972481bc8819cd1ea9f707cc3e5c3b9640de4f0deb457446f6902fa40bd42fe8809fb6817e5e0c79f043e4d022f6903792893e23fc63fa61bc23d11ffb40ae2b06f6a2af270e5e560cf88bfe5020bbac0ddd204f50fc9e0fe7d02f93c1ffda1cbc880d88104f90f707aa7ff4817fc4047c47fa283fd78f7c9e07e1d025c9606d2206758fe4d0bf3ec95e562571583bc9c19ce1f90fbd0feb82f90f2c7b8372d817f085f21fae0b9c3e21fae08bc8e49cd1⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
lemma pass59 : z59.Right := by
  exact ⟨⟨by decide,by decide,rfl,by unfold Atlas.conic;decide,by decide +kernel,by decide⟩,
    by decide,by decide,by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def z61 : MapQ := ⟨61,0,9,1,11,0x1f2dc656b890f55cccc2aecef0048df32ea19a514d82aa60cbf4b96f8d93fd043163211c4e2aef8862e4588b265c69b96b08888461080e134753d12bcbe63a2686924fa190a714855ce6c8b52150a85f0b8957904441401ea41113d4887a6744c32bef090e0f813eae4a10976e8c841df4159de491aa72c873b5b3c93d8252815d6b6f199f24b170ef2bd676e8500906b65784d9636767708278d1d914c65b6221b663,3,2,4,1,0,124,0,0x102001000000000000000000000000000000900000009002000000001000000000000000500000000000000001000020000050000000000000000012000,0xb913,0xa995269e539a5947e864ff9e533e67ccf99f33e5649f9251be3143f83903e07c0f804fd5fabf57eafd5fabf57a4f15e2bc5770ed5dabb5746e59b9b666b2d59a4b37648c5d852e75ceb9d6d2cd580af55eabd560a794f29e5229b93726e4dc9b930a5448e9111ba2544a89512a2544a8950c20b3f27b0ef9bc3786f0d499c31e608ba97229e5089a9282364607a8e81ac3245e0af15e2bc4e890106180298300600c01182001a00000000,0x1cb11ce11d11c88fa504f59f997cf83f5c77f30fda8ae88fc47de8bf5c17d0ff9c3fc417f30fe8c2f10f387287e945f4e2b9c3cb11c9437c47ca83e5c37887a222a23e3c17a71cf90f2c7e993f5c37387a23d111d11fa10ba87e3c1f3e0ba87ea1e888fa0ff38df57f10f0a05d63e60ff107f882fe209d11e60fc87a223cb87e5417c47ba3f45e888fa60ff305d43fe72be87d11fa0fd31dd11f50fd207e90ef90fbd27fa9ef308fa709f21⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
lemma pass61 : z61.Right := by
  exact ⟨⟨by decide,by decide,rfl,by unfold Atlas.conic;decide,by decide +kernel,by decide⟩,
    by decide,by decide,by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def z67 : MapQ := ⟨67,0,25,3,12,0xb3de84a64850f31853c7b265adcc164438862f64ccd5ebdd8729114cce525d37e57f966f2ed5b4e11a09111ae85ff1098da64c1d92995498204d82a4683ea5435fa165d0c438a8b452b0d8cc896f07324e2607eb29c0d967ee732532c22bb23399b22e66bcc821b211d5ed1852f9253a561e7fc4874ecc07cd6a586533719b4c8cdb66c3d0e8152751295886091c99486f62c72928586ec9c453d84599b0fb06070ee660cb259ab329dd9bf34118fc021bd30,6,4,7,5,16,49,0x480101702008443a8025,0x208a0400000810a1c1000002806020010107103440023024481828205c1a1408201830600000681c086,0x269649a781a95cc256b06da7275a4656,0x9048e18d48c28b58a889b88e88e88e88185181d8107e57d87b57a877776a75d75974c73f7127057057056f86cc6b16a46a46a467166466466466466466466466466465762f62261e6116045f75ea5ea5ea5ad5a056c55f5445374e44d74ca4bd4bd4bd4bd4bd46a45d45042842842841b3eb3903833833833603533143072fa2ce2ce2ce2c12bd2b02ab26e2612612612542422352092092092092092092092092091fc1ef1c21b51a819b19b19b15c14f1421351020f50f50f50e808f08f08f08207504a03d030000000000,0x1d11fea2fd735f11fa41be43d43888f587a22ffa409ff2811f97831fd10101cd1f2e1dd76041e21f2e1f9505cc1f93418f87c087a479621511fa0fbd0c7fc4043e43f11bda4ade56741ff0811d1107c7a04bc8209f33e88ded205e5c378443c43ce1e58fc8786837b105bc9409d11f8fc08f874080e708f9b448e88fd206d2083ff101fe8808eb1e447a23fc81fefc0ff4205690413ac7d43bda40bf882e708fe840ae49025d5605f26813fe1025e4e0ce60f970fdb8ae60f970fe3d025e4104e60f3847f4204fea0bac61ce105ec206e6902ea10ba23e21fe20ba23e3c11f37831cb1fa2f8f043e1d023ccb111e70dec207e4f063e982e88e4479820b92c1be1d023ac3d11ffb41ae2b06fe9c2af69025447c4372c810fa50bcc3d111fd7835c9604⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
lemma pass67 : z67.Right := by
  exact ⟨⟨by decide,by decide,rfl,by unfold Atlas.conic;decide,by decide +kernel,by decide⟩,
    by decide,by decide,by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def z71 : MapQ := ⟨71,2,20,1,11,0x29969a443d8a4b5f231315d496da1418c067a1b4465a280bf3d6c979fa58de5434cdbf35582a99c11ebb7b28f3e35aed096c17fee63c92dc68eed51e6221062ff96b043bee35168a8960fadf2eff543002c607c129761be419a4748b6136e0f4134f4845218dcc8fcd22f26cf58950f7762258e613cbbe38cd1481c467590df858479adece461e84eb09df14f15c2aa3c4d3a50dfe986f5f88c4ba60839b54a194cd2cb491b3db255a94cc8d514bf45217d930fc1dbe2d9831b0c52e4b,3,2,4,1,0,144,0,0xc020000000000005000000000000000000000000010000000001000000000000c012000000002000000000000010050000000000000000000000000000000209000900000020000,0x47bd913,0x98f3165c4b596b2d651c969131f23545d8bb1762ec5d8b51361dc2e85d0ba1742e816ff9edbce782ed1da3b4722e11bbb54684cd59ab35646c5981af65d2b7167ac2584b09582a3520a0d3b2534a694d232394728e51ca394588a90ea1b43082cff1f13e27c4ef9d238a708d81a334668cc89842c2550aa1542844d4941252303d4790e51ca394728e51a63185c8ac13e2484909212424849092124248490921242484909210a1e03c0780f01e03a8680ca1602303906c0a4148290520a40e01a01a00000000,0xe689ce11fc417307c43ce1f1e0be8a3a23e5417887d38be9457387e9c3f5c37c87ba3d43fea5fa71df21ee0fd707cb86fa40be43fc21799ff9c67d07e43e33e60fc47de82f31beb82f10f307cb87d4c17c87a23cb13a220eb1f987543f4c17447ac23e902e88fa515ce1fa60ff305cb1f3e0bd43ce11d11e620fb5143963e5c37887a23ce1f10e447ccbcb11ea11e91fa60ba863963f213bc3e21⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
lemma pass71 : z71.Right := by
  exact ⟨⟨by decide,by decide,rfl,by unfold Atlas.conic;decide,by decide +kernel,by decide⟩,
    by decide,by decide,by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def z73 : MapQ := ⟨73,0,30,3,12,0x115f625032946d7db2dae4ad6c2190150dd36cb49cebc8004f5910c2460624532b413a9bbb244a1cceaad07cd64ff8b0c385a02a16c1d9d6411db2052ea6dae0032cef5c5d1575ea144c4585b959b97f8be88a6b9de7801f84d2492c887058abb932cda1b07a3172ac431f3b02c68798933c84359768361ee524479afa80c4aeea1593e24ff58798b51a2da21c8e8173687bb2f453576e64b5f2bdea130c93f365cf39b5a3a07b31266bb2259802b0fda29c551c71a503c924904861a4cad80289d91,5,2,5,4,14,44,0x880727019f5011,0xc44000000083a200002a84091043101420c84201000008800001a1,0x11866aabad578c1f5b25764be07,0xe41e34e34e34e27dfbdeedcbdcbdcbdcbdcbdcbdcbdbed7ccf9ceccecceccecceccdfc75c68c5bc49c3cc3cc3cc2fbedbe0bbdbbdbbdbb0b7fb72b06ac5ab8a95a88a65a58a46a399a099393892b91e8e08d38c68c68c68b98ac86f86286286283f8328328328257f77f77f77ea7ad7a07767357287287287287287056f865f6526156085fb5d85815745745745675295295294fc4ef4ef4ef4ef4ef4b64a947c46f4144073fa3c93bc37e3713143072c92bc2af2af2af2a22742671e11d416a15d1331331331331331260c909008307603903903903903903903900d000,0x171b81bd8809d11e58dc9606e49027347d283e9c172c6f2b03f0f81fe9c18bd942ff5777e2f067e7e57fa102bba409ce1e70fd5e24bc883ff4407fbf027d20de11eb1fd705e11e70fcfa07eaf06baac39dc1f1a0f970dcc1bcac4bfaf0207c87c7837b0817f4e147d5e05791c12e1b0370901b86c09d11f4a2fa595dd1f160fb705d11fae0be437b101feaeefc7e04ffb40fd5e05fd481f87408e88dc3606e1b02ff8c08fe8408e88f347fe103f97813eb92eb1f2c7b83d61bd962de440df4c97447f983e3c17307d437b4897fda047447e98371d81bc8c09d11fea497b4812f22077b081bc8209dd1fae0fd205cd1febc0ffc40dff681f8b419ff4d5fe882ae4902754ff883793cdbd8209cb1eb1fa707d282bda40dec2057b481bc8209d11e58ff107e3d03fd0811fc630f87408f10ff106e5b02f1e0bc67ef4bf87c080f90fcfe047f4204bda40de470ce70f8447fda1cbda409cb1fea0ff4107fa1023e227f42057b0813fa3065e460ce58fcda27fe1027f315f55e60f98ffaf0e5e5604e88bfe5067f4204bc820dec20579081bd9409cb17dda05fd041ff840af6102f1e0be237b4811fd417445fd0817f4204f9bc0be3d021e945bc881be902e68f986e790b7b0817f10572481bcd479ce1⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
lemma pass73 : z73.Right := by
  exact ⟨⟨by decide,by decide,rfl,by unfold Atlas.conic;decide,by decide +kernel,by decide⟩,
    by decide,by decide,by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def z79 : MapQ := ⟨79,0,37,3,12,0xd7c964956f32ed729e21ccb5194834e53ab221ed52a059933b2f3018611c12c9311e97b442adfa537f97c845244c9424224259bacbffd9304ce533765ff530fc0abe383ed654211c8a0f2fae7b30437f5e90a15267f1932ce58223302ead613e0da032ad63625fe8b22f39861d06cffb453c3177b029496274bc13a626341d0ea2abbf3db1217dbd12a5d061945143be18fdd22ed596468e6d456c79c377c0540c2c90865a1b82a29b98889f94994e26031312a9931e3ef4c6f65408b0a6f6cdba44a41f6c906b9b6e4b23e8cc07b61c63a,11,2,7,6,22,67,0x14700018c001047f000860011030c4000,0x10548904000007a0804d0a080b502041295a3410000090b00000125020088000e4c80025411d040800002040800095081040002d020a4b08a04001,0x5838974e61ca6b996e16d9c8fc1b4a60f9f3a5307f24ced8166de76c0b803001ffc1080afea083fb7f4ff203bf6808fe5fb6918c6f74b7b9d7bb1eed9b7194a9dd9cb5b4eece5e3a6b66a9f625ac7,0xf70f63ef9eecec4eb7eaae6de45e38e38e38e2bdbadbadbadbadbadbadbadadda0d34d27cbdcb0ca3c20c20c20c20c20c13bb8babb7ab7ab7ab0eb01af4ae7ae7ae7adaa8fa8fa8fa6ca5fa52a21a149ba9ba9ba9ba9ba9ad9a99a99a999c96b95e93b93b93b8ed8e08b18a485684983c8228157bb7bb7bb7ae78178178177475a75a75a72b71e71e71e71168e68167466762861b5dc5cf5cb5a859b59b59b59b59b58e54f54f54f53d5305235004f34a845944c4104033c73ba3ad36e36e36e36e36e3423353353353282fb2fb2fb2e92dc2cf2c225924c2202132061c91601531040f70ea07906705a04803b00d000,0x2eab165e470ce70fd306f6187715837c5e0cb86c09d11bd840bf882ea1f446f20837b0817d305f481b9a409ea1f50fc9e04fe8e08fe820ffc205774813a87ab3f1e0fe5e2df2e833fa082fe8408f88ff106f2202bc8e1fc7a04b9e409de1e68dec417eaf03fd0812f2207f2781fe8408e60be1d02bd942aee91bf17830f9982f271f7b1013d287fd5837c5e0cfe880bfa1023e23ce1e88f447e1f0207cde24fea40878d07e98ee88fa47fe50a1f568d1ce17ede05fb69dfabc49724813d221d6105e4406eab0e7887cb87fc417f087e9cb73c81b92609f33b9e40fc9e141ce1fa40dc4106e1b02f3e0bd43cd11724853a237b1017f4107f2f2af8f4087c87e9c2f9fc481cc1bd84082e3b03fd081078cfa23ff481fe840af6082fe861ff4205734813a878b1f10f8f05fd1415ed204e60bfed1ebc8a1bf882f0887f397f882fa3f447da8b70d817fda1c78f05f43f10f9507e982e70be2f067f42040feac08f4a1ded207eed027bd15ce1fa60fd7e043c782e88fa717efd021e9417387e43ff1032f6912fa40ae4b07755813d43f21fe318f8f4087f085e33e70f886f2707f1783ffa609715837970dd11bc820de4104fa1f50ff8837b4c1b964097b283bc8a1ff4f05fd0813eb8ee70f8f07c783f57815c3604ea1f446f6283ff141fdf408ff8619f0e811f4817347d286f88de4e0cbd8619cb1⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
lemma pass79 : z79.Right := by
  exact ⟨⟨by decide,by decide,rfl,by unfold Atlas.conic;decide,by decide +kernel,by decide⟩,
    by decide,by decide,by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def z83 : MapQ := ⟨83,3,3,2,12,0x8bd8078e610ce304ca9b4873991775cbf45b6893841ab5934e9c8cebb5dd0b299dcbfc5ae60356c1981423c5e473b7595db9fa83d612bc8e73e066b7a5097294e192f5df3127622998cf22497ea95e41f761573d288792f3ff313664d41fb282c229a4660d42b4a0798c24a1f7004a0b02528bd339fbfcdc037602c1e0977d59896e6cc076e252dbcf1e8e471d42ff30122f35a74788b10e7b55ec82b34879deb2d943f480f23002658988b06ebbab615babb557c165a0c43446159286439d87d5a2c2c7659b0b23372d9ca434cf6e54061cfd7deb077ddf97103560,5,2,6,6,21,65,0x227810c70104444830040400030c6000,0x101421808104000104308c01004381c0009020001000000800420010010e80000420810406020420810020020000c0,0x230cd5575aaee3c2307e9ac33595b25764be07,0xb7db7db7db7db7ab6db6db6db60b33b33b33b26b19ad7acaab0aa3aa3aa3a96a89a5da50a50a50a38a2ba1ea17a0a9f09d69c99a099398197496795a94d94091d9108fe8f18e48c98c98c98c98c98bc8aa8aa8aa88787a87a87a86285584881b80e7f37f37f37e67d47d47d47c778e7817507437206fd6da68367667366666666666666664363660d6006006005f35d95c75ba5ba5ba5ba5ba59158456155452b51e51e51e4f54e84c54a24a24a247f47246540e3da3b53a339639639636d3603533253253252f92ec2bd2b02a326a25d22f2001f31f31f31e618f18f18f1821551551551551551131060e30d60d60d60c90bc0af0a205e05100d000,0x39a3f115eca26ee902750fba37b0815cd226e69027444baa448e68f387a223c782b8ec09d115e4624e58f44407446f69020bbac083a23725813e906e70ff20df21ee0fc87ea7e21f1e0ff305d43e4a1ba23f210bda409e21fe31bf883e9417445715833963e67b9640af6102758c2f2b127847d686f31ff107df8373c813982bba46deca140e58ff517fa9af4a0ff105e3c1fa73af271b715835d5606f230674447307e9c3f4817c86f620a7d215d53e888bd8409c281758eeab127a515f11fa62ff085d11f1e0ae49027447c782bc9c09e21fe20fd085f481fe73bd28bf42173879637b495bda40ae4b03724813c783efc3fa308f6a4ff105f4a17885734817f085d11e70aeab12b9e4083e907724811ce15ec30cb8ec09d11f50fa516f620efa43bc2371d812ee9022f23865e4724e70f346f69137b49d5c9606e49027446e1b0370d8117b081bd840ae69027447f8c7e3c17887963f45e88fd06f61862e690b754893a22bd840ddd604b96409cc1⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
lemma pass83 : z83.Right := by
  exact ⟨⟨by decide,by decide,rfl,by unfold Atlas.conic;decide,by decide +kernel,by decide⟩,
    by decide,by decide,by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def z89 : MapQ := ⟨89,2,18,1,11,0x16346a22c57aef923e265d7e67ab15ad0fd16052fe92932814977b6fb5156455f287442569622de86e42a4cb1b962ef2e52fc005c9f246a62e81b8e2a66bfd49e39a5d45db250688a76906f15a37e52469693fbd4433ce562a5656bf878e131ec5217b4cb24f2bcc40908a44254a45c0fbceab742938e555050d8c3ea380c3ddeb39e3508bce048213454aa5c5d52843ac9a85d277f8f33070929a5a1b3c924664972f9d15f86e108b9dcfaff419d369856f9e4e46a1bb155ee4ac9b8acb9faeb7d6fb43b78647d18b8ca1ef1d66213926ed5a469b6df922b7de93e9b6006ef94c477ca810868dca190ad1ec5,6,4,7,1,0,180,0,0xa0002000000003020280000000000c00200000000000080000400000000b80000042800004000000300000000000000000040120000000020000002060000068003800000280040000000000040000000000000300000020200400000400000000000c0018000000000000001000000000020000000000001000002000000000000000000004000000600000000000000000000600a0000000000000000,0x2fa672e39607e2a5185745f2e36ef5d9,0xc3783b065ffbe5796ec5d6b65696c0d74ae95d2ba574ac3552a9545a7149a93526a3345e8bd17a2b422845089f73a2734d99992e65bcaa93b26e4dc9b91d2062ec508a1142284508870821042081b001ff3f17e2fc5f23d17a2f45e23b175ee89d13a273ce45c73816e8d45a7b4265ec899132262ac217dae85d0ba1742e85d0ba16dad85b0b6165ab856caa553a9a51aa294528a514a293ea6b4b092d1c22b4568ad0f211422845021f13c8748e91d23a4748e81c336c690d21a432e610c21842c054ca31342684d09391a21a4006e8d019c304608c117e2c8590b214a260458790f21e43c8790cc1642b84a07a0680d01a03406806800,0x3fa83fd457444e88e2c7a23d633e902fa43bd42fae2fd735d117d705cb13e87f11e4a1b9621ce1e88ff50c3d23d43fae087a87a2274479c2f6a0ff105cb1e88ff087e8c27d215f333e23ce17d20dcb178f047304398239c3f11f2e1fad14798fcf827447b83f21e88f8f04f888fa1ff1043a227c87a223a23ed493f882e60ff18ce88c447e23f117d705f43fe208e58f847db82f99be906f3e0fbd04eb1fa47d28ae60f58ea23d43f1a0f5885dc13a867447ac7e11eb1f0a04f2e1bcc27347963e5c3f6a2bdcbe21⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
lemma pass89 : z89.Right := by
  exact ⟨⟨by decide,by decide,rfl,by unfold Atlas.conic;decide,by decide +kernel,by decide⟩,
    by decide,by decide,by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def z97 : MapQ := ⟨97,0,41,3,13,0x2cea0740f532aa59ac43ee4cad24ec7b68d09a5dc3563d279b4310fc288719db52ec25cebb0f868250cc5a4f576432c31ba195c225eca18496130d7e715650739eb76af70b0664e72de42b7825746b2e519d8fa816f222fc9300f2dce3b32ecaa90fbda10c80c854c96cfb324918b08f68845f2024ac018410111ca926e471dad7af5e3d4b60a0f7b6d60c17213012838095c06745c767e8911152bf3d242fb028e610d7b41bd55a43113139e11467b449a8ef39ff76ef592b7f488684430a00c60c3cda68a26c38b9ff6fcd44ce56cc818ec3d0784332b40508bd83e092ea6b86a9458db3d9c44ab3c263c43ad6cec7f40d882165c601a030d93b46c85c561c3fb,5,2,5,5,21,64,0x1c0166528003009e57144919c20,0x4011002208021188514840200401008200002020840080201806088800005a0034811042900402,0x8c33555d6abc60f,0x9c44d96621303981cc0e52d28993e49aa4d526a916c8823e91e78bd45b62c114e8a7453a29d14e887c40a20510287ac2b211307c81fc0ca04aff97fcbfe5ff2ff97f3bf69fb4fda7ed3f69fb4fda7d93e95f30f23767bb09d06e7673b39d9cc8e5772bb95dc56e1e6e5b6f9b62d9f6cfb67dac0d53665b2f9962c67633b19d8b4c1b6072ed1722b845c22e11708b845a12cd566ab3559aacd566ab3557b2ba55aeaca545a9f9444a15504264d2c695648a241d20e90747d235d194870431a090ff87ef3f79fbcf067763b21d5ce947003801c00de66e133a99a0cb6638308180cb5459d2ce9674b3a59d2c8151ca124fc27793748c445521910948264061e38ee86ca3581ac0d606b03581678b0856a2a31518a8c4a02430e406ec3261860c3061830c18606b832814e09a02e013c09e04f016007c01a0000000000000000,0x1f21fa75ff18df5c1f93c2fc9a15fb6890e88dec416f650abba4afc9e07e1d023a23ea1fae1be98b7b041bc8209cc1bd840dc560ce88de4e36e6902bc9caff4107f30823a23f11f2e1bc78370d817f4204650fa221ff6877c7e045d5624f2e1fd305e21f6a2dc3606e20827447c437348bb8ac19e3c17997d28b793833e23d111f96893e3f025ed2057b081f87c083fe103f368903da93fc417347f9c37558f7cba047d0fe842e60dc9206f610272c7d283f1e81fe840ae4902758f983edc57d306e1b02f93c08e889f0e817f4204ff840ffc204f8f40ff42047447ac62f62037910107c7a047c45fd7855e560df5c77305fb781fe840bf2f025e4e54fa70f8f05d63bd840ae118370d813a23fc85f8f4097248139c3e5c37d06e3b02ff8e09f48164447fc707e4d0e7fc707e4d0e3e43ce1fdbc082f2b13f3e891f26812e490205e4e06eab0e7846f2206bcce4de440cf50f78789c3fc4172c6eeb2a7e5a27e1f02fdb408f88ff516f6917ff6810f7a1de5604f30dd561ee1b03f0f81ff8c0ff42047447e982e88f54c3f2f060bc880dec204ea1ff1057548fff840fc7e07e1d02b96409ce1e88fb50f9a82bd840bdb82ea1ff42057928b7c3e05775833c23d111f57811fd0812ee90278f07e3d02b8ec09d43ea1f9f05fc41f7e0ffd607e1f027e5e0573c813b83f481fe43be43f4e17c86f270ff17831f4877a87e1f03fd0817e5e047f105d63fe8e0fc3a042eab13f26830fe840aee9027c47963ed457d207e4f0fff1015ec404f50fa517fa912fe880af620ffb6893e90ee58dc560de7c17887e6d03ff2853f2f07f0f81f93409fd481f87c0fc3a047387f883fc417306e7903fd5833d692e70fd327e992e88ff18ddc1⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
lemma pass97 : z97.Right := by
  exact ⟨⟨by decide,by decide,rfl,by unfold Atlas.conic;decide,by decide +kernel,by decide⟩,
    by decide,by decide,by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def z101 : MapQ := ⟨101,1,4,1,12,0x1d038570af244c8ea23ff466c6807e22501cbf33c824204429f712cad3d8ad72a1a6567a37e576afd0bc9d99ebf3bb0c11abd92e891c3e5d3eb0f54a88a61195a025d8e12445086d8f75f57e1b8149a192926d0c4b354cc3a97c6fe8609742ff6455a074ba5a062db4c661f34c2f2e11cda09d66610eb1ebd68d1ebe503031bd5682c55eec3885ed028e885d45f2b3598601483ec445c6539a397cce66c9092249f492b18daf744d6224ba182f27d7188b971018d59b90d96f7b8471ea5a2c61591496427dc5fe89376f8f1a70f536e70a4d6f1ce1e88ab8c25659dc570cfe5dcf1693ea96f4e43e74a5d36f0a5be157874437d81e7ea971fbe7068e5b5da0eca4d0e5dea27bc2bbd89793c,4,3,7,1,0,204,0,0x208001000000000000000000040070000000001c0000000000000000000000000000004000050014000000000000000000000000000010000000000000000000000c0024000020002080000000300180020000080000000000a40000000000000403964009000000000820000000e400004000000004001008400000000050000180000000004000000014080040190000000000000000040000000000063000000000008000040020000000,0x87ac89ef87b89589872d4234,0x8328328328328328328258128108037f07e37e37e37d67c47c47c47c47c47b77b57a87a679977677677676976775a74d74d74d7407337267147076f56f56f56f56f56f56f56e86e46d76ca6c76ba6b76aa6aa6aa67666965c64a63d61a60d5ea5ea5ea5dd5d05c35bf5bf5bf5bf5bf5bf5bf59c58f58f58f58f58f57c56f55c54f54252f5224ff4fb4ee4dc4cf4c24bf4b249f49247f4724654624554554554554554484454454454454454384154083f53e83d53c23b53a239539539538837b37736a35d33a32d32a31830b2f82eb2de2aa29d28a27d27b26e25b25b25b24e22b21e20b20b20b2081fb1fb1fb1ee1dc1c81bb1bb1bb1ae19b19918c17816b15814b13912c12c12c11f10d10d10d10b0fe0fe0fe0fe0fe0f10de0cb0be0b109f09206f06d06005305004303003003000d000,0x3d43f4810f90f520cf88f347da92f329dd13c43e5c3fa60b9627787a87ce1f50f447e90ef59ff105f110f88f8cc754c758fcb87fc63fa70bb83d11f5a0b963fc41f6e0b9c3e9c5fa41bc43cd1e8887f317eb9ae88beb8ef88bf8c6f90f705fc417887e943e7c107447f882f10f2c47985e5c372c5e5c178879c23963e111d43f1a0f8f05cd178f05d11fae08fa63b983f5c13c43e21f9987447e43f4a1f4e1ba223eb82e60b9042f88fc47fa87e5c3fa60bd67e3c13e427845f5c97c87f8c7f4e97447f8820e70f447eb82f4e08eb1fd4de9411d11fa408f50f970ce58fd705d11f31fbf04758fc43e3c13fa8a7c47983fc4172c7e987e9451d11f888eb1bd382fea2fd085d11⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
lemma pass101 : z101.Right := by
  exact ⟨⟨by decide,by decide,rfl,by unfold Atlas.conic;decide,by decide +kernel,by decide⟩,
    by decide,by decide,by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def z103 : MapQ := ⟨103,0,31,2,12,0x45475116684324b45403b2cba48a366b32cf621e5fc9299dbc66b24c968e64a12ee56977842f764ff8c24860d4bdfcf2ffa75e1bf2d1e19658c6c344e127a10aab514eee42f675a5ef92fd4088976822f1574c3a0da49089dbca6e1252511675998708a91b66a14def419895c4d6830e8b980eb0fc0bcf574cc0fe3025990f2fbc0d6cb3db626081923388e7b26424a4417dbf77678919ce48bd37653072c68d87ba34230056daf27fb23a1c83438275234f3292eccc3e46c353e1b3a2074195c4f482a8f5230e926524a33e88a7902910a2b91b8889f9d76523997934a17b9638ce5f176f28520a7f9078dc976e32efd0a0c8f1180bad09374cefbb792eb96936c1d9744c5c12a08187e86a7a3928a462,5,3,7,6,18,53,0x1520530261c040314d0d7080000,0x200000081030410140000020224081000810022081010000000060000300098995209484000003900000040408102,0x8c33555d6abc1f28c1f5b25764be07,0xea9e80e73e66e23e16e16e16e09de3da6d99d70d63d63d63d51d44cedce0ccecc1c9ec91c84c77c6ac12befbe2bd5b98b8bb4bb39b2cb1fb0db00af3af3af3af3af3ae6ad9ad9ad9ad9ad9acca9da9da9da90a38a38a38a23a16a16a169f39e69e69e69e69e69e69e69d99cc9a499798a97d97095e95192e8d98cc8bf8b28b28b28a589388685d8508438368298067f97f97f978d78077374a74a74a74a74a73d7147147147076de6bb6ae6ae6ae6ae6ae67f67267267267267266565864b63e6316075fa5ed5ed5ed5e05d35c659758a57856b55e5515445074fa4ed4e04e04e04d34c64b949347046345644943c3fc3ba3ad3a037d37034031730a2fd2f02f02f02e32c02b32762612542112041f71c715b14e14e14e14e14e0f90ec0c40b70aa08008008008008008008008008005d050043036029000,0x39c2bd941bfa8ac88f8ceee90f7b2855c960472c79623e987fc415dd206f2082f6a4ba23715833e982f50fd305d11bd9c0de4e0575587baa449e11fe20bbc3e7c1fe60ba87d63e60f44575585b9a40ae1b03734813f8c7e5c377079c371583bc880bf882f88fa50ef69022f65127f105d11e70fa50de21eb1f707aa7ce1170d81b92409cd15e4e06f6506bd882de440cfa4087c87da87fc417306223f33f7a1de4e0cf88f887dcbcb1fea0ba23e3c1fa408bcac0af2b13791037d705cd1faaf8cfa87fca1758ff842b92409e21ef0e447d23f5cdfae0ba2379581bd880de440570d81bda409d11f08fd706f2b063d22bda40bfa92f50f9f057b1013f883fd457305791c15c7604758fe43dc1f90f2c7a877b0811fc4172c7e43ce1e88f446f61037b04107307c842f08fccfc23d63fe20dc560ef61027447ac7d11f88f3079623cb87ed417a517de92e70c447aa3f11f1e0af6902bba408fae0ae1b021724813a23dc1fe20ff085e110bba41dd560cfe20de450c750fac7e21eb1fd207f902e88fd306eab0370d8107f205d63bba40deca04b92409ce1f90aeab037748305e5626f2206bda40dec206e4902758d7b4813fa8371d81bda409cb1f1e0dd5604ea1fc46e69023eb86f1e0fd085cc1ea1f747963fd45bc9c18⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
lemma pass103 : z103.Right := by
  exact ⟨⟨by decide,by decide,rfl,by unfold Atlas.conic;decide,by decide +kernel,by decide⟩,
    by decide,by decide,by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def z107 : MapQ := ⟨107,2,47,4,13,0x29b6ee63516d12200e8085e22e966e144b826152a19bb4097d8750edd24c6fd0a96486c8ee5f12e46b6d0f52c848b2d928aabae2926084bf086527c36f59e10c1fc2126418e93a120700c5c0e7d5fe61f6a86dd994efed77c40b37eac15f522a9eda1e0d14c279f6e72c4ae94aab4a81bfa5a95b435daeef049962b71c402979ba43bc66dcdb98ead30662e964b498b2a5375d6160f983134a78b6ba4a5d2a50915314362e7a560960633848dadd88004c6152d48a86edce0c5b73013526c1688b92254c2228b432d03c8a23a1f905059685b3934308e34beb4b3053f11188bd7fc09953b313530f9b4c193803d8615dce310bd0094c0dd83f6525b341974251caebbb072fcab0f9dc91af94fac3659b0d25c3a895240b351b300b5,5,4,8,5,29,90,0x63840563483608402292001a410486109801,0x6102000302810004030203060b081100090c035102010308000a020400060a002102000900000005020a0004710040040000000a0002000000090704020400000205050c00000d0b00000d0a310005030002405109000a070201,0x8c33555d6abc1f28c1f5b25764be07,0xcdf63a31b7883c38e1930c9864c13e06b03581ac0d606b03581ac06df6af5d7a1bca5e0aeeb6abb4f59daced676b34d59ea7752ea90d3229914c8a52d2629173f89fc4fe27d73d99e64e9272f3859c2ce167013739a84d0e68734399b4b765a1258925c8a24372098fe45fe2e51658b2c5962b110b885c42e1fd0f1872422e0fd0068034019ff2f23791bc8de2ceb57543a6dd1cdfb6f736f9b62da46d23691b2ed3569432ad93cc46604aff17deb8e5c72e3971cb8e59b2ca5652b29594aca55d8adf56928fd4049f54faa7d53d095547ea3c11e08f0463a2e91748ba446a201100880425a0f90627763bb1dd8eec7763b49cd8e6c73639b1cd8e6c7363949ab4d4067032f1944c885f72fb97dcbd457f2b91528a7a4c1260930495e46e23711b888a43821c10e07fe3f21f90fc87e43f21de8ec07603b01d58e787223691980c8c62c1ac0d606b03581ac0b685802c0160099849824c12608c813c084000,0x744427982029e2680ced4c14fe840bfa903f97812e4902bc940dd5624ee0ddd605ff081fe840ae59027f105f11bd840dc7605fcc172c7a229e6480be4f022e4903791033e43f41f2a0be233c41013fa1024f104049e228289e6383ce0cc05f0f817e5a347386e7902f7a4bac7f4814f108049c1880bfa202ff8e0af62022788402ff880cf30e04bc880fc3a045ec506e1b027887a2370d81fafc09fd181fe8408fae0fd205d11e88cf12c2c9e6140ced0a044f30205ff0413f882ea0f8f05f21fa40dec30ce88fa50c0e60ff107f842ee0f387e3f03fd0813efd02bc8a19cc19de98a93af1032f6102bd820dcb204e60f9507d78ae88fdf05d114e34425f27835ec2049e60c182f23067ccfc43d114e3440c0f87c0ae1b027347a87d11bd840ffc204f8f40ae690272c6f23129c2981a76a23a2f6207791033a2213b51019e6684a71a6027e5a07fe90afe840975481bd940af61027387e7d021791031f1f811fd0811cc1f70fc4670e6027c7e049d2981a70a6073971011f4877386e79123fa70a3a23de1e68fc9e067122024e0c405f0e811d4309c298197b1457c7a067882022f20827447fe303f0f815c3605754892f650b715837b525d11e889f27851f0e8107c7e0570d813e1f03f5f815ece1d791893a23e945bc881de440ce70f447e4f0bf268504e14c0c5e4407fa2029ca88387f106ee903790413a87d634f11e041f0f81f874089ca987be1f02b86c0970d815e4a3ffa387fd1451d630009c198087447e3f03f0f811d119c498287c9a0c72c7e23fd38f4e54404ff840ff42049e63809f57877c3e07e1d0239c3f1e814eb44243a23724817c5e0e74e6064f304067062021e111ff28d5c7604fe20ba87ce19e208087c9a042f220672c44f10404f8740813cc1837c3e0478cfcf8371d8139c37b4c14e1cc067122024f10405fd0811f5c15ec206e4b037248100027162021ce1fa60f8f06e1b0274449e20809ff0411dc107847e6773c837f205fc85fa41dc9204e70fc87eb829e298093c43819e6680a7882027f4107e3f02f87c084f14c053833014f102067066027f4205fd1c1ffa40813853030271a2021d11f9f40ff47147387a23fb7854f10406788a0afe84089e6280938310113833017c3e047707e1f03f0f81f87408⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
lemma pass107 : z107.Right := by
  exact ⟨⟨by decide,by decide,rfl,by unfold Atlas.conic;decide,by decide +kernel,by decide⟩,
    by decide,by decide,by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def z109 : MapQ := ⟨109,0,6,3,13,0x1f3fda0eefd9cc88974d0f28fc656689219a9888292d72dc62ed327f11e899a4adf26570d32b1b1af9b06d70fc17f8693239c9ef8c4b712558eb7cef43c98343e29c1ecc67c5aa49dc4501d3248e4349f5490cacd072cacada94361713fecc2a06811a499d7dc8896909fca24a4237c6ac96f58c382f96eb450abd6e5770c37df2561d32ad159096edf0e80155344b9428397b444a581af5831719af71ac9f656f97592ea41dba955084ea8adacca3c986db6676916567c90aa5e127fc44a4f2ff88cd14c1879efa4c0d2ff67d31e35a0162673a36947b966228a280503091c1891610f0e8718009e3e6123592ee65971bac3d15c879c6d129493e66d7e6265089b27ce4e8ac4c84a3618d1e7940e18ef2d7d6925bd13caf819225252f72a1ad4d,8,3,7,6,23,70,0x50400622c5249cc8008102004040006144,0x1020001480c615091000010100e4c8002001000a0425902000000a0000492c4102040030000102630006881000800604080000a0008292081000304482,0x807f828381807d7f80807e7fd99959d9675999a94767a9479da3459d5d45858b3d7b8b3d,0x9de4ebe75f3af9d14d966b12e995ccab25592ac9564ab253f273933490e3d31dc8e7c6b233f1888bdc42a21510a87ec36a19b0b5854421610b08583c4156021003801c00dfecfe97e93f15f70f8b7c5be2defcf6c7afbba5d8ceb973bb9a9cbadee6e5b6f9ac8d57696b481a26d0667cb285928c4f627b13d89ec4f616307d83ec1f60fb07d81ac005f9adb16b4b4d5a6ad35680b005802c015baa9c547a8ad43c9d94eca7653989bf4d924592128dd450224d126893449a24d126893449a24d10c87943ca1e50d885a42d216909a80d3f19f58f927703a01ccce4c6c233e99c0ce067033819c0ce06703319900c6661030196a8b545aa2ce9580aa652629314989c84d7265129c90847723511748a03f71fb8fdc7d43d81ec0f607b03d81e58d6869a32a1950ca865432a18e8ad455025012188b045822c10f884840a1f80fc07e03d61920c9064830a11d08803b41c00d306302b815c0ae045812809404a0068000000000,0x3fa82e88fd17e94379141bd8a09d637c9e05ff681f8fc097959dbda409725810b92409cb1ea1dd560ef2b027387d28be9457fc204bc881af220fff4811ea1e88ff517eb8ae68de440cf88bfe102ffb44ffc414fe8209791033a23fd4dfae6ba23fd0811cc1f1e0ff305f41f7a2fbd157b48d7c7e04f8f408e88f887ac7774813e23d11fcbc1fc5e0c72c7c782f90fd7043fe1027fc7040fe8209f0e811e341f1e0ba877b283fefc0fc5a0c7c47e23f3e89febc49fd1012f2b137b4953ef83e5417986e1b02f9b409f1e815ec704f10bfa28278f05e65ea8f987a237b0813fa1023fa1027f105f11bc86085e4f56e69027970fd692f88ff515d11f08fd5e3cfcb45ff4204f8bc1ffd60cfe9c38fea1be43ce1f4a2ff470c5c9204f1e0fd30c3faf1ff3f813f882e8880f93c09f27811fd1052f208274445c560d77597b8ac19f21ee0f58fe9027f4404ff880af62027fc404bc880fc3a0439c37b481bba409fc41bd840de4104e88fa47ccbcc1fa50ba23fcc1f97c38b86c09f4e1ffa4087c879c37b1057f4204bc882dc9204b92c085c9204e88f4443e1d020bd840be6f023fa1023fe1027f4204bcac29d11ea1f8f07c782ea1ff107f882e58beaf02b8ec0af692b7b2813e4379103bc881be906e70fc7a07fa1023e2d03f27815dd224ea9f887db8fe3c178d07ef82f10fccfc43d11b86c0dec604f9bc1af23027387e906e88fcda07faf027c7a047fc4057b10139c3f481f2e0ba23ff101ff8c4ff46257b1017d325f11bc881bfe2063fa2063d28ae88dc3604f19fc87c43ee5e68de4e26f2b3afe8209790413d67fc41f8f40ffc207fa102b92409d11fa40fb525f21e60f847fe1863f94bfc4178d047f441ffed0e2f20837b0817b515d11⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
lemma pass109 : z109.Right := by
  exact ⟨⟨by decide,by decide,rfl,by unfold Atlas.conic;decide,by decide +kernel,by decide⟩,
    by decide,by decide,by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def z113 : MapQ := ⟨113,1,40,1,12,0x3dcee49f4d31b8c96f4f44469a4378942393888509e59941250c115efbff1c8bb9ea1ba9d41f4ada11e885c031fcdf0ae0790cc1d1cb78554892af49da150ad516e4f56b12eda06d20a401d2420e108acbbc857d2982e50cf928181dc6b1da4782640a12e7b297639431eee1f7af244cabfe9b5dd9bf3439b4678a0866fc2f64889b622e56e83a93e589621903f1103d2df7b4b829a574417fe9d13d96e8140256b3b0beabbbbb90367745c23d812c3bca7f5e58050278c0c8e65c67fc5165e8730f404f3d84fe838c55613322860498a7e49092a1f8771163f85f87c35f049773749cfbae09d4aea621ef8f093dbbfc73d0155e4a03d25226cb6d8d06a0f6a97f459052c6aa514deb32ce958b1098f07c4c06e5d7f524452849e3cabb46d1f39a02fb83aa7c9d8a21863f,5,3,7,1,0,228,0,0xc0000000000001880000000000000000000001700000000000000001400020000000000000000000000000000000004000000000000004000000000000100000000008000000004000000004000000000080000008000000000000000000000000000000000000100000006000800000c00040000000040800000000020000304000050000005000188070001800000004000000004000000400001000000000000000000000000000002000000008000000000000000008000000000140040000800400001,0xb5696bc24f872aee2dcaab14b6412a,0x9019018ff8f28f28f28f28f28f28f28ee8e18be8b18b18b18a488188188188188187486185f8528528528458118047f77f77f77e47d77c47b77b77b77a579879879878b77976c75f75272f72f72f72f72f72f72f72d72070e7016de6d16c46a168e6816816816746626556486356286166096096096075fa5fa5fa5ed5da5da5da5cd5aa5a859b58e58156f56254f54254254254053353353353353352651951951951951950c4e94e94e94e94e94dc4b94b94b94b74aa4aa4aa49748a47746a46a46a46845b45944c43f41c40f3fc3e93dc3dc3dc3cf3c23af3a239539339038337636336336335634334334333f3323303233103033033032f62e32e32e32af2a228f28227525224e2412342212212212141f11e41c11c11c11c11c11b41a718417716a14714513812b11910c1090fc0ef0e20d00d00d00ad0a00a00a009e09109109109109107e07105e05103e03102d020013000,0x78843a23f481fea4bd43d11fe61fb595d11fa6087447b83e5c3f3e0fd38dcc1f90bf982e60bc782e68fd205cd1e88fd715cd1fa2fa87e903fd491d11fae2b963fd41f2e1b983d53fa40fa71df4c13a23cd1fea2be67e217d705f11fea0ba227587e23e9413a23fc21f6a08e58f307ac7e3c17307e9067acce70f587c23cc1f1a0f8f05e33fe20f90847385fc817387eb827444f909cd1f88fa717d28ae70fd214fea49cd1e88fd05fc4172c7c220f90f447e9827985e5c307444e60fd204eb0fa85fc817f50fcb87f4217885e5c37887b83e5c3fa70839a3cb17f105f33f7a0ff205f21fa70f9f05cc1eb1fd707d382eb1f98feb83e3c11d11f90f8f05cb11d63f08f58fc782fea1fd285d113e66fea2be23fd4339a3fc2139621ce1e88bfa82⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
lemma pass113 : z113.Right := by
  exact ⟨⟨by decide,by decide,rfl,by unfold Atlas.conic;decide,by decide +kernel,by decide⟩,
    by decide,by decide,by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def z127 : MapQ := ⟨127,0,13,3,13,0x456b958608b4b3ae6704b08f84b1d3c4439949079243945856409eb785711550f2bcc16fe8be28798e1708f0ccc626c35b121f1120c46d62d22c8a9e253ca95a93ce7ca0c8d7827da792fd68cabf24be2d6287092cdaf94cf8d6a683acfc9d6a11bd9b449b102d5bdb0731487bdfec80d2ec6a9149112d16a72f7e3a083b4397feae3e4a38e730ef713026a454a830995a59ff290b9998ace5f8b3ad44b0e42094a7bc320a36e40a0a8393f3c266030e1c8b95ade9949807168c6c0c132631fbf0fe82b3e55eacd29bd7cbceec8aa32fc5ffd0431962444bf4135b46a147d08799a5ebb8e286911ff7dce00e43f11247043235cc981e866133798def3e8b4acf06d92952b44e1833c4eb3e873e1966086998980eae485a9c86fc8fa7b06106b44585796257b12cd9b91422dd76356415908ac287b408454c56b233b07c1583a4b2f792942791ff6993199c44ad489fda,5,3,6,5,25,73,0x113400edeca0100b0242538a0223683,0x20041821410a30000400800410008c50401400390c50420400801000000400820046450490410290801460040001510811850c0071001,0x11866aabad578c1f5b25764be07,0xb225862c175feaf8d61eb0f587ac3d61eaf556dab6d5b6ac150ca7fd3729b94dca67d282927486a3cd1b285f4229e7cf0a76b3a89cb4e266f936f9a3ccea67533a99d4cea5f72ee9774bba5dd2ee958ca9252f23591ac8d63eb1e88f447a238b1b88dc46e23711b88d5c5462a31518a244ca241113851425611105a82d416a09103b817408604302180a3f99f1cf817c0be05ee8f627aabcc9dd8edf76939e5cd8e5f72fb97dca4e3b71db8edc5cdda6ed3769b9ad636b1b58d9e4ce566c32a5870c2b601afd97d2ba95ce2e3d704b1558aac55610ada566a911488a444eaa7213909c84c4a5f12de9624aaa3ed1dc8bf45fa2fd07882f4111f88faa7c83e41f20f7678f3a49cf0e7873c39e1cf0e5471d3881c0ce0670337b1b28d946ca3651b28d4e69a34d1a68c8e63a31d18e8c7463a31696ecb5c5a12b095509ca4d826592f890247420e103c7fa3f01f18e047023811ba0c8862a30817b0ba45b82b91560a2451228913e09bc4ba25012809404a025010988183f21cb0e5872c3961cb0e5872c37c1ac0cf85f02de14c09f847021e0b702300e407203901c80e4058000,0x1ce1baa45dd562cf08f58fa22ffb40bfa313f26875e460dfd457447ccff11f4a1dc9615fd101ffa408e70ff18ffa8af88de440c5d5224eb1f307c43911b9240de560df5c772c6c1903ff041fe8409f5c97347a23d63f1e0bac7111f88de470df5c177078683f26812f69027347e90379101bba409ea1e68801fd041fcbc0bfa903ff4811f57813fa1027d71df11f1a0ff18dd43ee0dec105fd0813cf823e1f021f21f3e0beb82f10fb4104bcac0be3f03fb6813fe1863c23ce17fc2057b0813da8ae88fc87c67ce1b9e40dc96142eab12f9f40ff5e157910339c3e21f1e0ba87efc3f1e0be3f027f460c5e4e54e88f847eaf03e95813d6d03fd3811ea1ee0f2c6f6082750fc783734817e6107fa1023a23f17832f6103ff081fe8409f5cd7ede07e1d027f4204bc881ffc41c3a23e111791c1baac3979587783a047f4205fd481fe8408f08f8f06f61867307a23f5c17fc604bcace9e21d50f446f6906bda40ded2057b081b9a409d61fe8c09734893a22fe840bf2d12fe8409ff481f87c09ff0810bd840ffc207fa1023e3f02b86c09d117c7e057b48975085cb1a88f98f962ffb40af69027f56041f4837444b86c0af67027fc207fe38abda40be3d03fd0815dd204f48f384fe840af692afea0b223d11e88d9d206ee91a7c5e0c7f4204bd9ca9d11fea2b983f21e58f346f650b653813e9c3d6217c47eb83fd103f87c0ad208274479a3fd0812f2b06fdb448ffa40af2b027847dcbfd457c3e05fb6871d11fe8819791037c7e07e4d02b92409cd1c58f446eab13725817a705d53fcbc3fc3e0570d815dd204e88fd705f21e609fd101ffac0bf2d13f1f81001cd17f4415ff0811e941fe20bac7cc1fe62b963cc1fe20f1305d11e6a0fb525111f50fd205f21baac0dec205fc417307a8770d81bc8c087447fa82ea1fd307f982e70fa517d38af88fd387e8c2f88dc7606f2382bda40af2b065ec105fd0813e6f027f5207e3f023a23d11bc9c1dece0c⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
lemma pass127 : z127.Right := by
  exact ⟨⟨by decide,by decide,rfl,by unfold Atlas.conic;decide,by decide +kernel,by decide⟩,
    by decide,by decide,by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def z131 : MapQ := ⟨131,1,26,4,13,0x7dd5c167c5c4a0105a3999e90d98210c37910c28158e47ca2be8646c63616632929ec8c4ec376a20f1180c0fc84a7404c4f0461e16add8d940c07f44a1493ba1d24a2010c8c692fb8b3608b69513a47fe425fe39cfffa888a4d230973e8b91f888a45e0cb4a039859f0899467fa356b752f507b0ae1187cd048bab24d32914230119d8c9a01e1ea310a501daab40511801e193ad3541f60808a162607cb29df28576c0b22fef528048315e610dc4bb40182999eb88dd5480a38436bfebd63a88ffaa56a5464cea71171017e8cca8ac21ead144ec0aea684ccecb247d9d62f49633c47ec2afcb51cf4a6b230dcce0e2905632f88cb1fa7cb1cb27d3986a70cbd8c64249f16bf9b0e208acefc442ef066b75125e83f458028e10610d15e02492f204a393228d487c4b0856d6c328774435d2f8c886ea242fee0865137c7b82d142c316139e7e58e686888eac3ea811d20da1f2ed8552c22ec0f6928,8,3,8,7,28,87,0x9c002021600100748a08c00000000200080420c200061c182,0x1040000c000820038007a000103000100000068019801010018b000480108600300002000004004010000010058000001000003000328a0045272010403a83088000101527a72109001040101040103b8010000008201,0xa199aa92a8a59258a59eb49556b291bfa98a7c878a84798a818089857a877b7a87708586707b86297b8281807fd77b7e90857a907b7abfa9767c8776847976aab26f9e4c6b5f9956,0xf38f993cc9e64eeaf6cbb65db2ed2f533a99d4ce9ff44ba0bcc7e4af2238f7c69e2e700f7edb3fd9fecff665ad9d666aeb569aa7d53ea9f35199bccde66f33799bcbc65af2bd94cca6653329994cc8d643715389cc47e0daf25785bbc5ceae7573ab9d5ceae5b6d4b63da92d496a4b495a16bed5e9ad35666b194faa50d25290f44e9f2cf627973a899cccb251127b93dc9ee4dd22b915c8ae3a51aa8d546aa33b1448a245122891448a2451226f125877c3761bb0dd819c099ffeff27ccbe31f18f8c7c63e31e50f1b78dbc6dd1ee82738398dcace1d70eb875c20dcd6e0359d97acb0633b169858c1f6092f11788bc45c0add16e8b745ba2dd16ceb0e562aae1570ab8555aa65518a7a53d29e93d69de4e8a60d3069834c1a60d2ec9694ae252927a930476a3811a6841420a1050688273e71e98efe7723a79d08e6a7283779b88d686a73539a9cc7062b31598acc5662b31598acc3c6112be95c0a2e50a27e93ac924485242921490a48523c0fc87e43f21f90fc872c3891c48e246f836a1b50da860c2f91760afc4f826f13789bc4c4250111885842c216104860424a11807583781a201a00d006801a000,0x3fe903fd0814f10405fd0813e4f02b92409d534e24405fd0815ec20579105f8f40cf104041e5c3f1e0ba87fc41b9640ffc2067882020e88deca157928d39c379583fe8409fd417dda06798a0a1cc1ef0ff105d11f6a1dd7607f2f073c47030744674a60e9e218093cc3014f10c049e6180a7062022eab0e7c46e4b07ff4814f12c047b525cc1fae280f088fdbc0feda049e2080cf334149e218084e0cc0679a2024e74c141ff681febc28e88f9707da8ae58f707f882f9b41cf114343a2213831012f6103774810bd8619cb1f88fd3aeee903ff0819da982813ccd059e68809385303271a60afe8409edc5fea0b963d11fa60fcde0d791813e23fc63bd942a77a202f87408e68fa517d2caf1e0ba877b081ff840a798202278970a7fc205774813a23f0f81feac0bf2f023a23d43bd8e0cf30a153c410127992169e20808fe20a71e2067cfa0d7b1017f205d63e88fd306e5b06f3e0a7045033853034e7c40678c5061cb1e60fb087f982f9342ff4205f57819c288187f525d119e2182beaf024e0c40671a6024e344047d70ff98ae58f58ef2b02bc881aeab125e471e7166067f471cf1e0bf8837248139c3f27839e66818bc8e1be942e58fa5153c41019c698487d7043e3f03ff6814e94425f378313cc90105ed20ef2b0674442716302007c47cb87791414e5cc2df5f8b1cc14f30a05f0f817f45067062020ee0ff4405791010fe8c1ffc6253cc3097dfa047447d286e70f787d38b77c817bd25d11bcacaae1b02bba409ce1f2e1cf30e14fe840af208204f11414bcac4ded20c3e4d03ff4814f32c05fd0811cd19ce88285eca06f2706738672a2023f882e88f387d38b72481b9e64bd28afa40fc3e067066021ea1ea1f8f06eab07fd1419e208082f6507793954f12c1c1cb1e88fd305d43fe20be4d033891011724815eca07fa0829e64c687447a23f4c1b8460dc3605fcc17307e43e33fe31bba3d43feac0bfe907fd0811d11f50de441e7984029d688193cc2014e0c4047d21dd11e70fd28538b1037fc71d7b1c72f6202fe20809e3040807c47f883f4c572c7963d639cb98189e23c587c86798e123d28af88fd707e1f03ff1812798202fdb408f08f587c43fd7819da880cf314049e6784ce74425fd7891d63fe9e1a788f065c560ded417307e23e9417d207e5f0f3cc1831791013ac7f11bc9c4dd5605ff1c97dda04ff944be3d023eb833833019c1980be1f023a23d11fae0938910105e4406eab12173c8139c3ce1bd941af27064f10815fd1033d282ea9fc87de8abd840ffc20472c7a23f57817dda24ffa40bfa2027fc205fd0411fc41f87c0cf3040671e2021d63b9240fc9a1473879c33cc1014eb443c9c5980a7062024f3141538510317548f3ac7e11⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
lemma pass131 : z131.Right := by
  exact ⟨⟨by decide,by decide,rfl,by unfold Atlas.conic;decide,by decide +kernel,by decide⟩,
    by decide,by decide,by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def z137 : MapQ := ⟨137,1,61,4,13,0x4ae5b6bb2d3194be5452f4314e1b81a2127a90de3ec932acc831281828a24ab467b7205f30742510a7ed7f086bf8b711745051dc82b234153050f85208a948facfef55452ba9bc7f555eb6a99b895b252e99029d21d1a2298ac789798b834aa0fa1886c2420ca126aa0c4ee1bca22af4aa29cfeea1b5209fd0dedd48077d7b1161c4252762bebecdf43a66579452843d94303c1d9a541315c790f971b2d950f34066d0c7fadaed54866fa1b1b5d0bdb86e4c82fb5a18fcd9ca90b2c64c42f742575511731088dd5014ca8da5d2888698cc4c253785078b24d65e6e6149d08a56c2d076553f0e30c53fec495d83039659fa6ea164159e20dd2390839e4b8f24f1d30e1ea857868ae88f2732b75fc968cbacc792b40f0b281fa95542d7b1ffafa470a5c1315bd5066056df1a9d5e990a5fdf7afa28ba765f95e5416d29c388db250a932db7f8a815eeec197d0e2195d30c42fc5966f90d902a4ddd0bbad2113140a62513c38c3cbca11e85,6,3,6,5,11,34,0x182f1502318003,0x400080401006010030d00020010200021080908000980c3040,0xc256b06da7275a4656,0xec7763bad7d5eeaf757baa3d2ee90f30b96bc5fdff6fc76b5b4dda06c63617afed78ea674eda69d2e693f3fd9f1cf8e7c73e39f1cf2675f3959bdcdee6f733598dcc6e63731b98dcc6e6372cb958ca5e4a3237909c02dfe2fab7b2bd2de0aeeb763bab5cbae176feb78d9a6cb9630b06d802be75a5ad2d696b4b5a5ad2d696af356ca97d48aa45522a8ad2f696141e9fdcfba71b3809b9cc765c928193a499e4cf2678b1c55a29313c897c23604501580ac05602b01580ac055f68fa77c23dddeeef777b53d75e74f177853bf5db4ecd76039c9ce4e72732b819c0ce067033819c0ce066fcb7b1bbed68695b479a22d04670b35198ec6562c30d5850bc15e0af05782bc15e0af05782bc15e0af05768ba259baca9654b2a583abe95daaca519a8994329dc4dca6b131297c4aca53129894c4a6253125291c487a40920490247aa18d04c81940ca0650187ff3ee1f3cf847b53aa1d1cdec6e93749ba4dd26e936e1b3cd846b53469a00ce663630517f4be05962c495f0af857c2b79574aba55d2a813649984a9236117c8a43f11f20e086ea31b17109fc484235114061830c1860c306182c61560a482dc0f406d03681b40da06d03000d0068034013806801a000,0x3e9c3e7c17c87c43e341f1e0bccbf5c19c5981a79a2023fa2823a2379189ff8c38f93c09f4c75dd2067882033ccd831790413e8771d81bc9c0af610371d815ece06e118370d813a23cc1bd840bf98aea1f3479a379589fabc0fc3a04b92409e945f4e2be23dd1fa2ff107cf83fd1413e1d023c67de1e88f787a87fc41fea0be8fe9c7bc8809ea1f90fd387c782f88fa50df5781fe880bfa203f0e815e4405fd381fe9c0be1f03f0f815c960d72583bcac09d61f4e0ff105e341fa61b9c3fd43fa50be23fd457447da8b791893fa87f4c17447ac63fe103fd0812ee92bfd38f3eaf0ebbaca9d53bd9c0dc3604fa60f9f05d11ea1f8f07ef837b28bbaac0970d81bd9c09d11b9240dc9615e9457387a237b1015e560ffa083f9f831d119c698084f104047fc2057b3955e4e57fa0823e943e5c37886e1b0375d819e2781a70a2061d11e58dec207fa1023fa1027f105fc41f7e0dc9204f1a0dd7606e4b07720417d305e21e70ffc207fab02ff880ffc2057b0817fd207e5d02f9740ff440572c815cf206e59027387eafe21eb0fc3e05ff0819e2080cf31c045ed22ffed83fd0811f4c1fafc0fe7e042e3b0379d813a2373c819e6680ce2cc045cb204ef0fd397f882e70fb87983e341fa40bf94bfc417ccfc43f4e1f1e0be8bf11f2e1de4106f2706f2a0be43f27834f344049c18808fae0b9c3e11e88de5675ff6819e6100ce1c404f8f408fa42dc9206e49027387983ee1fe61fd285d11e60dec2067982029e21809fd0811dc1f1a0fdf05cb1f8bc193c450509ce9809f76811d11fae6bcb8779041bc8e1be3d027f42047387da83edc1750f963e5c3fea5af65077b2855c9206f2206baa44dc9306f22067a87a23fd43bc820dc560cfea1fd20dce1fa20ff105d43f1a0fd385f41fe20ff105cc1ea9f3079c29e61c2cf10a14bcac4ce24c05f3f892e49027d306e1b0370d813a23d11eb1ff307c782e60f307e437b285bc880cf1040539d1010f88fa50ffe903ff1010f7a2be43e21e70f447e837b0817bd05f43ea1fd716f650b791432f25137248139c3ea1e4a1dec4053ad10717b1013c67f21f88f8f05f33ff8e2bfaf033831019ca9808bcaca9e61f2e1fbd0579583baac0be992e58f2c670e6029c4880972581b92409cd19c4882be4f0a9c49829724853ac7c281b9240a798a0a2e49027d206f6202fe31bf883ef41b9e40dcb306f250278f06e190370d813a23f11fe880cf304067882027f4404bda40ff4107fe1023d287e5c37447a237b101271a60738d1073fa0833c41012f69027f106f6103790413983ea1bc944dc920ce88f7879a3d43⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
lemma pass137 : z137.Right := by
  exact ⟨⟨by decide,by decide,rfl,by unfold Atlas.conic;decide,by decide +kernel,by decide⟩,
    by decide,by decide,by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def z139 : MapQ := ⟨139,0,18,2,13,0xe3200fd8ec315be520899b4df91562c298b8c19df14912165e4d83e5e60bfb5e45d83a8f48d6365ad731458ee482c6cf6b0ce2237916e199e2c24231a03695e01486ecacf9ec8f94280c0e7ca2e0e542c72994f30204d797249704686e771163794e1ae555921f39349ef887aa0c2f26a3fac32caed918ca4457ee5a84b0ca3284828128e0335bf3267bb935f6d76ec658e397f8a3c0aa66c3859a4bbb816543bd000a5236cea219b248967f9c452e81f31710d27ecbcec7f3f6f20d743bc3d8747254d7eba981c90e494ab4c4a98011c1825c9da4587023322149df94a10cdc74e701a73772f5cff9d79ae44b3801fc9d95831856ffd9dd52bb2dbd97398785b50dc06ef1f143b89969384a6d6615b87b5697e9334c4b872462112c91396706cb09576ae1f0ded40a1231f244737b39d02188965207eae69088422a39d9f120bff020eab526e6db3e32c5172a5ad4b23619b0799c98ad67dcfc60d53bfcd30beaa64c1b7290a887d01cccd861af98,7,3,7,6,21,62,0x1039f4f4450160000420080070c9042,0x3340243207001020ae280202195004007401000037002101e0060c01a081418400c80834160001200010000000085400000000c004,0x2f55b88aadced0ea769f43b31a178cc84466446db123458919dc480fe1468f01d6d79da1ac,0x893446623311988cc46623311988643da1d30d786bc35e1950b885c42e21710b8855c25e11507881ac0a202d009804c026013009804c025ff8fef7f13f21f4af987c5bdcde94f3d79ebcf5e28f0777d3b31d98ecc764baf1d5ee8373b3929c4ee1a706b7d5bd0dd26e93749b2ad726b935c9acad3c69e34f1a5ecf2672b33599accd66032b995ccae65732b9942c7963cb1e58f2c79636315d894c3d6133065832c196062fe97aebca5e52f29794bca5deade56f2b795b62d25678b2a583ab7d5a4ac555c2a41506a5b52728454089bf4d925d52ea9754baa5d52ea9754baa5d52ba950493a46921a8ea46ea2d112286942e207d0247e43eb9f28f947ca3e51f28f7a7b03d19e58eb274c3a61d30e7e72a38e9b80da66bb3491a14cf063b2fc17acb5c58b2bf15c4ae25712a414eca7653b29713a49b849824011cc8b844f22110007e63e11ea0e487243921c90e487243921c28dac6bc3511a88d446a23511a88d446883371918c586122ef1778bbc5de2ef1710acc54c28e13289604b025812c096043620e10708384021e70f3879c3ce1e70e987183461960c205dc2ee1770b5051c27412808d84382160fe07883741a00b8055822011008804402200f604f021006801a000,0x7ccfc43d430fea0be43f48172c7cb86e689f5c7758fd3825ec1057b481bd9409cb1fe20ba87e61ea8f2c45df204f7a2fd705f11f90de44045d5624fea4be23e945b8ec08f88fc84bc881dc36041d11e58dc9606e49027446e1b03715833e98bf5cd72c79c2b8ac19f110fea2ae1b03720417d30defc1fe10bc23f5c15c7604f10f970ee59037b2813d66bda409ea1f4a1be43f4a1bc8e39d631e9c1754f98370d813a23f43f1e0bfa8bed457447e23774835d5614bda409e21f1e0ff18dde1fa72bca83f4c17f086e59027c87c67d43bd840bf842f50fa50ee69027846f6583791837b515d535e5605795832f27067886f251770d8178f04b86c09d11fea0af27027c87e43f4e1fa40be43791c93eb92f7a0ff10570d817d205cb1bc881dcd325e9457886e1b03791410f10fccf9a3d43ea9f707c78379141baac09d43f50fd2043e4379103bbac1be952e88ae69122e6902fe40ba23cb1b8820dec105fc215d5606f2b025ed204e68ff296f238772cc13e903e7c178cfdc37b1053d282f88fc46f60822f2b06bd9429e21baac0aee902bda408b9e408e70dc9204e70f446e2b06b8ec0dc3604e88f9f05f41bc8a1af220375d813a237b10107997d23cb1f909f5cf7387ac22e490274457b0812e69127345791811791c178f05f43f4a0de4106f61027387a225c36041f5c77447c783e7c1750fe90ef88f987ca83f5c17307da82e58f58c7447a23f5c11e215c3604f10f8f07e982e60dcb206f20827996e7b0ef1e0bd43de1⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
lemma pass139 : z139.Right := by
  exact ⟨⟨by decide,by decide,rfl,by unfold Atlas.conic;decide,by decide +kernel,by decide⟩,
    by decide,by decide,by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def z149 : MapQ := ⟨149,1,60,1,12,0x1e3cc8561a92bca3a4f1e8aa0ff3a65d34da0a37eb492e6a567317c1326bfd2e769bb6bd329c8108581bf109c2b74dd93e1ab458a4849ee64529ba9ab8649c887823715f5b403834b3460664b5db42b08d29214349f6a36110546aeae70c049255a4e84777d3ee37e064aef21601f10f7698f25cfa3ef0352a0c57a83967ebb545715cd1469a06e2604b7ba805ddd525090cdfdf407e2867f0dadf88c37d9772af1c5f8ced885eca8ac552250220c5de872ab2d4e55a84f53170793fbe5ffeda0e7ccce0908a22b050e3e844a4314c0a44c5561a228a2b7c7b19b13d06ea56e437110e41786079484ae6f350cd744ce6f6675373b9d4377977ece50d4bb8fb25b8d591dc9f6c1cc805326db577e41064748b94ca90a057c81818bbfcc774e4a3d50bde51081a4acc62feed446b4eda9a288651e182ad41b86086f10b7b6acb70d5c5c290979c24b641453f455e3855bb6d7ba4feccfb40242528481dd5e4a8d1248ded1dce6ce04e2295c1184798ba2df2c7e119fd629e4a37b9442b5f670c74077693e5c41d8a90057c,9,3,7,1,0,300,0,0x800000000000000300600000000000a600080c6000000200000a6000000800000000000000000040004000000000000000000000000000402800000000000200c60008000002000014000000000000000040000000000000004000000200000000000000e008094000000004000000000000140020000001000008000400000000000000000400000020a0003000000000000000000000002000000c001800002d800002d800000005000000000000000100004000c000000000000000000000000000c00500000000000000000002000000000000000000800002000800004080000000000025000000000000000000080000020001020000000000000000000,0x80c0213057d41df6fa83c0600ff9973d58cee7ab04d273a769b274d9454c04e759831d0f2a639e254,0xac0ab3ab3ab3aa1a94a81a74a74a74a67a5aa5aa5aa4da4aa3da2aa2aa2aa079fa9c69b99b69a999698998797a97a97a97796a95d95094d94092e92191e9119119118ff8f28f28f28f28f28e58d28c58b28a089387086385684983c82a82a82a82a82a81d80b7fe7eb7de7dc7dc7dc7ca7bd79a78d78a77d77b76e75b74e74e74e74b73e73171e6fb6ee6ee6ee6ee6ee6e16d46c76b46a76846846846846846776546526456386266226156156156156156156156086065e25d55d25c55c55c55b85a55a55a55a55a559358657956655955654953752a51750a4fd4f94ec4df4dd4dd4dd4cb4be49b48e48e48e48147f47246545845645444743a4274154084084084084084084084084083fb3ee3ec3df3d239e39c38f38c37f37236536335635635635434733a32d32030d30d30d3002f32d02c32c32c32b62a32962942872842842842842842842842842842842842842842722652582552482352352352352352122051f81e61e61e61d91d71ca1bd1bd1bd1bd1bd1bd1bd1b01ae1ae1ae19b18e16a15d15013d12a11d10b0fe0fe0fe0fe0fe0fb0ee0e10d40d40d40d40d40d40d40c70c40c40c40b70a409708407106405704a03d01a01a01a01a01a00d000,0x3f882e88fd305d11f7a29e61e88f3879a239c2f7a2bfa8bf5cd7447c783fce7fa73bb823e22fa41be4274447347c43f331f11fea7be223a83f4a17887e22ea41ba22f6a2beb8ef08fd207d386f90f887dc7e21f6a2bcc3e5c37447fa8672c4f2e1b9c3e341f1e0ba863a227445f5c778447c47e8be3c13d287f4217787cc3d53e88f2084f90fd387eb86f10f8f07eb823a23f11f2e183a23cd11f4c5fe62b96239a3cb178f05f5c77387ccbf5c13e223a87e3c17385f48378cfe421f11e709f4837c87d387f4e77c87e667d179a3d110eb1f445f4c37f20df21eb1f844e58f447fa87fd61f2a08f908e88f2c7ac67acce88fc87983f21fa409cd1ea1f8f07f942ea1f847f8c67444e888fa41be63d111f217d705e341f7e3bccbe21fae0b9627d07a23d111fc417885fc41f6a2b963d11fe628fa63bc43fc4178847307e43e31e588e88ff104ea1fd70cfae79f21f32f2c7e83eb43fa40baa7e21⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
lemma pass149 : z149.Right := by
  exact ⟨⟨by decide,by decide,rfl,by unfold Atlas.conic;decide,by decide +kernel,by decide⟩,
    by decide,by decide,by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def z151 : MapQ := ⟨151,0,72,3,13,0xd58533966430085a6213cff9bd821e4320ab5b265114f94747a44ad8a59baf8e225eb3d463b5e691ca94a603e2d36d845df9e8b71312930587d0f63a2bf710f2be93038cb50f23ecb3d03f5ad0164b35cf5d6a291f9084561c49845ab8a90e35948a12eca1141c8458eaf9eb40647eb931d6bba262186fcec3eb35227832635b88c1e45203bad49bb3ca9eb4f4c1cb6abae53131655820047f4a2459017c242962624a37f6868fd0bfe506c028297d597c4112bda8fd7c74c7964d809c5a09e9693ee937a466999f0008398b498bde663032d4a09339ef6548211e1d2c460887169f0d156aba24691294730f2f6f21ad8d2fd7cd10ce5202f35ecd22c8a9dd28d48e127679cb237e5d6c7b42c103a59879e495d94409f2e464035ba23a1eca9a56ae034480b7d01687d84a790c6f9d325a090d758a9273cecf331125d566399f572e3a08b3a1acd936344b261617e3505b2ca3911582aaf5ed4acf447b08edccc476127a70b004b5818d6af92d49bbcc6cf847c34cd74215982147d287de7442a939ff5f5ddf5daaca88b432fa232,7,3,7,6,21,62,0x200f00c2810010001421e1140002000,0x20080280280200020010102008000200c0301aa52884c045a040000207880a0000408100040380000080080000104000520000100,0x424f2e0df97c7bb823ddd003e28006d4d8131f318ea5d408301fc29ee613172ce034,0xffbffdffd5fa5fd2fe97f31f41f8f7c47dcbed8f65fafbccbe58f25f833b45d95ecaf657b2bd95ea174d79cbcd8e15f07b787bb6dd4ee736e1b63dab6ccf64daacd566ab353fa71d32695f3d19dbce767073839c1ce0e7073839c1ccf66471ef8eac7563ab0f186bc2460ef07783bc1de0ef05d817c0be05efb57cdbe05ecef0b778b9ddcbadbd6d1b68db46c9d641aca561eb0f587ac3d61ea9553da9ed4f6a7b53da9ed4f69d54dda6852a28ab448a2451228773d39e9cf4e74f39a9cd4e6a73539a9c6cdee67d331998ccc66493179854be25f12f8975cab253f27c916487e3f91ef8f1462e29d14188ac4221f70ba856c2820fb070826c102067026813409a04d026813409a04d0267ec3f2def6f6e78dbc39e1cf0e780bb35d80e8273ab9a1cd0e6872db8e1c14dfd6ed3735ac6d5667db3b9996cbe65f32f9962ca4652329192ec6f637b1bd82cc095cb2e256f8b3b57f2bc55c8ad75652af557aabd54029cd44aa184bf25c51dc8e146322e515889a42ea1410868364149fc0efc7713b21d5ce947053829c14df069534419c4c9c6412f71784b1c5812c09604b0258128914149f04eb26f12ec93048b23f10107ee3c91e48f247923c91e48f246cc3591a60c4c5602a314b08cc466233108080c4062030fb07a43d21e90bb05a428c139096031016e07903c81e401a000,0x754ef220217b285baac39cb1b86c0fc7a07f2f02bd8619f481fe40be437b481bd9429d11f30ea85ff081fe840bfe203fd0811ce1f31bfa102bcac0bf882ffac0fc3e07e3d027cfa04fe20bc67fc41f87c0fc7a057b0813983fc83b9240ffda247d205f21baac0deca17faf03f1783fe8a0975587f87c0fc3a047347fed07fd38105e5606f69027847e67e11bc947dc9204e70f307cb87fc417c47eb8379583febc1bfaf0abcac1beb82e88fc3e05f37831e33f90ffc207fab023e6d03f37815cd204e88f887223e945fa43be23fb68ff93c0fc3a04fe840970d81f93c0fc7e04758c7fc207fe082ff8408b9240dc9204e68fbd07d382eb1fa86f62027f586e590372c813983dc1f90dc3606e1b021e21f3e0dc3606e1b027447e943e3c1ffb40970d813c437b395bd840de4105f1e817f42057248139c377489fe9c1fc5e0ffa30abc9c1bfa083fd0815dd204e58dec206f6082f6a0ba23e7c1fabc0ffc30d71d813c23e91bc8c1bfa8abc8e4ff4707fa1027d3a5f21e88dc3606f2702bda40dec205fc415cd606f27027447e43f4e75e4406f6186f5a0be43e91eb1f447e902f50fd706f6912f93c28ea1f8d07c782fa40ffda07fe2023eb82f90fb707f882f08f386e4903f2681feac2ae790278f06f228370d813c4370d81bbac39d11e88ddd656eab07791033d43dc1f1e0ff105e21fa40f9f05ea1f90f8cfcb8779143bd8a1be9c2ee0f8f07f9c3f1e817f42047d17d28372481f8f40ffc1047387b83e3c1f3e0fd38dd51fea2fd5e15795833a23ce1f88fbd17cb86bc8a19791c33e83f4e1fa40be43e945fea44fc3e07e1d027c3e0473445ed226f2b12febc1ffca247387fa87f4c17447e67cc1e88dc560df5c73e6d13f37897f4407fa1023a223fa1025c9607e4d025c9607e3d023963d11bc9cadec206f20827d206ebb0370d813a23cb1eb1f2c7e4373c81bc820bd38ae70f970ef22877b0c378f05cc1f87c0fc2a05791017e5e1ffe903fd1017c9e0c3d4377495b86c0de4405ff081fbb4097b0813a237b48103e23e67fe10be90b79103b92409cd1e68f887c43e3c1f1e0dec5041fd103f9b439f36872f6103725813a23d51e60fccef6082179583bba409d11f6a2dc5606e1b03710417d705d63b92409fc41f6e0ba8779101f87c0fc5e0cfa64b963e3c1f93c0fc9a0570d813a237b0817fc207fa1027cda07fe9023a23dd1ea1f447fa83f4c77f507f882ea1fc47fa877b481ffb40bfed02bda40bfa8ae68fc7a05fd0811ed45b8ac1dc3606f2206fae0ba23f21fe41de440df4817f317f8837b081bd820de4104e60f307f98bfc41bd840de650ef20827970fd282f48f997963ff10507c9e05724817c9e057248139a3f481f1e0bac7f11baac0deca1572481bc9c1bd282f88ff4e157b4817d71dfd43f8bc1ffc30c7f4105fd0811d11⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
lemma pass151 : z151.Right := by
  exact ⟨⟨by decide,by decide,rfl,by unfold Atlas.conic;decide,by decide +kernel,by decide⟩,
    by decide,by decide,by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def z157 : MapQ := ⟨157,0,44,3,13,0x35aa6286d3593d190dee438c0971caeb0cf58af4ba0d2b1a80192e547bee28429b66909db0f0d49a7e8c4bb1c4f6a958fadd005256f31eb07eb1185c8f078ded22d6d8b131514c9f045ed8228109e65fbfbf59396e0021eabf246c397868d0cf4c0e3e8b512734440c92e1efd14e0a717855cfca0fbefcb3fb898f577dfa3f8760e3707ea2497505da50e79550fb8a076a4b7eaf78c559bf34ff9a26e318b062b8fb93206891ff8ca0882c4a992acb7bd49ba332068df0f4bf0c34c2eec35b65701724019860a1e771874055376339c19d4d623864a8fb46aff96e22ca105e912eb909d5bb21e1ec60e69b6b0f21313c61c9ea32c56a12dc6dc83b6676972502b10d7ae0f186c9e26f784de24b37a00c18b965e4326324d8f8650a52e100d1adb12a7f0460f83163e57067b756b887a7d0fc9da923f20e4185dbb8508a0fbaa69400d9719fc3041fa80b97b70b2e1c9c4bcfc1fc612ee54c7e0c428a321facea3945d88dc4c4b36cb1e72108898eded89212125d61e335bd41a429d4621f130bcb8e556bc909d20f18005a0b08a08c241bc8b234a0bf8d0730eb523768bab,1,4,4,6,19,58,0xe08e15a7c194004218000944604a,0x3200511040008020123520111137100116174100000100011083001061,0,0x9de4ef27793bc9a64cfe67f33f99fccfe66530f9814bc25e12f094b4a264f9252929494a48b222911488a42b1d78ebc75e3af1d78ebc75e3af1d78e5468a32b1888bdc5621d10db86dc36e1b70db86743061690a7853c29e11f08281e40be004ff57f43f3df7afb07aabd21e76f137833b61db0ed8765baf9d7cebe732b961c86e3671b38d9c52e1c70e3871c1edec6efb631afed726b2b4e5a58d1f6893415a0ad0565fb2c994ac7762a311d874c176052f797a2b795b3ad6969aafa57d2be95daae0569aa99496a3e51f28f947ca3e51f28f9462a0450228113ee9e54e626fd36499b4c4a5f12ce95a4a6a4ed27693b49da4ed27693b47d23b51c08d3455a2790ec86942e20d103880f4011facfa67c63e31f18f7277b39a9ca0d9c6c135a1a9ccf266c33619b0cd866c33619b0cbe61d30e9874c165fe2f31764bb25d92ec9764b5659e2c895f0ac85572a514789e24e426b92ac9564ab25592ac9564ab24c92308d245c22e11708b845c227909c8344051fc0f987b23b61d48e7071e33719b8cdc66e3371950c746202fe15e8ac05602b01580ac0546279133896849a22a11508a845422a11508a843a21010808404202100fb87a83cc1d90ec87643981b30d986cc3661b30d305902c81640b205902ae13409a04d026813409a04d024e10408204101ee0ea07503a81d40ea07503a81ba0d005f02c40d605e018809001a000,0x7d5e05ff081fe8409fd0815e4104e88fa47f883f4c97707f882ff840be7d0a7f561577c813bc3f21fa409620413e8bf4a1fe50ba23fd45ff880af69027c86f220efa43bc43dd1f10f8d07c782f9340fc7e04febc29f1f815ed214f08f58fc43f21e60ff4414758dff4c13fa1025e5674f88fd385ff4c103e43ce17fc2047f515d117fc514f8740972581b92409d63e58ff506ee9027446f220ff1f810ea1fd47e6f02bd840bfa102b9a409d111fc417307aa7e61e70fa517e906e70dc9217fe507ff6813fa92f19fc87d437b101b8ec09e21eb1fc87a237b4953f3f027c3a047c47cc7f2e812e7b0279f07df86ea1f887f883fd41758ee7903724813a23ff081fe840975583bd8409f5c37387a23f5c1bd8c0ffc607fe3023c43de1e68de4e27fe50a1fd7833e6d065e4406f62027a87a23f36815d5604fa0f8f05fd4810e58f386f23827d30de211f5c17447a23f4810f9fc2ff4204fea0be23e21ef0deca2dfc6378cef2706f7a2be43f45fe70dec704fe8828e88f446e1b027c3e047347a877b481fe8409fd411795833e4d02b92409e11ffa46ae5b06f87c0bfa3023a23cb1f32be6f02bda409d11ea1dec206e5902bd8409fc63750fe1f023e237b0817f42047447a23f4c90febc28e70f346f22077910303fa10279f05e65e60dcb606e1b027af15e61f7a1fd29df11e70dd5625f5c9798c7f105cb1fea0ba87fcc1f1e0bdc3d43e88ff460ffa30a5ec206f2082750fba3e21f1e0bfa863fe187f1f811d11eb1fa704b48819f5cd7447e83e5c3f7a2be43cc17fda0473843a23d11f9b4487446e4902bc820dc560cf90f9f07e906f08ff18fe982e70f447bc3d41fa71b9c3ff0812f61022f2b067446e4b02b92409cd1bcac19f11⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
lemma pass157 : z157.Right := by
  exact ⟨⟨by decide,by decide,rfl,by unfold Atlas.conic;decide,by decide +kernel,by decide⟩,
    by decide,by decide,by decide +kernel⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
lemma listed : ∀ q ∈ [11,13,17,19,23,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157], ∃ P : MapQ,P.q=q ∧ P.Right := by
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨⟨z11,rfl,pass11⟩,⟨z13,rfl,pass13⟩,⟨z17,rfl,pass17⟩,⟨z19,rfl,pass19⟩,⟨z23,rfl,pass23⟩,⟨z31,rfl,pass31⟩,⟨z37,rfl,pass37⟩,⟨z41,rfl,pass41⟩,⟨z43,rfl,pass43⟩,⟨z47,rfl,pass47⟩,⟨z53,rfl,pass53⟩,⟨z59,rfl,pass59⟩,⟨z61,rfl,pass61⟩,⟨z67,rfl,pass67⟩,⟨z71,rfl,pass71⟩,⟨z73,rfl,pass73⟩,⟨z79,rfl,pass79⟩,⟨z83,rfl,pass83⟩,⟨z89,rfl,pass89⟩,⟨z97,rfl,pass97⟩,⟨z101,rfl,pass101⟩,⟨z103,rfl,pass103⟩,⟨z107,rfl,pass107⟩,⟨z109,rfl,pass109⟩,⟨z113,rfl,pass113⟩,⟨z127,rfl,pass127⟩,⟨z131,rfl,pass131⟩,⟨z137,rfl,pass137⟩,⟨z139,rfl,pass139⟩,⟨z149,rfl,pass149⟩,⟨z151,rfl,pass151⟩,⟨z157,rfl,pass157⟩⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
lemma middle (three : Three) (o : n%2=1) (j : ¬3∣n) (e : 830123≤n) (s : n%5=1 ∨ n%5=4)
    (m : ∃ q ∈ [11,13,17,19,23,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157],∃ d : ℕ,(d^2+6*n)%q=0) : Ordered n := by
  obtain ⟨q,h,d,b⟩ := m
  obtain ⟨P,rfl,k⟩ := listed _ h
  exact close k three o j e s b
end MapQ
end Dawn
end Fan.Beam
end PowerEight

open PowerEight PowerEight.Fan.Beam PowerEight.FilterN
theorem OMA.solution : OMA.R_oeis_a284343_R2.H2 := by
  intro n t h
  have o : n%2=1 := by omega
  have j : ¬3∣n := by omega
  have s : n%5=1 ∨ n%5=4 := by omega
  have a := OMAmo302465R1H1Legendre.legendre_three_squares
  by_cases l : n<1500000000000
  · by_cases e : Avoid zT n
    · obtain ⟨u,v,w,r,f⟩ := zwon e l h
      exact ⟨u,v,w,r,by omega⟩
    unfold Avoid at e
    push Not at e
    exact Dawn.MapQ.middle a o j (by omega) s e
  exact Dawn.big a o j (by omega) s
