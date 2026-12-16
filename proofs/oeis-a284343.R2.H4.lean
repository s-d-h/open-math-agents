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

def Ordered (n : ℕ) := ∃ u v w : ℕ, u ≤ v ∧ n=w^2+2*v^2+3*u^2

theorem zero_iff {n : ℕ} : Rep n 0 ↔ Ordered n := by
  constructor
  · rintro ⟨x,y,z,w,_,rfl,h⟩
    exact ⟨x,x+y,w,by omega,by rw [show z=2*x+y by omega];ring⟩
  · rintro ⟨u,v,w,hu,rfl⟩
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hu
    exact ⟨u,y,2*u+y,w,by omega,by ring,by omega⟩

def Special (n : ℕ) := n ∈ ({7,13,23,65,127,157,322,407} : Finset ℕ)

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

def mask (w v : ℕ) := full w v ||| spread 5393 18 ||| spor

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
    Bits.mask 1580 384 &&& Bits.block 2500000 = Bits.block 2500000 := by
  decide +kernel

theorem smallOrdered (n : ℕ) (hn : n<2500000) (h4 : ¬4 ∣ n) (h10 : n%16≠10)
    (he : ¬Special n) : Ordered n :=
  Bits.covered bitsCheck n hn h4 h10 he

namespace Fan.Beam.EvenNet
def Pass (d s : ℤ) := 0 < d ∧ (d ≤ s ∨ d ≤ -s)

def Angle (a b e : ℤ) : Prop :=
  Pass (a+e) (a-b-e) ∨ Pass (a-e) (a-b+e) ∨
  Pass (b+e) (b-a-e) ∨ Pass (b-e) (b-a+e) ∨
  Pass (-a-b) (b-a+e) ∨ Pass (-a-b) (b-a-e)
end Fan.Beam.EvenNet
abbrev Shift (t : ℤ) := t=1 ∨ t=2 ∨ t=4
open Fan Fan.Beam Fan.Beam.EvenNet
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

end Wide
theorem ordinary : OMA.R_oeis_a284343_R2.H4 := by
  intro n hn hx a ex
  have L : Three := OMAmo302465R1H1Legendre.legendre_three_squares
  by_cases b : n<2500000
  · exact .inl (smallOrdered n b hn hx ex)
  by_cases m : 3 ∣ n
  · exact .inl (ordered_three L hn hx m)
  have he : n%4=2 := by omega
  right
  intro t val
  have h5 : (t:ZMod 5)≠0 := by rcases val with h|h|h <;> rw [h] <;> decide
  rcases Wide.twoChoices n t h5 with l|l
  · refine ⟨t,Or.inl rfl,Wide.shifted L he hx (by omega) (by omega) (by omega) l ?_⟩
    rcases val with h|h|h <;> rw [h] <;> norm_num <;> omega
  · refine ⟨8*t,Or.inr rfl,Wide.shifted L he hx (by omega) (by omega) (by omega) l ?_⟩
    rcases val with h|h|h <;> rw [h] <;> norm_num <;> omega
end PowerEight

theorem OMA.solution : OMA.R_oeis_a284343_R2.H4 := PowerEight.ordinary
