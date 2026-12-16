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
    (T:∀ m:ℕ,Squarefree m →
      (m % 8=1∨m % 8=2∨m % 8=3∨m % 8=5∨m % 8=6) → (∃ x y z:ℕ,x ^ 2+y ^ 2+z ^ 2=m)) :
    ∀ k:ℕ,(k % 8=1∨k % 8=2∨k % 8=3∨k % 8=5∨k % 8=6) → (∃ x y z:ℕ,x ^ 2+y ^ 2+z ^ 2=k):=by
  intro k hk
  obtain ⟨m,s,hsm,hm⟩:=Nat.sq_mul_squarefree k
  have hs:s % 2=1:=by
    by_contra hs
    obtain ⟨t,rfl⟩:∃ t,s=2*t:=⟨s / 2,by omega⟩
    have:k=4*(t ^ 2*m):=by rw [← hsm]; ring
    omega
  have hs8:s ^ 2 % 8=1:=by
    have h8:s % 8=1∨s % 8=3∨s % 8=5∨s % 8=7:=by omega
    rcases h8 with h | h | h | h <;> simp [Nat.pow_mod,h]
  have hmk:m % 8=k % 8:=by
    rw [← hsm,Nat.mul_mod,hs8]; simp
  obtain ⟨x,y,z,hxyz⟩:=T m hm (by omega)
  exact ⟨s*x,s*y,s*z,by rw [← hsm,← hxyz]; ring⟩
lemma dvd_of_dvd_sq_add (p:ℕ) [Fact p.Prime] (hp:p % 4=3) (m R:ℤ)
    (hmR:(p:ℤ) ∣ m - R ^ 2) (hpm:¬ (p:ℤ) ∣ m) (e y:ℤ)
    (h:(p:ℤ) ∣ e ^ 2+m*y ^ 2):(p:ℤ) ∣ e∧(p:ℤ) ∣ y:=by
  have hm':(m:ZMod p)=(R:ZMod p) ^ 2:=by
    have h0:=(ZMod.intCast_zmod_eq_zero_iff_dvd (m - R ^ 2) p).mpr hmR
    push_cast at h0
    linear_combination h0
  have hR:(R:ZMod p) ≠ 0:=by
    intro hR
    apply hpm
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,hm',hR]
    simp
  have h':(e:ZMod p) ^ 2+(R:ZMod p) ^ 2*(y:ZMod p) ^ 2=0:=by
    have h0:=(ZMod.intCast_zmod_eq_zero_iff_dvd (e ^ 2+m*y ^ 2) p).mpr h
    push_cast at h0
    rw [hm'] at h0
    exact h0
  have hy:(y:ZMod p)=0:=by
    by_contra hy
    have hRy:(R:ZMod p)*(y:ZMod p) ≠ 0:=mul_ne_zero hR hy
    have hsq:IsSquare (-1:ZMod p):=by
      refine ⟨(e:ZMod p)*((R:ZMod p)*(y:ZMod p))⁻¹,?_⟩
      field_simp
      linear_combination -h'
    exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp
  have he:(e:ZMod p)=0:=by
    rw [hy] at h'
    simpa using h'
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd e p).mp he,
    (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy⟩
lemma even_padicValNat_sq_add (p:ℕ) [Fact p.Prime] (hp:p % 4=3) (m R:ℤ)
    (hmR:(p:ℤ) ∣ m - R ^ 2) (hpm:¬ (p:ℤ) ∣ m) :
    ∀ (N:ℕ) (e y:ℤ),(N:ℤ)=e ^ 2+m*y ^ 2 → Even (padicValNat p N):=by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro e y hN
    by_cases hN0:N=0
    · subst hN0; simp
    by_cases hpN:p ∣ N
    · have hpN':(p:ℤ) ∣ e ^ 2+m*y ^ 2:=by rw [← hN]; exact_mod_cast hpN
      obtain ⟨⟨e',rfl⟩,⟨y',rfl⟩⟩:=dvd_of_dvd_sq_add p hp m R hmR hpm e y hpN'
      have hpp:p.Prime:=Fact.out
      have hp0:(p:ℤ) ≠ 0:=by exact_mod_cast hpp.ne_zero
      have hdvd:(p ^ 2:ℕ) ∣ N:=by
        have:((p ^ 2:ℕ):ℤ) ∣ (N:ℤ) :=
          ⟨e' ^ 2+m*y' ^ 2,by rw [hN]; push_cast; ring⟩
        exact_mod_cast this
      obtain ⟨N',rfl⟩:=hdvd
      have hN'0:N' ≠ 0:=by rintro rfl; simp at hN0
      have hN':(N':ℤ)=e' ^ 2+m*y' ^ 2:=by
        have h2:(p:ℤ) ^ 2*(N':ℤ)=(p:ℤ) ^ 2*(e' ^ 2+m*y' ^ 2):=by
          have:=hN; push_cast at this; linear_combination this
        exact mul_left_cancel₀ (pow_ne_zero 2 hp0) h2
      have hlt:N' < p ^ 2*N':=by
        have h1:1 < p ^ 2:=Nat.one_lt_pow (by norm_num) hpp.one_lt
        nlinarith [Nat.pos_of_ne_zero hN'0]
      have hev:=ih N' hlt e' y' hN'
      rw [padicValNat.mul (pow_ne_zero 2 hpp.ne_zero) hN'0,padicValNat.prime_pow]
      exact Even.add even_two hev
    · rw [padicValNat.eq_zero_of_not_dvd hpN]; exact Even.zero
lemma form_is_two_squares (m Q:ℕ) (hQ0:0 < Q) (hm:Squarefree m) (hQm:m ∣ Q+1)
    (hQ:∀ p:ℕ,p.Prime → p % 4=3 → ¬ p ∣ Q) (G:ℕ) (R e y:ℤ)
    (h1:(m:ℤ)=R ^ 2+G) (h2:(Q:ℤ)*G=e ^ 2+m*y ^ 2) (h3:(m:ℤ) ∣ R - e) :
    ∃ u w:ℕ,G=u ^ 2+w ^ 2:=by
  rw [Nat.eq_sq_add_sq_iff]
  intro p hp hp4
  obtain ⟨hpp,hpG,hG0⟩:=Nat.mem_primeFactors.mp hp
  have:Fact p.Prime:=⟨hpp⟩
  have hpG':(p:ℤ) ∣ (G:ℤ):=by exact_mod_cast hpG
  have hprime:Prime (p:ℤ):=Nat.prime_iff_prime_int.mp hpp
  have hp0:(p:ℤ) ≠ 0:=hprime.ne_zero
  have hpm:¬ (p:ℤ) ∣ m:=by
    intro hpm
    have hpR:(p:ℤ) ∣ R:=by
      have hR2:(p:ℤ) ∣ R ^ 2:=by
        have:R ^ 2=m - G:=by linear_combination -h1
        rw [this]; exact dvd_sub hpm hpG'
      exact hprime.dvd_of_dvd_pow hR2
    have hpe:(p:ℤ) ∣ e:=by
      have hRe:(p:ℤ) ∣ R - e:=dvd_trans hpm h3
      have h:=dvd_sub hpR hRe
      simpa using h
    obtain ⟨R',rfl⟩:=hpR
    obtain ⟨e',rfl⟩:=hpe
    obtain ⟨G',hG'⟩:=hpG'
    obtain ⟨m',hm'⟩:=hpm
    have e1:m'=p*R' ^ 2+G':=by
      apply mul_left_cancel₀ hp0
      rw [← hm',h1,hG']; ring
    have e2:G'*(Q - y ^ 2)=p*(e' ^ 2+R' ^ 2*y ^ 2):=by
      apply mul_left_cancel₀ hp0
      have h2':=h2
      rw [hG',hm',e1] at h2'
      linear_combination h2'
    have hdvd:(p:ℤ) ∣ G'*(Q - y ^ 2):=⟨_,e2⟩
    rcases hprime.dvd_or_dvd hdvd with hG'p | hQy
    · have hm'p:(p:ℤ) ∣ m':=by rw [e1]; exact dvd_add (dvd_mul_right _ _) hG'p
      obtain ⟨m'',rfl⟩:=hm'p
      have hsq:p*p ∣ m:=by
        have:((p*p:ℕ):ℤ) ∣ (m:ℤ):=⟨m'',by rw [hm']; push_cast; ring⟩
        exact_mod_cast this
      have hu:=hm p hsq
      rw [Nat.isUnit_iff] at hu
      exact hpp.one_lt.ne' hu
    · have hQ1:(p:ℤ) ∣ (Q:ℤ)+1:=by
        have hmQ:(m:ℤ) ∣ ((Q+1:ℕ):ℤ):=by exact_mod_cast hQm
        have hpm':(p:ℤ) ∣ (m:ℤ):=⟨m',hm'⟩
        have:=dvd_trans hpm' hmQ
        simpa using this
      have hy1:(p:ℤ) ∣ y ^ 2+1:=by
        have h:=dvd_sub hQ1 hQy
        have e:(Q:ℤ)+1 - (Q - y ^ 2)=y ^ 2+1:=by ring
        rwa [e] at h
      have hz:((y:ZMod p)) ^ 2+1=0:=by
        have h:=(ZMod.intCast_zmod_eq_zero_iff_dvd (y ^ 2+1) p).mpr hy1
        push_cast at h; exact h
      have hsq:IsSquare (-1:ZMod p):=⟨(y:ZMod p),by linear_combination -hz⟩
      exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp4
  have hmR:(p:ℤ) ∣ m - R ^ 2:=by
    have:(m:ℤ) - R ^ 2=G:=by linear_combination h1
    rw [this]; exact hpG'
  have hev:=even_padicValNat_sq_add p hp4 m R hmR hpm (Q*G) e y (by push_cast; exact h2)
  rw [padicValNat.mul hQ0.ne' hG0,padicValNat.eq_zero_of_not_dvd (hQ p hpp hp4),zero_add] at hev
  exact hev
lemma mink (m Q:ℕ) (b:ℤ) (hm0:0 < m) (hQ0:0 < Q) :
    ∃ x y z:ℤ,¬(x=0∧y=0∧z=0) ∧
      (Q:ℤ)*(Q*x+b*y+m*z) ^ 2+(Q*x+b*y) ^ 2+m*y ^ 2 < 2*m*Q:=by
  classical
  have hQr:(0:ℝ) < Q:=by exact_mod_cast hQ0
  have hmr:(0:ℝ) < m:=by exact_mod_cast hm0
  obtain ⟨a,ha0,ha2⟩:∃ a:ℝ,0 < a∧a ^ 2=Q :=
    ⟨Real.sqrt Q,Real.sqrt_pos.mpr hQr,Real.sq_sqrt hQr.le⟩
  obtain ⟨c,hc0,hc2⟩:∃ c:ℝ,0 < c∧c ^ 2=m :=
    ⟨Real.sqrt m,Real.sqrt_pos.mpr hmr,Real.sq_sqrt hmr.le⟩
  obtain ⟨r,hr0,hr2⟩:∃ r:ℝ,0 < r∧r ^ 2=2*m*Q :=
    ⟨Real.sqrt (2*m*Q),Real.sqrt_pos.mpr (by positivity),Real.sq_sqrt (by positivity)⟩
  let M:Matrix (Fin 3) (Fin 3) ℝ := !![a*Q,a*b,a*m; Q,b,0; 0,c,0]
  have hdet:M.det=a*c*m*Q:=by
    simp [M,Matrix.det_fin_three]
    ring
  let f:(Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ):=Matrix.toLin' M
  have hfdet:LinearMap.det f=a*c*m*Q:=by
    rw [LinearMap.det_toLin',hdet]
  have hdpos:0 < a*c*m*Q:=by positivity
  let g:(Fin 3 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap
  let B:Set (Fin 3 → ℝ):=g ⁻¹' (Metric.ball (0:EuclideanSpace ℝ (Fin 3)) r)
  let s:Set (Fin 3 → ℝ):=f ⁻¹' B
  have hBvol:volume B=ENNReal.ofReal r ^ 3*ENNReal.ofReal (Real.pi*4 / 3):=by
    have h1:=(PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
      (measurableSet_ball (x:=(0:EuclideanSpace ℝ (Fin 3))) (ε:=r)).nullMeasurableSet
    rw [EuclideanSpace.volume_ball_fin_three] at h1
    exact h1
  have hsvol:volume s =
      ENNReal.ofReal |(a*c*m*Q)⁻¹| * (ENNReal.ofReal r ^ 3*ENNReal.ofReal (Real.pi*4 / 3)):=by
    have h1:=Measure.addHaar_preimage_linearMap (volume:Measure (Fin 3 → ℝ)) (f:=f)
      (by rw [hfdet]; exact hdpos.ne') B
    rw [hfdet,hBvol] at h1
    exact h1
  have fund:=ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) (volume:Measure (Fin 3 → ℝ))
  have hF:volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3)))=1:=by
    rw [ZSpan.fundamentalDomain_pi_basisFun,volume_pi,Measure.pi_pi]
    simp
  have h_symm:∀ v ∈ s,-v ∈ s:=by
    intro v hv
    simp only [s,B,Set.mem_preimage,mem_ball_zero_iff,map_neg,norm_neg] at hv ⊢
    exact hv
  have h_conv:Convex ℝ s :=
    ((convex_ball (0:EuclideanSpace ℝ (Fin 3)) r).linear_preimage g).linear_preimage f
  have hvol:volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) *
      2 ^ Module.finrank ℝ (Fin 3 → ℝ) < volume s:=by
    rw [hF,hsvol,Module.finrank_fin_fun,one_mul,← ENNReal.ofReal_pow hr0.le,
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    have h8:(2:ENNReal) ^ 3=ENNReal.ofReal 8:=by norm_num
    rw [h8,ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    rw [abs_of_pos (by positivity)]
    have hac:(a*c) ^ 2=m*Q:=by rw [mul_pow,ha2,hc2]; ring
    have hr3:r ^ 3=2*(a*c) ^ 2*r:=by
      have:r ^ 3=r ^ 2*r:=by ring
      rw [this,hr2,hac]; ring
    have hrac:14 / 10*(a*c) < r:=by
      have h0:0 < a*c:=by positivity
      by_contra hcon
      have hcon':=not_lt.mp hcon
      have h1:r ^ 2 ≤ (14 / 10*(a*c)) ^ 2:=by gcongr
      have h2:(14 / 10*(a*c)) ^ 2=196 / 100*((m:ℝ)*Q):=by
        rw [mul_pow,hac]; norm_num
      have hmQ:0 < (m:ℝ)*Q:=by positivity
      rw [hr2,h2] at h1
      nlinarith
    have hpi:(3:ℝ) < Real.pi:=Real.pi_gt_three
    have hden:a*c*m*Q=(a*c) ^ 3:=by
      have:a*c*m*Q=(a*c)*(m*Q):=by ring
      rw [this,← hac]; ring
    rw [hden,hr3]
    have h0:0 < a*c:=by positivity
    rw [show ((a*c) ^ 3)⁻¹*(2*(a*c) ^ 2*r*(Real.pi*4 / 3)) =
      (8*(r*Real.pi)) / (3*(a*c)) by field_simp; ring]
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hcount:Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))).toAddSubgroup:=by
    change Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3))))
    infer_instance
  obtain ⟨x,hx0,hxs⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure fund h_symm h_conv hvol
  have hxmem:=x.2
  have hint:=((Pi.basisFun ℝ (Fin 3)).mem_span_iff_repr_mem ℤ (x:Fin 3 → ℝ)).mp hxmem
  obtain ⟨n0,hn0⟩:=hint 0
  obtain ⟨n1,hn1⟩:=hint 1
  obtain ⟨n2,hn2⟩:=hint 2
  rw [Pi.basisFun_repr] at hn0 hn1 hn2
  simp only [algebraMap_int_eq,eq_intCast] at hn0 hn1 hn2
  refine ⟨n0,n1,n2,?_,?_⟩
  · rintro ⟨h0,h1,h2⟩
    apply hx0
    apply Subtype.ext
    funext i
    fin_cases i
    · simp [← hn0,h0]
    · simp [← hn1,h1]
    · simp [← hn2,h2]
  · have hnorm : ‖g (f (x:Fin 3 → ℝ))‖ < r:=by
      simpa [s,B] using hxs
    have hsq : ‖g (f (x:Fin 3 → ℝ))‖ ^ 2 < r ^ 2:=by
      gcongr
    rw [EuclideanSpace.real_norm_sq_eq,hr2,Fin.sum_univ_three] at hsq
    have e0:(g (f (x:Fin 3 → ℝ))) 0=a*Q*n0+a*b*n1+a*m*n2:=by
      simp [g,f,M,dotProduct,Fin.sum_univ_three,hn0,hn1,hn2]
    have e1:(g (f (x:Fin 3 → ℝ))) 1=Q*n0+b*n1:=by
      simp [g,f,M,dotProduct,Fin.sum_univ_three,hn0,hn1]
    have e2:(g (f (x:Fin 3 → ℝ))) 2=c*n1:=by
      simp [g,f,M,dotProduct,Fin.sum_univ_three,hn1]
    rw [e0,e1,e2] at hsq
    have key:((Q:ℝ)*(Q*n0+b*n1+m*n2) ^ 2+(Q*n0+b*n1) ^ 2+m*n1 ^ 2) <
        2*m*Q:=by
      have:(a*Q*n0+a*b*n1+a*m*n2) ^ 2+(Q*n0+b*n1) ^ 2+(c*n1) ^ 2 =
          (Q:ℝ)*(Q*n0+b*n1+m*n2) ^ 2+(Q*n0+b*n1) ^ 2+m*n1 ^ 2:=by
        rw [← ha2,← hc2]; ring
      rw [← this]; exact hsq
    exact_mod_cast key
/-- The heart of the three-square theorem: from the auxiliary data `Q, b, h` to a
representation of the squarefree number `m`. -/
lemma three_squares_core (m Q:ℕ) (b h:ℤ) (hm0:0 < m) (hQ0:0 < Q) (hm:Squarefree m)
    (hQm:m ∣ Q+1) (hQ:∀ p:ℕ,p.Prime → p % 4=3 → ¬ p ∣ Q)
    (hb:(Q:ℤ)*h=b ^ 2+m):(∃ x y z:ℕ,x ^ 2+y ^ 2+z ^ 2=m):=by
  obtain ⟨x,y,z,hne,hlt⟩:=mink m Q b hm0 hQ0
  have hQz:(0:ℤ) < Q:=by exact_mod_cast hQ0
  have hmz:(0:ℤ) < m:=by exact_mod_cast hm0
  obtain ⟨e,he⟩:∃ e:ℤ,e=Q*x+b*y:=⟨_,rfl⟩
  obtain ⟨R,hR⟩:∃ R:ℤ,R=e+m*z:=⟨_,rfl⟩
  obtain ⟨Gi,hGi⟩:∃ Gi:ℤ,Gi=Q*x ^ 2+2*b*x*y+h*y ^ 2:=⟨_,rfl⟩
  have hlt':(Q:ℤ)*R ^ 2+e ^ 2+m*y ^ 2 < 2*m*Q:=by
    rw [hR,he]; exact hlt
  have hQG:(Q:ℤ)*Gi=e ^ 2+m*y ^ 2:=by
    rw [hGi,he]; linear_combination y ^ 2*hb
  have hG0:0 ≤ Gi:=by
    by_contra hneg
    have h1:(Q:ℤ)*Gi < 0:=mul_neg_of_pos_of_neg hQz (lt_of_not_ge hneg)
    have h2:0 ≤ e ^ 2+(m:ℤ)*y ^ 2:=by positivity
    linarith
  have hF2:R ^ 2+Gi < 2*m:=by
    by_contra hcon
    have h1:(Q:ℤ)*(2*m) ≤ Q*(R ^ 2+Gi) :=
      mul_le_mul_of_nonneg_left (not_lt.mp hcon) hQz.le
    nlinarith
  have hFpos:0 < R ^ 2+Gi:=by
    by_contra hcon
    have hR2:R ^ 2=0:=by nlinarith [sq_nonneg R]
    have hGi0:Gi=0:=by nlinarith [sq_nonneg R]
    have hR0:R=0:=by simpa using hR2
    have hsum:e ^ 2+(m:ℤ)*y ^ 2=0:=by rw [← hQG,hGi0]; ring
    have hy0:y=0:=by
      by_contra hy
      have h1:0 < y ^ 2:=by positivity
      have h2:0 < (m:ℤ)*y ^ 2:=mul_pos hmz h1
      nlinarith [sq_nonneg e]
    have he0:e=0:=by
      rw [hy0] at hsum
      have:e ^ 2=0:=by linarith
      simpa using this
    have hx0:x=0:=by
      rw [he0,hy0] at he
      have h1:(Q:ℤ)*x=0:=by linarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hQz.ne'
      · exact h2
    have hz0:z=0:=by
      rw [hR0,he0] at hR
      have h1:(m:ℤ)*z=0:=by linarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hmz.ne'
      · exact h2
    exact hne ⟨hx0,hy0,hz0⟩
  obtain ⟨k,hk⟩:=hQm
  have hk':(Q:ℤ)+1=m*k:=by exact_mod_cast hk
  have hmF:(m:ℤ) ∣ R ^ 2+Gi:=by
    have h1:(m:ℤ) ∣ Q*(R ^ 2+Gi):=by
      refine ⟨k*e ^ 2+2*Q*e*z+Q*m*z ^ 2+y ^ 2,?_⟩
      rw [hR]
      linear_combination hQG+e ^ 2*hk'
    have hcop:IsCoprime (m:ℤ) (Q:ℤ):=⟨k,-1,by linear_combination -hk'⟩
    exact hcop.dvd_of_dvd_mul_left h1
  have hFm:R ^ 2+Gi=m:=by
    obtain ⟨t,ht⟩:=hmF
    have ht0:0 < t:=by
      by_contra hcon
      have:(m:ℤ)*t ≤ 0:=mul_nonpos_of_nonneg_of_nonpos hmz.le (not_lt.mp hcon)
      linarith
    have ht2:t < 2:=by
      by_contra hcon
      have:(m:ℤ)*2 ≤ m*t:=mul_le_mul_of_nonneg_left (not_lt.mp hcon) hmz.le
      linarith
    have ht1:t=1:=by omega
    rw [ht,ht1,mul_one]
  obtain ⟨G,hG⟩:∃ G:ℕ,(G:ℤ)=Gi:=⟨Gi.toNat,Int.toNat_of_nonneg hG0⟩
  obtain ⟨u,w,huw⟩:=form_is_two_squares m Q hQ0 hm ⟨k,hk⟩ hQ G R e y
    (by rw [hG]; exact hFm.symm) (by rw [hG]; exact hQG) ⟨z,by rw [hR]; ring⟩
  refine ⟨R.natAbs,u,w,?_⟩
  have hcast:((R.natAbs ^ 2+u ^ 2+w ^ 2:ℕ):ℤ)=(m:ℤ):=by
    have hG':(G:ℤ)=(u:ℤ) ^ 2+(w:ℤ) ^ 2:=by exact_mod_cast huw
    push_cast
    rw [sq_abs]
    linarith
  exact_mod_cast hcast
/-- A square root of `-m` modulo `q` gives an integer `b` with `q ∣ b ^ 2+m`. -/
lemma exists_sq_add_dvd (q:ℕ) (m:ℤ) (hsq:IsSquare ((-m:ℤ):ZMod q)) :
    ∃ b:ℤ,(q:ℤ) ∣ b ^ 2+m:=by
  obtain ⟨r,hr⟩:=hsq
  obtain ⟨b,rfl⟩:=ZMod.intCast_surjective r
  refine ⟨b,?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at hr ⊢
  linear_combination -hr
/-- If `m ∣ a+1` then the Jacobi symbols of `a` and `-1` over `m` agree. -/
lemma jacobi_eq_neg_one (a:ℤ) (m:ℕ) (hdvd:(m:ℤ) ∣ a+1) :
    jacobiSym a m=jacobiSym (-1) m:=by
  apply jacobiSym.mod_left'
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
  apply Int.emod_eq_zero_of_dvd
  have:a - -1=a+1:=by ring
  rw [this]; exact hdvd
/-- Case `m ≡ 1 (mod 4)`. -/
lemma exists_aux_one (m:ℕ) (hm4:m % 4=1) :
    ∃ (Q:ℕ) (b h:ℤ),0 < Q∧m ∣ Q+1∧(∀ p:ℕ,p.Prime → p % 4=3 → ¬ p ∣ Q) ∧
      (Q:ℤ)*h=b ^ 2+m:=by
  obtain ⟨j,rfl⟩:∃ j,m=4*j+1:=⟨m / 4,by omega⟩
  have hcop:IsCoprime (8*(j:ℤ)+1) ((4*(4*j+1):ℕ):ℤ) :=
    ⟨-(8*j+3),4*j+1,by push_cast; ring⟩
  obtain ⟨q,-,hq,hqc⟩:=Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  obtain ⟨t,ht⟩:=Int.modEq_iff_dvd.mp hqc
  push_cast at ht
  obtain ⟨T,hT⟩:∃ T:ℤ,T=(4*j+1)*t:=⟨_,rfl⟩
  have hq4:q % 4=1:=by
    have:(q:ℤ)=8*j+1 - 4*T:=by rw [hT]; linear_combination -ht
    omega
  have hdvd:((4*j+1:ℕ):ℤ) ∣ (q:ℤ)+1 :=
    ⟨2 - 4*t,by push_cast; linear_combination -ht⟩
  have:Fact q.Prime:=⟨hq⟩
  have hqodd:Odd q:=Nat.odd_iff.mpr (by omega)
  have hmodd:Odd (4*j+1):=Nat.odd_iff.mpr (by omega)
  have hJ:jacobiSym (-((4*j+1:ℕ):ℤ)) q=1:=by
    have h1 : -((4*j+1:ℕ):ℤ)=(-1)*((4*j+1:ℕ):ℤ):=by ring
    rw [h1,jacobiSym.mul_left,jacobiSym.at_neg_one hqodd,ZMod.χ₄_nat_one_mod_four hq4,
      jacobiSym.quadratic_reciprocity_one_mod_four' hmodd hq4,
      jacobi_eq_neg_one _ _ hdvd,jacobiSym.at_neg_one hmodd,
      ZMod.χ₄_nat_one_mod_four (by omega)]
    norm_num
  obtain ⟨b,h,hbh⟩:=exists_sq_add_dvd q _ (ZMod.isSquare_of_jacobiSym_eq_one hJ)
  refine ⟨q,b,h,hq.pos,?_,?_,by rw [hbh]⟩
  · have:((4*j+1:ℕ):ℤ) ∣ ((q+1:ℕ):ℤ):=by push_cast; push_cast at hdvd; exact hdvd
    exact_mod_cast this
  · intro p hp hp4 hpq
    have:=(Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
    omega
/-- Case `m ≡ 2 (mod 4)`. -/
lemma exists_aux_two (m:ℕ) (hm4:m % 4=2) :
    ∃ (Q:ℕ) (b h:ℤ),0 < Q∧m ∣ Q+1∧(∀ p:ℕ,p.Prime → p % 4=3 → ¬ p ∣ Q) ∧
      (Q:ℤ)*h=b ^ 2+m:=by
  obtain ⟨j,rfl⟩:∃ j,m=4*j+2:=⟨m / 4,by omega⟩
  have hcop:IsCoprime (4*(j:ℤ)+1) ((4*(4*j+2):ℕ):ℤ) :=
    ⟨4*j+1,-j,by push_cast; ring⟩
  obtain ⟨q,-,hq,hqc⟩:=Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  obtain ⟨t,ht⟩:=Int.modEq_iff_dvd.mp hqc
  push_cast at ht
  obtain ⟨T,hT⟩:∃ T:ℤ,T=(2*j+1)*t:=⟨_,rfl⟩
  have hqT:(q:ℤ)=4*j+1 - 8*T:=by rw [hT]; linear_combination -ht
  have hq4:q % 4=1:=by omega
  have hdvd:((4*j+2:ℕ):ℤ) ∣ (q:ℤ)+1 :=
    ⟨1 - 4*t,by push_cast; linear_combination -ht⟩
  have hdvd1:((2*j+1:ℕ):ℤ) ∣ (q:ℤ)+1 :=
    ⟨2*(1 - 4*t),by push_cast; linear_combination -ht⟩
  have:Fact q.Prime:=⟨hq⟩
  have hqodd:Odd q:=Nat.odd_iff.mpr (by omega)
  have hm1odd:Odd (2*j+1):=Nat.odd_iff.mpr (by omega)
  have hJ:jacobiSym (-((4*j+2:ℕ):ℤ)) q=1:=by
    have h1 : -((4*j+2:ℕ):ℤ)=(-1)*(2*((2*j+1:ℕ):ℤ)):=by push_cast; ring
    rw [h1,jacobiSym.mul_left,jacobiSym.mul_left,jacobiSym.at_neg_one hqodd,
      ZMod.χ₄_nat_one_mod_four hq4,jacobiSym.at_two hqodd,
      jacobiSym.quadratic_reciprocity_one_mod_four' hm1odd hq4,
      jacobi_eq_neg_one _ _ hdvd1,jacobiSym.at_neg_one hm1odd,
      ZMod.χ₈_nat_eq_if_mod_eight,ZMod.χ₄_nat_eq_if_mod_four]
    have hj:j % 2=0∨j % 2=1:=by omega
    rcases hj with hj | hj
    · have e1:q % 8=1:=by omega
      have e2:(2*j+1) % 4=1:=by omega
      have e3:q % 2=1:=by omega
      have e4:(2*j+1) % 2=1:=by omega
      simp [e1,e2,e3,e4]
    · have e1:q % 8=5:=by omega
      have e2:(2*j+1) % 4=3:=by omega
      have e3:q % 2=1:=by omega
      have e4:(2*j+1) % 2=1:=by omega
      simp [e1,e2,e3,e4]
  obtain ⟨b,h,hbh⟩:=exists_sq_add_dvd q _ (ZMod.isSquare_of_jacobiSym_eq_one hJ)
  refine ⟨q,b,h,hq.pos,?_,?_,by rw [hbh]⟩
  · have:((4*j+2:ℕ):ℤ) ∣ ((q+1:ℕ):ℤ):=by push_cast; push_cast at hdvd; exact hdvd
    exact_mod_cast this
  · intro p hp hp4 hpq
    have:=(Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
    omega
/-- Case `m ≡ 3 (mod 8)`. -/
lemma exists_aux_three (m:ℕ) (hm8:m % 8=3) :
    ∃ (Q:ℕ) (b h:ℤ),0 < Q∧m ∣ Q+1∧(∀ p:ℕ,p.Prime → p % 4=3 → ¬ p ∣ Q) ∧
      (Q:ℤ)*h=b ^ 2+m:=by
  obtain ⟨j,rfl⟩:∃ j,m=8*j+3:=⟨m / 8,by omega⟩
  have hcop:IsCoprime (4*(j:ℤ)+1) ((4*(8*j+3):ℕ):ℤ) :=
    ⟨8*j+1,-j,by push_cast; ring⟩
  obtain ⟨q,-,hq,hqc⟩:=Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  obtain ⟨t,ht⟩:=Int.modEq_iff_dvd.mp hqc
  push_cast at ht
  obtain ⟨T,hT⟩:∃ T:ℤ,T=(8*j+3)*t:=⟨_,rfl⟩
  have hqT:(q:ℤ)=4*j+1 - 4*T:=by rw [hT]; linear_combination -ht
  have hq4:q % 4=1:=by omega
  have hdvd:((8*j+3:ℕ):ℤ) ∣ 2*(q:ℤ)+1 :=
    ⟨1 - 8*t,by push_cast; linear_combination -2*ht⟩
  have:Fact q.Prime:=⟨hq⟩
  have hqodd:Odd q:=Nat.odd_iff.mpr (by omega)
  have hmodd:Odd (8*j+3):=Nat.odd_iff.mpr (by omega)
  have hJq:jacobiSym (q:ℤ) (8*j+3)=1:=by
    have h2:jacobiSym (2*(q:ℤ)) (8*j+3)=jacobiSym (-1) (8*j+3) :=
      jacobi_eq_neg_one _ _ hdvd
    rw [jacobiSym.mul_left,jacobiSym.at_two hmodd,jacobiSym.at_neg_one hmodd,
      ZMod.χ₈_nat_eq_if_mod_eight,ZMod.χ₄_nat_eq_if_mod_four] at h2
    have e1:(8*j+3) % 8=3:=by omega
    have e2:(8*j+3) % 4=3:=by omega
    have e3:(8*j+3) % 2=1:=by omega
    simp [e1,e2,e3] at h2
    linarith
  have hJ:jacobiSym (-((8*j+3:ℕ):ℤ)) q=1:=by
    have h1 : -((8*j+3:ℕ):ℤ)=(-1)*((8*j+3:ℕ):ℤ):=by ring
    rw [h1,jacobiSym.mul_left,jacobiSym.at_neg_one hqodd,ZMod.χ₄_nat_one_mod_four hq4,
      jacobiSym.quadratic_reciprocity_one_mod_four' hmodd hq4,hJq]
    norm_num
  obtain ⟨b0,hb0⟩:=exists_sq_add_dvd q _ (ZMod.isSquare_of_jacobiSym_eq_one hJ)
  -- make `b` odd
  obtain ⟨b,hbodd,hb⟩:∃ b:ℤ,b % 2=1∧(q:ℤ) ∣ b ^ 2+((8*j+3:ℕ):ℤ):=by
    by_cases hpar:b0 % 2=1
    · exact ⟨b0,hpar,hb0⟩
    · refine ⟨b0+q,by omega,?_⟩
      obtain ⟨c,hc⟩:=hb0
      exact ⟨c+2*b0+q,by linear_combination hc⟩
  have h2dvd:(2:ℤ) ∣ b ^ 2+((8*j+3:ℕ):ℤ):=by
    obtain ⟨k,hk⟩:∃ k,b=2*k+1:=⟨b / 2,by omega⟩
    exact ⟨2*k ^ 2+2*k+4*j+2,by rw [hk]; push_cast; ring⟩
  have hcop2:IsCoprime (2:ℤ) (q:ℤ):=by
    obtain ⟨s,hs⟩:∃ s:ℤ,(q:ℤ)=2*s+1:=⟨(q:ℤ) / 2,by omega⟩
    exact ⟨-s,1,by rw [hs]; ring⟩
  obtain ⟨h,hh⟩:=hcop2.mul_dvd h2dvd hb
  refine ⟨2*q,b,h,by have:=hq.pos; omega,?_,?_,by push_cast at hh ⊢; linarith⟩
  · have:((8*j+3:ℕ):ℤ) ∣ ((2*q+1:ℕ):ℤ):=by
      push_cast; push_cast at hdvd; exact hdvd
    exact_mod_cast this
  · intro p hp hp4 hpq
    rcases (Nat.Prime.dvd_mul hp).mp hpq with h2 | h2
    · have:=(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
      omega
    · have:=(Nat.prime_dvd_prime_iff_eq hp hq).mp h2
      omega
/-- **Legendre's three-square theorem** for squarefree numbers. -/
theorem three_squares_squarefree (m:ℕ) (hm:Squarefree m)
    (h8:m % 8=1∨m % 8=2∨m % 8=3∨m % 8=5∨m % 8=6):(∃ x y z:ℕ,x ^ 2+y ^ 2+z ^ 2=m):=by
  have hm0:0 < m:=by omega
  have hcases:m % 4=1∨m % 4=2∨m % 8=3:=by omega
  rcases hcases with h | h | h
  · obtain ⟨Q,b,c,hQ0,hQm,hQ,hb⟩:=exists_aux_one m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb
  · obtain ⟨Q,b,c,hQ0,hQm,hQ,hb⟩:=exists_aux_two m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb
  · obtain ⟨Q,b,c,hQ0,hQm,hQ,hb⟩:=exists_aux_three m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb
/-- Full sufficiency of Legendre's three-square theorem for all `n:ℕ`. -/
theorem legendre_three_squares :
    ∀ n:ℕ,(∀ a b:ℕ,n ≠ 4 ^ a*(8*b+7)) → (∃ x y z:ℕ,x ^ 2+y ^ 2+z ^ 2=n):=by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hne
    rcases n.eq_zero_or_pos with rfl | hpos
    · exact ⟨0,0,0,by norm_num⟩
    by_cases h4:4 ∣ n
    · obtain ⟨m,rfl⟩:=h4
      have hm_lt:m < 4*m:=by omega
      have hm_ne:∀ a b:ℕ,m ≠ 4 ^ a*(8*b+7):=by
        intro a b hm
        apply hne (a+1) b
        rw [hm,pow_succ]
        ring
      obtain ⟨x,y,z,hxyz⟩:=ih m hm_lt hm_ne
      exact ⟨2*x,2*y,2*z,by linarith [hxyz]⟩
    · have hmod8:n % 8=1∨n % 8=2∨n % 8=3∨n % 8=5∨n % 8=6:=by
        have hnot4:n % 4 ≠ 0:=fun h0 => h4 (Nat.dvd_of_mod_eq_zero h0)
        have hnot7:n % 8 ≠ 7:=by
          intro h7
          apply hne 0 (n / 8)
          simp only [pow_zero,one_mul]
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
lemma sq_three (a:ℤ): a%3=0∧a^2%3=0∨a%3≠0∧a^2%3=1:= by
  rw [sq,Int.mul_emod a a 3]
  have m:= Int.emod_nonneg a (show (3:ℤ)≠0 by decide)
  have k:= Int.emod_lt_of_pos a (show (0:ℤ)<3 by decide)
  interval_cases a%3 <;> decide
end PowerEight
namespace PowerEight
def Three:= ∀ n:ℕ,(∀ i j:ℕ,n ≠ 4 ^ i*(8*j+7)) →
  (∃ x y z:ℕ,x ^ 2+y ^ 2+z ^ 2=n)
namespace Eleven
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/292104
-- Adapted the odd prime diagonal lemma from the proof of A282091.
theorem iPrime {p:ℕ} (hp: p.Prime): Prime (p:ℤ) :=
  Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
def diag (a b c d:ℤ):= a^2+b^2-c^2-d^2
theorem qpick {p:ℕ} (hp: p.Prime) (ho: p ≠ 2) :
    ∃ a b c d:ℤ,a^2+b^2+c^2+d^2=p∧¬ (p:ℤ) ∣ diag a b c d:= by
  obtain ⟨a,b,c,d,h1⟩:= Nat.sum_four_squares p
  have h0: ∃ a b c d:ℤ,a^2+b^2+c^2+d^2=p :=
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
    rw [show 2*(2*w^2)=(w^2+x^2+y^2+z^2)+(w^2+x^2-y^2-z^2)+(w^2+y^2-x^2-z^2)+(w^2+z^2-x^2-y^2) by ring]
    exact dvd_add (dvd_add (dvd_add hi e1) e2) e3
  have hx: (p:ℤ)^2 ∣ x^2:= by
    apply div
    rw [show 2*(2*x^2)=(w^2+x^2+y^2+z^2)+(w^2+x^2-y^2-z^2)-(w^2+y^2-x^2-z^2)-(w^2+z^2-x^2-y^2) by ring]
    exact dvd_sub (dvd_sub (dvd_add hi e1) e2) e3
  have hy: (p:ℤ)^2 ∣ y^2:= by
    apply div
    rw [show 2*(2*y^2)=(w^2+x^2+y^2+z^2)-(w^2+x^2-y^2-z^2)+(w^2+y^2-x^2-z^2)-(w^2+z^2-x^2-y^2) by ring]
    exact dvd_sub (dvd_add (dvd_sub hi e1) e2) e3
  have hz: (p:ℤ)^2 ∣ z^2:= by
    apply div
    rw [show 2*(2*z^2)=(w^2+x^2+y^2+z^2)-(w^2+x^2-y^2-z^2)-(w^2+y^2-x^2-z^2)+(w^2+z^2-x^2-y^2) by ring]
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
def comp (R S: Mat): Mat:= ⟨lin R.a S,lin R.b S,lin R.c S⟩
def N (v: Vec):= dot v v
def Dvd (p:ℤ) (v: Vec):= p ∣ v.x∧p ∣ v.y∧p ∣ v.z
instance (p:ℤ) (v: Vec): Decidable (Dvd p v):= by unfold Dvd; infer_instance
def Along (p:ℤ) (v z: Vec):= ∃ k:ℤ,Dvd p (sub v (sm k z))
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
lemma mul_witness {p:ℤ} {v: Vec} (h: Dvd p v): ∃ w,v=sm p w:= by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩:= h
  exact ⟨⟨x,y,z⟩,by cases v;simp only [sm,Vec.mk.injEq];exact ⟨hx,hy,hz⟩⟩
end Bound
end Fan
namespace Fan.Lane
def Clean (v: Vec): Prop:= ∀ p:ℕ,p.Prime → ¬Dvd p v
lemma no_large {x:ℤ} {v: Vec} (c: Clean v)
    (hx: x ∣ v.x) (hy: x ∣ v.y) (hz: x ∣ v.z): x^2 ≤ 1:= by
  by_cases g: x.natAbs=1
  · have h: x=1∨x= -1:= by omega
    rcases h with rfl|rfl <;> decide
  obtain ⟨p,hp,h⟩:= Nat.exists_prime_and_dvd g
  have d: (p:ℤ) ∣ x:= by
    rw [← Int.natAbs_dvd_natAbs]
    simpa using h
  exact (c p hp ⟨d.trans hx,d.trans hy,d.trans hz⟩).elim
end Fan.Lane
namespace Fan.Lane
lemma clean_move {p:ℕ} {S R: Mat} (hp: p.Prime)
    (he: ∀ w,act S (act R w)=sm ((p:ℤ)^2) w)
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
    ∃ w,Clean w∧N w=N v∧¬(p:ℤ) ∣ w.x:= by
  by_cases h: (p:ℤ) ∣ v.x
  · by_cases g: (p:ℤ) ∣ v.y
    · exact ⟨⟨v.z,v.x,v.y⟩,fun q hq e => hv q hq ⟨e.2.1,e.2.2,e.1⟩,
        by simp only [N,dot];ring,fun i => hv p hp ⟨h,g,i⟩⟩
    exact ⟨⟨v.y,v.z,v.x⟩,fun q hq e => hv q hq ⟨e.2.2,e.1,e.2.1⟩,
      by simp only [N,dot];ring,g⟩
  exact ⟨v,hv,rfl,h⟩
theorem raise_prime {p:ℕ} (hp: p.Prime) (ho: p ≠ 2) {v: Vec} (hv: Clean v) :
    ∃ w,Clean w∧N w=(p:ℤ)^2*N v:= by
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
theorem primitive (three: Three) {n:ℕ} (hn: n%4=1∨n%4=2∨n%8=3) :
    ∃ v,Clean v∧N v=(n:ℤ):= by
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
      have t: p%4=1∨p%4=3:= by omega
      rcases t with t|t <;> rw [t] <;> decide
    have s: n%4=m%4:= by rw [eq,Nat.mul_mod,b2,one_mul,Nat.mod_mod]
    have t: p^2%8=1:= by
      rw [sq,Nat.mul_mod]
      rcases (by omega: p%8=1∨p%8=3∨p%8=5∨p%8=7) with h|h|h|h <;> rw [h] <;> decide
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
lemma act_comp (R S:Mat) (v:Vec):act (comp R S) v=act R (act S v):=by
  simp only [act,comp,Beam.dlin]
lemma act_sub (R:Mat) (v w:Vec):act R (sub v w)=sub (act R v) (act R w):=by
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
abbrev Coordinates:=EuclideanSpace ℝ (Fin 4)
/-- The rank-four Minkowski bound needed for quaternion lattices of index p². -/
abbrev exists_short_vector (p:ℕ) (hp:0 < p)
    (L:Submodule ℤ Coordinates) [DiscreteTopology L] [IsZLattice ℝ L]
    (hc:ZLattice.covolume L=(p:ℝ) ^ 2) :
    ∃ v:L,v ≠ 0 ∧ ‖(v:Coordinates)‖ ^ 2 < 2*(p:ℝ):=by
  let b:=Free.chooseBasis ℤ L
  let F:=ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)
  have hfund:=ZLattice.isAddFundamentalDomain b (volume:Measure Coordinates)
  change IsAddFundamentalDomain L F volume at hfund
  have hFfinite:volume F ≠ ⊤ :=
    (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne
  have hF:volume F=ENNReal.ofReal ((p:ℝ) ^ 2):=by
    rw [← hc,ZLattice.covolume_eq_measure_fundamentalDomain L volume hfund,
      measureReal_def,ENNReal.ofReal_toReal hFfinite]
  let r:=Real.sqrt (2*(p:ℝ))
  let B:=Metric.ball (0:Coordinates) r
  have hpr:0 < (p:ℝ):=by exact_mod_cast hp
  have hr:0 ≤ r:=Real.sqrt_nonneg _
  have hrsq:r ^ 2=2*(p:ℝ):=Real.sq_sqrt (by positivity)
  have hvol:volume F*2 ^ finrank ℝ Coordinates < volume B:=by
    have hf:finrank ℝ Coordinates=4:=by simp [Coordinates]
    have hball:=InnerProductSpace.volume_ball_of_dim_even (k:=2) (by omega :
      finrank ℝ Coordinates=2*2) (0:Coordinates) r
    change volume B=_ at hball
    rw [hF,hball,hf,← ENNReal.ofReal_pow hr]
    have h16:(2:ℝ≥0∞) ^ 4=ENNReal.ofReal 16:=by norm_num
    rw [h16,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2
    have hpi:8 < Real.pi ^ 2:=by nlinarith [Real.pi_gt_three]
    have hnum:=mul_lt_mul_of_pos_right hpi (sq_pos_of_pos hpr)
    rw [show r ^ 4=(r ^ 2) ^ 2 by ring,hrsq]
    norm_num
    nlinarith
  have hsymm:∀ x ∈ B,-x ∈ B:=by
    intro x hx
    simpa [B,Metric.mem_ball,dist_zero_right] using hx
  have:Countable ↥L.toAddSubgroup:=by
    change Countable ↥L
    exact b.repr.injective.countable
  obtain ⟨v,hv,hnorm⟩:=exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (L:=L.toAddSubgroup) hfund hsymm (convex_ball _ _) hvol
  have hnorm' : ‖(v:Coordinates)‖ < r:=by
    simpa only [B,Metric.mem_ball,dist_zero_right] using hnorm
  refine ⟨v,hv,?_⟩
  rw [← hrsq]
  exact pow_lt_pow_left₀ hnorm' (norm_nonneg _) (by decide)
/-- If squared norms in the lattice are integral multiples of p, the short
vector has squared norm exactly p. -/
abbrev exists_vector_of_squared_norm (p:ℕ) (hp:0 < p)
    (L:Submodule ℤ Coordinates) [DiscreteTopology L] [IsZLattice ℝ L]
    (hc:ZLattice.covolume L=(p:ℝ) ^ 2)
    (hdiv:∀ v:L,∃ k:ℤ,‖(v:Coordinates)‖ ^ 2=(p:ℝ)*(k:ℝ)) :
    ∃ v:L,‖(v:Coordinates)‖ ^ 2=(p:ℝ):=by
  obtain ⟨v,hv,hlt⟩:=exists_short_vector p hp L hc
  obtain ⟨k,hk⟩:=hdiv v
  have hp':(0:ℝ) < p:=by exact_mod_cast hp
  have hv':(v:Coordinates) ≠ 0:=fun h => hv (Subtype.ext h)
  have hpos:0 < ‖(v:Coordinates)‖ ^ 2:=sq_pos_of_pos (norm_pos_iff.mpr hv')
  rw [hk] at hpos hlt
  have hkpos:(0:ℝ) < (k:ℝ):=pos_of_mul_pos_right hpos hp'.le
  have hklt:(k:ℝ) < 2:=by
    rw [mul_comm (2:ℝ)] at hlt
    exact (mul_lt_mul_iff_right₀ hp').mp hlt
  have hk0:(0:ℤ) < k:=by exact_mod_cast hkpos
  have hk2:k < (2:ℤ):=by exact_mod_cast hklt
  have hki:k=1:=by omega
  exact ⟨v,by simpa [hki] using hk⟩
end A004432ShortVectors
open Module Matrix MeasureTheory
namespace A004432Congruence
/-- Rows generate all integer vectors with first two coordinates congruent
to A s + B t and B s - A t for the last two coordinates s,t. -/
private def generators (p A B:ℝ):Matrix (Fin 4) (Fin 4) ℝ :=
  !![p,0,0,0; 0,p,0,0; A,B,1,0; B,-A,0,1]
private abbrev det_generators (p A B:ℝ) :
    (generators p A B).det=p ^ 2:=by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [Fin.prod_univ_four,generators,pow_two]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim ((by decide:¬ _ ) hij)
/-- A norm-p integral quaternion in the two prescribed congruence planes.
The scalar and final coordinates are determined modulo p by the middle two. -/
abbrev exists_norm_lift (p:ℕ) (hp:0 < p) (A B:ℤ)
    (hab:(A:ZMod p)^2+(B:ZMod p)^2+1=0) :
    ∃ r s t u:ℤ,r^2+s^2+t^2+u^2=(p:ℤ) ∧
      (r:ZMod p)=(A:ZMod p)*s+(B:ZMod p)*t ∧
      (u:ZMod p)=(B:ZMod p)*s - (A:ZMod p)*t:=by
  classical
  let M:=generators (p:ℝ) (A:ℝ) (B:ℝ)
  have hd:M.det=(p:ℝ)^2:=det_generators _ _ _
  have hne:M.det ≠ 0:=by rw [hd]; positivity
  let b:=basisOfPiSpaceOfLinearIndependent (Matrix.linearIndependent_rows_of_det_ne_zero hne)
  have hb : ⇑b=M.row:=coe_basisOfPiSpaceOfLinearIndependent _
  let L:=Submodule.span ℤ (Set.range b)
  let e:=PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin 4 => ℝ)
  let LE:=ZLattice.comap ℝ L e.toLinearMap
  have hcov:ZLattice.covolume LE=(p:ℝ)^2:=by
    trans ZLattice.covolume L volume
    · exact ZLattice.covolume_comap L volume volume (e:=e) (PiLp.volume_preserving_ofLp _)
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume (ZSpan.isAddFundamentalDomain b volume),
      ZSpan.volume_real_fundamentalDomain,hb]
    change |M.det| = _
    simp [hd]
  have integerCoords (v:LE):∃ r s t u:ℤ,
      (v:A004432ShortVectors.Coordinates) 0=(r:ℝ) ∧
      (v:A004432ShortVectors.Coordinates) 1=(u:ℝ) ∧
      (v:A004432ShortVectors.Coordinates) 2=(s:ℝ) ∧
      (v:A004432ShortVectors.Coordinates) 3=(t:ℝ) ∧
      (r:ZMod p)=(A:ZMod p)*s+(B:ZMod p)*t ∧
      (u:ZMod p)=(B:ZMod p)*s - (A:ZMod p)*t:=by
    have hmem:e v.val ∈ Submodule.span ℤ (Set.range b):=v.property
    obtain ⟨c,hc⟩:=(Submodule.mem_span_range_iff_exists_fun ℤ).mp hmem
    rw [hb] at hc
    have hcoords (i:Fin 4):=congrFun hc i
    refine ⟨p*c 0+A*c 2+B*c 3,c 2,c 3,p*c 1+B*c 2 - A*c 3,
      ?_,?_,?_,?_,?_,?_⟩
    · have h:=hcoords 0
      simp [Fin.sum_univ_four,M,generators,Matrix.row,e] at h
      push_cast
      linarith
    · have h:=hcoords 1
      simp [Fin.sum_univ_four,M,generators,Matrix.row,e] at h
      push_cast
      linarith
    · have h:=hcoords 2
      simpa [Fin.sum_univ_four,M,generators,Matrix.row,e] using h.symm
    · have h:=hcoords 3
      simpa [Fin.sum_univ_four,M,generators,Matrix.row,e] using h.symm
    · simp
    · simp
  have normCoords (v:LE) (r s t u:ℤ)
      (hr:(v:A004432ShortVectors.Coordinates) 0=(r:ℝ))
      (hu:(v:A004432ShortVectors.Coordinates) 1=(u:ℝ))
      (hs:(v:A004432ShortVectors.Coordinates) 2=(s:ℝ))
      (ht:(v:A004432ShortVectors.Coordinates) 3=(t:ℝ)) :
      ‖(v:A004432ShortVectors.Coordinates)‖^2 =
        ((r^2+s^2+t^2+u^2:ℤ):ℝ):=by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_four,hr,hu,hs,ht]
    push_cast
    ring
  have hdiv (v:LE):∃ k:ℤ,‖(v:A004432ShortVectors.Coordinates)‖^2 =
      (p:ℝ)*(k:ℝ):=by
    obtain ⟨r,s,t,u,hr,hu,hs,ht,h₁,h₂⟩:=integerCoords v
    have hz:((r^2+s^2+t^2+u^2:ℤ):ZMod p)=0:=by
      push_cast
      rw [h₁,h₂]
      linear_combination ((s:ZMod p)^2+(t:ZMod p)^2)*hab
    obtain ⟨k,hk⟩:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    refine ⟨k,(normCoords v r s t u hr hu hs ht).trans ?_⟩
    exact_mod_cast hk
  obtain ⟨v,hv⟩:=A004432ShortVectors.exists_vector_of_squared_norm p hp LE hcov hdiv
  obtain ⟨r,s,t,u,hr,hu,hs,ht,h₁,h₂⟩:=integerCoords v
  refine ⟨r,s,t,u,?_,h₁,h₂⟩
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
def cq (q:ℕ):ℕ:=q / 4
abbrev OK (c:ℕ):Type:=QuadraticAlgebra ℤ (-(c:ℤ)) 0
abbrev Fp2 (c p:ℕ):Type:=QuadraticAlgebra (ZMod p) (-(c:ZMod p)) 0
def IsInert (c p:ℕ):Prop:=∀ r:ZMod p,r ^ 2 ≠ -(c:ZMod p)+0*r
instance instFactField {c p:ℕ} [h:Fact (IsInert c p)] :
    Fact (∀ r:ZMod p,r ^ 2 ≠ -(c:ZMod p)+0*r):=h
noncomputable def A (x:ℕ):ℝ := ∑ p ∈ Nat.primesLE x,Real.log p / p
open Classical in
noncomputable def Iinert (q x:ℕ):ℝ :=
  ∑ p ∈ (Nat.primesLE x).filter (fun p => 64 < p∧IsInert (cq q) p),Real.log p / p
noncomputable def B:ℝ := ∑' p:Nat.Primes,Real.log (p:ℕ) / ((p:ℕ):ℝ) ^ 2
def Sof (R:ℕ):ℕ:=R / 64
def Jof (R:ℕ):ℕ:=(R+255) / 256
noncomputable def A0 (q R:ℕ):ℕ := ⌈Real.sqrt (R*Real.sqrt q)⌉₊
noncomputable def B0 (q R:ℕ):ℕ := ⌈Real.sqrt (R / Real.sqrt q)⌉₊
abbrev Row (R:ℕ):Type:=Fin R × Fin (Sof R)
abbrev Node (q R:ℕ):Type:=Fin (2*A0 q R+1) × Fin (2*B0 q R+1)
abbrev Col (q R:ℕ):Type:=Node q R × Fin (Jof R)
noncomputable def node (q R:ℕ) (n:Node q R):OK (cq q) :=
  ⟨(n.1:ℤ) - A0 q R,(n.2:ℤ) - B0 q R⟩
noncomputable def M (q R:ℕ):Matrix (Row R) (Col q R) (OK (cq q)) :=
  fun rs zk =>
    ((rs.1:ℕ).descFactorial (zk.2:ℕ):OK (cq q))*node q R zk.1 ^ ((rs.1:ℕ) - zk.2) *
      star (node q R zk.1) ^ (rs.2:ℕ)
noncomputable def minor (q R:ℕ) (f:Row R → Col q R):OK (cq q) :=
  ((M q R).submatrix id f).det
noncomputable def Delta (q R:ℕ) (f:Row R → Col q R):ℝ :=
  ((QuadraticAlgebra.norm (minor q R f):ℤ):ℝ)
end A004432Det
end
/- ELEM/Hypotheses.lean -/
section
open Real
namespace A004432Det
structure AnalyticSetting (q:ℕ):Prop where
  large:32768 ≤ q
  four:4 ∣ q
def LemmaTwoA:Prop :=
  ∀ m:ℕ,2 ≤ m → Real.log m - 7 / 3 < A m∧A m < Real.log m+3 / 2
def LemmaTwoTheta:Prop :=
  ∀ x:ℝ,1 ≤ x → Chebyshev.theta x < 3 / 2*x
def Nonvanishing:Prop :=
  ∀ q R:ℕ,AnalyticSetting q → R.Prime → IsInert (cq q) R → 64*q < R → R ≤ q ^ 5 →
    ∃ f:Row R → Col q R,minor q R f ≠ 0
def SizeBound:Prop :=
  ∀ q R:ℕ,AnalyticSetting q → R.Prime → IsInert (cq q) R → 64*q < R → R ≤ q ^ 5 →
    ∀ f:Row R → Col q R,minor q R f ≠ 0 →
      Real.log (Delta q R f) / ((R:ℝ) ^ 2*Sof R) ≤
        131/256*Real.log R+129/512*Real.log q+129/128*Real.log 2+6*Real.log R / R
def DivisibilityBound:Prop :=
  ∀ q R:ℕ,AnalyticSetting q → R.Prime → IsInert (cq q) R → 64*q < R → R ≤ q ^ 5 →
    ∀ f:Row R → Col q R,minor q R f ≠ 0 →
      Iinert q R - Iinert q R / (2*Sof R) - 5/2 ≤
        Real.log (Delta q R f) / ((R:ℝ) ^ 2*Sof R)
end A004432Det
end
/- ELEM/Frobenius.lean -/
section
open QuadraticAlgebra Polynomial
namespace A004432Det
variable {c p:ℕ}
def redHom (c p:ℕ):OK c →+* Fp2 c p where
  toFun z:=⟨(z.re:ZMod p),(z.im:ZMod p)⟩
  map_one':=by ext <;> simp
  map_mul' z w:=by ext <;> simp
  map_zero':=by ext <;> simp
  map_add' z w:=by ext <;> simp
@[simp] theorem redHom_re (z:OK c):(redHom c p z).re=(z.re:ZMod p):=rfl
@[simp] theorem redHom_im (z:OK c):(redHom c p z).im=(z.im:ZMod p):=rfl
abbrev redHom_star (z:OK c):redHom c p (star z)=star (redHom c p z):=by
  ext <;> simp
abbrev natCast_dvd_of_redHom_eq_zero {w:OK c} (h:redHom c p w=0):(p:OK c) ∣ w:=by
  have hre:(w.re:ZMod p)=0:=by simpa using congrArg QuadraticAlgebra.re h
  have him:(w.im:ZMod p)=0:=by simpa using congrArg QuadraticAlgebra.im h
  rw [show (p:OK c)=algebraMap ℤ (OK c) (p:ℤ) by simp,algebraMap_dvd_iff]
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hre,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp him⟩
section field
variable [hp:Fact p.Prime] [hi:Fact (IsInert c p)]
instance:CharP (Fp2 c p) p:=charP_of_injective_algebraMap algebraMap_injective p
omit hi in
abbrev star_omega_eq:star (ω:Fp2 c p) = -ω:=by
  ext <;> simp
abbrev omega_sq_eq:(ω:Fp2 c p) ^ 2=algebraMap (ZMod p) (Fp2 c p) (-(c:ZMod p)):=by
  ext <;> simp [pow_two]
abbrev omega_pow_ne_omega:(ω:Fp2 c p) ^ p ≠ ω:=by
  intro h
  have:NeZero p:=⟨hp.out.ne_zero⟩
  set F:=Fp2 c p
  set ι:=algebraMap (ZMod p) F
  have hP:(X ^ p - X:F[X]) ≠ 0:=FiniteField.X_pow_card_sub_X_ne_zero F hp.out.one_lt
  have hnot:(ω:F) ∉ Finset.univ.image ι:=by
    simp only [Finset.mem_image,Finset.mem_univ,true_and,not_exists]
    intro x hx
    have had:(0:ZMod p)=1:=congrArg QuadraticAlgebra.im hx
    exact zero_ne_one had
  set Z:Finset F:=insert ω (Finset.univ.image ι)
  have hcard:Z.card=p+1:=by
    rw [Finset.card_insert_of_notMem hnot,Finset.card_image_of_injective _ algebraMap_injective,
      Finset.card_univ,ZMod.card]
  have hsub:Z.val ⊆ (X ^ p - X:F[X]).roots:=by
    intro z hz
    rw [mem_roots hP,IsRoot.def,eval_sub,eval_pow,eval_X,sub_eq_zero]
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact h
    · obtain ⟨x,-,rfl⟩:=Finset.mem_image.mp hz
      rw [← map_pow,ZMod.pow_card]
  have:=card_le_degree_of_subset_roots hsub
  rw [hcard,FiniteField.X_pow_card_sub_X_natDegree_eq F hp.out.one_lt] at this
  omega
abbrev omega_pow_eq_star:(ω:Fp2 c p) ^ p=star ω:=by
  set u:=(ω:Fp2 c p) ^ p with hu
  have hu2:u ^ 2=algebraMap (ZMod p) (Fp2 c p) (-(c:ZMod p)):=by
    calc
      u ^ 2=((ω:Fp2 c p)^2)^p:=by rw [hu,←pow_mul,←pow_mul,mul_comm]
      _=(algebraMap (ZMod p) (Fp2 c p) (-(c:ZMod p)))^p:=by rw [omega_sq_eq]
      _=_:=by rw [←map_pow,ZMod.pow_card]
  have hprod:(u - ω)*(u - star ω)=0:=by
    rw [star_omega_eq]
    linear_combination hu2 - omega_sq_eq (c:=c) (p:=p)
  rcases mul_eq_zero.mp hprod with h | h
  · exact absurd (sub_eq_zero.mp h) omega_pow_ne_omega
  · exact sub_eq_zero.mp h
abbrev pow_char_eq_star (w:Fp2 c p):w ^ p=star w:=by
  have hw:w=algebraMap (ZMod p) (Fp2 c p) w.re+algebraMap (ZMod p) (Fp2 c p) w.im*ω:=by
    ext <;> simp
  rw [hw,add_pow_char,mul_pow,← map_pow,← map_pow,ZMod.pow_card,ZMod.pow_card,
    omega_pow_eq_star]
  ext <;> simp
end field
abbrev frobenius_dvd (hp:p.Prime) (hi:IsInert c p) (z:OK c) :
    (p:OK c) ∣ z ^ p - star z:=by
  have:=Fact.mk hp
  have:=Fact.mk hi
  apply natCast_dvd_of_redHom_eq_zero
  rw [map_sub,map_pow,redHom_star,pow_char_eq_star,sub_self]
end A004432Det
end
/- ELEM/Nonvanishing/Minor.lean -/
section
namespace A004432Det
open Matrix Module
abbrev exists_det_submatrix_ne_zero {K:Type*} [Field K] {m n:Type*} [Fintype m]
    [DecidableEq m] [Fintype n] (A:Matrix m n K) (hA:LinearIndependent K A.row) :
    ∃ f:m → n,Function.Injective f∧(A.submatrix id f).det ≠ 0:=by
  classical
  obtain ⟨κ,a,ha,hspan,hli⟩:=exists_linearIndependent' K A.col
  have:Finite κ:=Finite.of_injective a ha
  have:Fintype κ:=Fintype.ofFinite κ
  have hcard:Fintype.card m=Fintype.card κ:=by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hli,Set.finrank,hspan,
      ← rank_eq_finrank_span_cols,hA.rank_matrix]
  let e:m ≃ κ:=Fintype.equivOfCardEq hcard
  refine ⟨a ∘ e,ha.comp e.injective,?_⟩
  have hcol:(A.submatrix id (a ∘ e)).col=A.col ∘ a ∘ e:=by
    ext j i; rfl
  have hli':LinearIndependent K (A.submatrix id (a ∘ e)).col:=by
    rw [hcol]; exact hli.comp e e.injective
  exact ((isUnit_iff_isUnit_det _).mp (linearIndependent_cols_iff_isUnit.mp hli')).ne_zero
abbrev det_submatrix_ne_zero_of_map {S F:Type*} [CommRing S] [CommRing F] (φ:S →+* F)
    {m n:Type*} [Fintype m] [DecidableEq m] (A:Matrix m n S) (f:m → n)
    (h:((A.map φ).submatrix id f).det ≠ 0):(A.submatrix id f).det ≠ 0:=by
  intro h0
  apply h
  rw [submatrix_map,← RingHom.mapMatrix_apply,← RingHom.map_det,h0,map_zero]
abbrev exists_det_submatrix_ne_zero_of_map {S F:Type*} [CommRing S] [Field F] (φ:S →+* F)
    {m n:Type*} [Fintype m] [DecidableEq m] [Fintype n] (A:Matrix m n S)
    (hA:LinearIndependent F (A.map φ).row) :
    ∃ f:m → n,Function.Injective f∧(A.submatrix id f).det ≠ 0:=by
  obtain ⟨f,hf,hdet⟩:=exists_det_submatrix_ne_zero (A.map φ) hA
  exact ⟨f,hf,det_submatrix_ne_zero_of_map φ A f hdet⟩
end A004432Det
end
/- ELEM/Nonvanishing/Hermite.lean -/
section
namespace A004432Det
open Polynomial
abbrev le_rootMultiplicity_of_iterate_derivative {K:Type*} [Field K] {G:K[X]}
    (hG:G ≠ 0) {t:K} {J:ℕ} (hJ:∀ m,m < J → m ≠ 0 → (m:K) ≠ 0)
    (hvan:∀ k < J,(derivative^[k] G).eval t=0):J ≤ G.rootMultiplicity t:=by
  rcases J with _ | n
  · exact Nat.zero_le _
  · refine Nat.succ_le_of_lt
      (lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors' hG
        (fun m hm => hvan m (Nat.lt_succ_of_le hm)) ?_)
    intro m hm hm0
    exact mem_nonZeroDivisors_of_ne_zero (hJ m (Nat.lt_succ_of_le hm) hm0)
abbrev card_mul_le_natDegree_of_iterate_derivative {K:Type*} [Field K] {G:K[X]}
    (hG:G ≠ 0) (Z:Finset K) {J:ℕ} (hJ:∀ m,m < J → m ≠ 0 → (m:K) ≠ 0)
    (hvan:∀ z ∈ Z,∀ k < J,(derivative^[k] G).eval z=0) :
    Z.card*J ≤ G.natDegree:=by
  classical
  have hle:J • Z.val ≤ G.roots:=by
    rw [Multiset.le_iff_count]
    intro a
    rw [Multiset.count_nsmul,count_roots]
    by_cases ha:a ∈ Z
    · rw [Multiset.count_eq_one_of_mem Z.nodup ha,mul_one]
      exact le_rootMultiplicity_of_iterate_derivative hG hJ (hvan a ha)
    · rw [Multiset.count_eq_zero_of_notMem ha,mul_zero]
      exact Nat.zero_le _
  calc Z.card*J=Multiset.card (J • Z.val):=by
        rw [Multiset.card_nsmul,mul_comm]; rfl
    _ ≤ Multiset.card G.roots:=Multiset.card_le_card hle
    _ ≤ G.natDegree:=card_roots' G
abbrev eq_zero_of_iterate_derivative_charP {K:Type*} [Field K] (p:ℕ) [CharP K p]
    {G:K[X]} (Z:Finset K) {J:ℕ} (hJp:J ≤ p) (hdeg:G.natDegree < Z.card*J)
    (hvan:∀ z ∈ Z,∀ k < J,(derivative^[k] G).eval z=0):G=0:=by
  by_contra hG
  refine absurd (card_mul_le_natDegree_of_iterate_derivative hG Z ?_ hvan) (not_le.mpr hdeg)
  intro m hm hm0 h
  rw [CharP.cast_eq_zero_iff K p] at h
  have:=Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h
  omega
abbrev descFactorial_add_mul_cast {K:Type*} [CommRing K] (R:ℕ) [CharP K R]
    (r s k:ℕ):(((r+R*s).descFactorial k:ℕ):K)=((r.descFactorial k:ℕ):K):=by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ,Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_mul,ih]
    by_cases hk:k ≤ r
    · rw [show r+R*s - k=(r - k)+R*s by omega,Nat.cast_add,Nat.cast_mul,
        CharP.cast_eq_zero K R,zero_mul,add_zero]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega),Nat.cast_zero,mul_zero,mul_zero]
abbrev eval_iterate_derivative_X_pow_add_mul {K:Type*} [CommRing K] (R:ℕ) [CharP K R]
    (r s k:ℕ) (x:K) :
    (derivative^[k] (X ^ (r+R*s):K[X])).eval x
      = ((r.descFactorial k:ℕ):K)*x ^ (r - k)*(x ^ R) ^ s:=by
  rw [iterate_derivative_X_pow_eq_natCast_mul,eval_mul,eval_natCast,eval_pow,eval_X,
    descFactorial_add_mul_cast R]
  by_cases hk:k ≤ r
  · rw [show r+R*s - k=(r - k)+R*s by omega,pow_add,pow_mul,mul_assoc]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
    simp
def derivMatrix {K:Type*} [CommRing K] {ι:Type*} (R S J:ℕ) (x w:ι → K) :
    Matrix (Fin R × Fin S) (ι × Fin J) K :=
  fun p c => (((p.1:ℕ).descFactorial c.2:ℕ):K)*x c.1 ^ ((p.1:ℕ) - c.2)
    * w c.1 ^ (p.2:ℕ)
abbrev add_mul_injective {R S:ℕ} {p q:Fin R × Fin S}
    (h:(p.1:ℕ)+R*p.2=q.1+R*q.2):p=q:=by
  have hR:0 < R:=p.1.pos
  have h1:(p.1:ℕ)=q.1:=by
    have:=congrArg (· % R) h
    simpa [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p.1.isLt,Nat.mod_eq_of_lt q.1.isLt]
      using this
  have h2:(p.2:ℕ)=q.2:=by
    have:=congrArg (· / R) h
    simpa [Nat.add_mul_div_left _ _ hR,Nat.div_eq_of_lt p.1.isLt,Nat.div_eq_of_lt q.1.isLt]
      using this
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)
abbrev derivMatrix_rows_linearIndependent {K:Type*} [Field K] (R:ℕ) [CharP K R]
    {S J:ℕ} {ι:Type*} [Fintype ι] (hJR:J ≤ R) (hRS:R*S ≤ Fintype.card ι*J)
    (x:ι → K) (hx:Function.Injective x) :
    LinearIndependent K (derivMatrix R S J x (fun i => x i ^ R)).row:=by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg p
  have hRS0:0 < R*S:=Nat.mul_pos p.1.pos p.2.pos
  let G:K[X] := ∑ q:Fin R × Fin S,C (g q)*X ^ ((q.1:ℕ)+R*q.2)
  have hval:∀ i:ι,∀ k:Fin J,(derivative^[k] G).eval (x i)=0:=by
    intro i k
    have h1:=congrFun hg (i,k)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h1
    rw [← h1,iterate_derivative_sum,eval_finsetSum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [iterate_derivative_C_mul,eval_mul,eval_C,eval_iterate_derivative_X_pow_add_mul R]
    simp only [Matrix.row,derivMatrix,mul_assoc]
  have hdeg:G.natDegree < (Finset.univ.image x).card*J:=by
    rw [Finset.card_image_of_injective _ hx,Finset.card_univ]
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n:=R*S - 1) ?_)
      (by omega)
    intro q _
    refine (natDegree_C_mul_X_pow_le _ _).trans ?_
    have hq1:=q.1.isLt
    have hq2:=q.2.isLt
    have:R*(q.2:ℕ)+R ≤ R*S:=by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hq2
    omega
  have hG:G=0:=by
    refine eq_zero_of_iterate_derivative_charP R _ hJR hdeg ?_
    intro z hz k hk
    obtain ⟨i,-,rfl⟩:=Finset.mem_image.mp hz
    exact hval i ⟨k,hk⟩
  have hcoeff:=congrArg (fun P:K[X] => P.coeff ((p.1:ℕ)+R*p.2)) hG
  simp only [G,finsetSum_coeff,coeff_C_mul,coeff_X_pow,coeff_zero] at hcoeff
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
abbrev Jof_le {R:ℕ} (hR:1 ≤ R):Jof R ≤ R:=by
  unfold Jof; omega
abbrev le_A0_mul_B0 {q:ℕ} (R:ℕ) (hq:0 < q):R ≤ A0 q R*B0 q R:=by
  have hsq:0 < √(q:ℝ):=Real.sqrt_pos.mpr (by exact_mod_cast hq)
  have hR0:(0:ℝ) ≤ R:=Nat.cast_nonneg _
  have key:(R:ℝ) ≤ (A0 q R:ℝ)*B0 q R:=by
    calc (R:ℝ) = √((R:ℝ) * √q) * √((R:ℝ) / √q):=by
          rw [← Real.sqrt_mul (by positivity),
            show (R:ℝ) * √q*(R / √q)=R*R by field_simp,Real.sqrt_mul_self hR0]
      _ ≤ A0 q R*B0 q R :=
          mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  exact_mod_cast key
abbrev four_mul_le_card_node {q:ℕ} (R:ℕ) (hq:0 < q) :
    4*R ≤ Fintype.card (Node q R):=by
  have h:=le_A0_mul_B0 R hq
  simp only [Node,Fintype.card_prod,Fintype.card_fin]
  nlinarith
abbrev R_mul_Sof_le {q:ℕ} (R:ℕ) (hq:0 < q) :
    R*Sof R ≤ Fintype.card (Node q R)*Jof R:=by
  have hn:=four_mul_le_card_node R hq
  have h12:64*Sof R ≤ R:=by unfold Sof; omega
  have h48:R ≤ 256*Jof R:=by unfold Jof; omega
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 256 by norm_num)
  calc 256*(R*Sof R)=4*R*(64*Sof R):=by ring
    _ ≤ 4*R*R:=Nat.mul_le_mul_left _ h12
    _ ≤ Fintype.card (Node q R)*(256*Jof R):=Nat.mul_le_mul hn h48
    _=256*(Fintype.card (Node q R)*Jof R):=by ring
abbrev two_ceil_sqrt_add_one_le {x:ℝ} {R:ℕ} (hx:16*x ≤ (R:ℝ) ^ 2)
    (hR:6 ≤ R):2 * ⌈√x⌉₊ + 1 ≤ R:=by
  have hR6:(6:ℝ) ≤ R:=by exact_mod_cast hR
  have hs : √x ≤ (R:ℝ) / 4:=by
    rw [Real.sqrt_le_left (by positivity)]
    have:((R:ℝ) / 4) ^ 2=(R:ℝ) ^ 2 / 16:=by ring
    rw [this]; linarith
  have hc:(⌈√x⌉₊ : ℝ) < √x+1:=Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have:((2 * ⌈√x⌉₊ + 1:ℕ):ℝ) < R:=by push_cast; linarith
  exact (by exact_mod_cast this:2 * ⌈√x⌉₊ + 1 < R).le
abbrev sixteen_mul_lt {q R:ℕ} (hq:16 ≤ q) (hR:64*q < R):16*q < R∧16 ≤ R:=by
  constructor <;> nlinarith
abbrev two_A0_add_one_le {q R:ℕ} (hq:16 ≤ q) (hR:64*q < R):2*A0 q R+1 ≤ R:=by
  obtain ⟨h16q,h16⟩:=sixteen_mul_lt hq hR
  have hR0:(0:ℝ) ≤ R:=Nat.cast_nonneg _
  have hsq : √(q:ℝ) ≤ q :=
    Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast (show 1 ≤ q by omega)))
  have h16q':(16:ℝ)*q < R:=by exact_mod_cast h16q
  have hmain:16*((R:ℝ) * √q) ≤ (R:ℝ) ^ 2:=by
    have:16 * √(q:ℝ) ≤ R:=by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hR0]
  exact two_ceil_sqrt_add_one_le hmain (by omega)
abbrev two_B0_add_one_le {q R:ℕ} (hq:16 ≤ q) (hR:64*q < R):2*B0 q R+1 ≤ R:=by
  obtain ⟨-,h16⟩:=sixteen_mul_lt hq hR
  have hR0:(0:ℝ) ≤ R:=Nat.cast_nonneg _
  have h16':(16:ℝ) ≤ R:=by exact_mod_cast h16
  have h1:(1:ℝ) ≤ √(q:ℝ):=by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    rw [one_pow]; exact_mod_cast (show 1 ≤ q by omega)
  have hdiv:(R:ℝ) / √q ≤ R:=div_le_self hR0 h1
  have hmain:16*((R:ℝ) / √q) ≤ (R:ℝ) ^ 2:=by nlinarith
  exact two_ceil_sqrt_add_one_le hmain (by omega)
abbrev redHom_node_injective {q R:ℕ} (hA:2*A0 q R+1 ≤ R) (hB:2*B0 q R+1 ≤ R) :
    Function.Injective (fun n:Node q R => redHom (cq q) R (node q R n)):=by
  intro n n' h
  have hre:=congrArg QuadraticAlgebra.re h
  have him:=congrArg QuadraticAlgebra.im h
  simp only [redHom_re,redHom_im,node] at hre him
  push_cast at hre him
  rw [sub_left_inj] at hre him
  have h1:=n.1.isLt
  have h1':=n'.1.isLt
  have h2:=n.2.isLt
  have h2':=n'.2.isLt
  rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    at hre him
  exact Prod.ext (Fin.ext hre) (Fin.ext him)
end A004432Det
end
/- ELEM/Nonvanishing/Main.lean -/
section
open QuadraticAlgebra
namespace A004432Det
abbrev map_redHom_M (q R:ℕ) [Fact R.Prime] [Fact (IsInert (cq q) R)] :
    (M q R).map (redHom (cq q) R) =
      derivMatrix R (Sof R) (Jof R) (fun n => redHom (cq q) R (node q R n))
        (fun n => redHom (cq q) R (node q R n) ^ R):=by
  refine Matrix.ext fun rs zk => ?_
  simp only [Matrix.map_apply,M,derivMatrix,map_mul,map_pow,map_natCast,redHom_star,
    pow_char_eq_star]
abbrev nonvanishing:Nonvanishing:=by
  intro q R hq hR hi h4 _h5
  have:=Fact.mk hR
  have:=Fact.mk hi
  have hq3:16 ≤ q:=le_trans (by norm_num) hq.large
  have hLI:LinearIndependent (Fp2 (cq q) R) ((M q R).map (redHom (cq q) R)).row:=by
    rw [map_redHom_M]
    exact derivMatrix_rows_linearIndependent R (Jof_le hR.one_lt.le)
      (R_mul_Sof_le R (by omega)) _
      (redHom_node_injective (two_A0_add_one_le hq3 h4) (two_B0_add_one_le hq3 h4))
  obtain ⟨f,-,hf⟩:=exists_det_submatrix_ne_zero_of_map (redHom (cq q) R) (M q R) hLI
  exact ⟨f,hf⟩
end A004432Det
end
/- ELEM/Size/Leibniz.lean -/
section
open Matrix Equiv Finset
namespace A004432Det.Size
abbrev norm_det_le_factorial_mul_prod {n:Type*} [Fintype n] [DecidableEq n]
    (A:Matrix n n ℂ) (b:n → ℝ) (hb:∀ i j,‖A i j‖ ≤ b i) :
    ‖A.det‖ ≤ ((Fintype.card n).factorial:ℝ) * ∏ i,b i:=by
  calc ‖A.det‖ = ‖∑ σ:Perm n,Perm.sign σ • ∏ i,A (σ i) i‖ := by rw [det_apply]
    _ ≤ ∑ σ:Perm n,‖Perm.sign σ • ∏ i,A (σ i) i‖ := norm_sum_le _ _
    _ = ∑ σ:Perm n,∏ i,‖A (σ i) i‖ := by
        refine sum_congr rfl fun σ _ => ?_
        rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h,norm_prod]
    _ ≤ ∑ σ:Perm n,∏ i,b (σ i):=by
        gcongr with σ _ i _
        exact hb (σ i) i
    _ = ∑ _σ:Perm n,∏ i,b i:=by
        refine sum_congr rfl fun σ _ => ?_
        exact Equiv.prod_comp σ b
    _=((Fintype.card n).factorial:ℝ) * ∏ i,b i:=by
        simp [Fintype.card_perm]
end A004432Det.Size
end
/- ELEM/Size/Embedding.lean -/
section
open QuadraticAlgebra
namespace A004432Det.Size
noncomputable def psi (c:ℕ):ℂ:=⟨0,Real.sqrt c⟩
abbrev psi_mul_psi {c:ℕ} (_hc:1 ≤ c) :
    psi c*psi c=(-(c:ℤ)) • (1:ℂ)+(0:ℤ) • psi c:=by
  have hs:=Real.mul_self_sqrt (Nat.cast_nonneg (α:=ℝ) c)
  apply Complex.ext <;> simp [psi,zsmul_eq_mul,hs]
noncomputable def emb (c:ℕ) (hc:1 ≤ c):OK c →ₐ[ℤ] ℂ :=
  QuadraticAlgebra.lift ⟨psi c,psi_mul_psi hc⟩
abbrev emb_apply {c:ℕ} (hc:1 ≤ c) (z:OK c) :
    emb c hc z=(z.re:ℂ)+(z.im:ℂ)*psi c:=by
  simp [emb,zsmul_eq_mul]
abbrev normSq_emb {c:ℕ} (hc:1 ≤ c) (z:OK c) :
    Complex.normSq (emb c hc z)=((QuadraticAlgebra.norm z:ℤ):ℝ):=by
  have hs:=Real.mul_self_sqrt (Nat.cast_nonneg (α:=ℝ) c)
  rw [emb_apply,Complex.normSq_apply,QuadraticAlgebra.norm_def]
  simp only [psi,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.intCast_re,Complex.intCast_im]
  push_cast
  linear_combination (z.im:ℝ)^2*hs
abbrev norm_emb_sq {c:ℕ} (hc:1 ≤ c) (z:OK c) :
    ‖emb c hc z‖ ^ 2=((QuadraticAlgebra.norm z:ℤ):ℝ):=by
  rw [← normSq_emb hc z,Complex.normSq_eq_norm_sq]
abbrev norm_emb_star {c:ℕ} (hc:1 ≤ c) (z:OK c) :
    ‖emb c hc (star z)‖ = ‖emb c hc z‖ := by
  have h : ‖emb c hc (star z)‖ ^ 2 = ‖emb c hc z‖ ^ 2:=by
    rw [norm_emb_sq,norm_emb_sq,QuadraticAlgebra.norm_star]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h
end A004432Det.Size
end
/- ELEM/Size/Bound.lean -/
section
open QuadraticAlgebra Finset
namespace A004432Det.Size
abbrev cq_four_mul {q:ℕ} (h:4 ∣ q):4*cq q=q:=by
  unfold cq; omega
abbrev two_mul_sum_le (R S:ℕ) :
    2 * ∑ i:Fin R × Fin S,((i.1:ℕ)+(i.2:ℕ)) ≤ R*S*(R+S):=by
  have hR:=Finset.sum_range_id_mul_two R
  have hS:=Finset.sum_range_id_mul_two S
  have eR : ∑ i:Fin R,(i:ℕ) = ∑ i ∈ range R,i:=Fin.sum_univ_eq_sum_range (fun i => i) R
  have eS : ∑ i:Fin S,(i:ℕ) = ∑ i ∈ range S,i:=Fin.sum_univ_eq_sum_range (fun i => i) S
  have hsum : ∑ i:Fin R × Fin S,((i.1:ℕ)+(i.2:ℕ)) =
      S * ∑ i:Fin R,(i:ℕ)+R * ∑ i:Fin S,(i:ℕ):=by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      smul_eq_mul,Finset.mul_sum]
  rw [hsum,eR,eS]
  have h1:R*(R - 1) ≤ R*R:=Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h2:S*(S - 1) ≤ S*S:=Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  nlinarith
noncomputable def Tof (q R:ℕ):ℝ:=2*Real.sqrt (R*Real.sqrt q)
abbrev params {q R:ℕ} (hq:32768 ≤ q) (hq4:64*q < R) :
    181 ≤ Real.sqrt q∧100 ≤ Real.sqrt (R / Real.sqrt q) ∧
      Real.sqrt (R*Real.sqrt q)=Real.sqrt (R / Real.sqrt q)*Real.sqrt q ∧
      10000*Real.sqrt q ≤ R:=by
  have hqR:(32768:ℝ) ≤ q:=by exact_mod_cast hq
  have hq4R:(64:ℝ)*q < R:=by exact_mod_cast hq4
  set u:ℝ:=Real.sqrt q with hu
  have hu0:0 ≤ u:=Real.sqrt_nonneg _
  have hu2:u ^ 2=q:=Real.sq_sqrt (by positivity)
  have hu181:181 ≤ u:=by nlinarith
  have huq:u ≤ q:=by nlinarith
  have hRu:10000*u ≤ R:=by nlinarith
  have ht0:0 ≤ Real.sqrt (R / u):=Real.sqrt_nonneg _
  have ht2:Real.sqrt (R / u) ^ 2=R / u:=Real.sq_sqrt (by positivity)
  refine ⟨hu181,?_,?_,hRu⟩
  · have h:(10000:ℝ) ≤ R / u:=by rw [le_div_iff₀ (by linarith)]; linarith
    nlinarith
  · have h:(Real.sqrt (R / u)*u) ^ 2=R*u:=by
      rw [mul_pow,ht2]; field_simp
    rw [← h,Real.sqrt_sq (mul_nonneg ht0 hu0)]
abbrev one_le_Tof {q R:ℕ} (hq:32768 ≤ q) (hq4:64*q < R):1 ≤ Tof q R:=by
  obtain ⟨hu,ht,hst,-⟩:=params hq hq4
  unfold Tof; rw [hst]; nlinarith
abbrev Tof_le {q R:ℕ} (hq:32768 ≤ q) (hq4:64*q < R):Tof q R ≤ R:=by
  obtain ⟨hu,-,-,hRu⟩:=params hq hq4
  have hs0:0 ≤ Real.sqrt (R*Real.sqrt q):=Real.sqrt_nonneg _
  have hs2:Real.sqrt (R*Real.sqrt q) ^ 2=R*Real.sqrt q :=
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
  have hR0:(0:ℝ) ≤ R:=Nat.cast_nonneg _
  unfold Tof
  nlinarith
abbrev log_Tof {q R:ℕ} (hq:32768 ≤ q) (hq4:64*q < R) :
    Real.log (Tof q R)=Real.log 2+Real.log R / 2+Real.log q / 4:=by
  obtain ⟨hu,-,-,hRu⟩:=params hq hq4
  have hR:(0:ℝ) < R:=by linarith
  have hq0:(0:ℝ) < q:=by exact_mod_cast (show 0 < q by omega)
  have hs:0 < Real.sqrt (R*Real.sqrt q):=Real.sqrt_pos.mpr (by positivity)
  unfold Tof
  rw [Real.log_mul (by norm_num) hs.ne',Real.log_sqrt (by positivity),
    Real.log_mul hR.ne' (by positivity),Real.log_sqrt hq0.le]
  ring
abbrev node_sq_le {u t a b c:ℝ} (hu:181 ≤ u) (ht:100 ≤ t) (hc:c=u^2/4)
    (ha:a^2≤(t*u+1)^2) (hb:b^2≤(t+1)^2) :
    a*a+0*a*b-(-c)*b*b≤(2*(t*u))^2:=by
  have hbig:(100:ℝ)*181 ≤ t*u:=mul_le_mul ht hu (by norm_num) (by linarith)
  have hA:(t*u+1)^2 ≤ (3/2*(t*u))^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hB:(t+1)^2 ≤ (2*t)^2:=pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hB':=mul_le_mul_of_nonneg_left (hb.trans hB) (by positivity:0 ≤ u^2/4)
  rw [hc]
  nlinarith only [ha,hA,hB',sq_nonneg (t*u)]
abbrev sq_sub_le {x A s:ℝ} (hx0:0 ≤ x) (hx:x ≤ 2*A) (hA:A < s+1) :
    (x - A) ^ 2 ≤ (s+1) ^ 2:=by
  have h1:(x - A) ^ 2 ≤ A ^ 2:=by nlinarith
  nlinarith
abbrev norm_node_le {q R:ℕ} (hq:32768 ≤ q) (hq4div:4 ∣ q) (hq4:64*q < R)
    (hc1:1 ≤ cq q) (n:Node q R) : ‖emb (cq q) hc1 (node q R n)‖ ≤ Tof q R:=by
  obtain ⟨hu,ht,hst,-⟩:=params hq hq4
  have hcR:4*(cq q:ℝ)=q:=by exact_mod_cast cq_four_mul hq4div
  have hu2:Real.sqrt q ^ 2=q:=Real.sq_sqrt (Nat.cast_nonneg _)
  have hc:(cq q:ℝ)=Real.sqrt q ^ 2 / 4:=by rw [hu2]; linarith
  have hi:((n.1:ℕ):ℝ) ≤ 2*(A0 q R:ℝ):=by
    have:=n.1.isLt; exact_mod_cast (by omega:(n.1:ℕ) ≤ 2*A0 q R)
  have hj:((n.2:ℕ):ℝ) ≤ 2*(B0 q R:ℝ):=by
    have:=n.2.isLt; exact_mod_cast (by omega:(n.2:ℕ) ≤ 2*B0 q R)
  have hA0:(A0 q R:ℝ) < Real.sqrt (R*Real.sqrt q)+1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have hB0:(B0 q R:ℝ) < Real.sqrt (R / Real.sqrt q)+1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  rw [hst] at hA0
  have ha:=sq_sub_le (Nat.cast_nonneg _) hi hA0
  have hb:=sq_sub_le (Nat.cast_nonneg _) hj hB0
  have key:((QuadraticAlgebra.norm (node q R n):ℤ):ℝ) ≤ Tof q R ^ 2:=by
    rw [QuadraticAlgebra.norm_def]
    unfold Tof
    rw [hst]
    simp only [node]
    push_cast
    exact node_sq_le hu ht hc ha hb
  rw [← norm_emb_sq hc1] at key
  have hT0:0 ≤ Tof q R:=by unfold Tof; positivity
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hT0 two_ne_zero).mp key
noncomputable def rowBound (q R:ℕ) (i:Row R):ℝ :=
  Tof q R ^ ((i.1:ℕ)+(i.2:ℕ))*((R:ℝ) / Tof q R) ^ Jof R
abbrev entry_real_le {R T e:ℝ} {r s k J Rn:ℕ} (hRn:(Rn:ℝ)=R) (hT1:1 ≤ T)
    (hRT:1 ≤ R / T) (he0:0 ≤ e) (he:e ≤ T) (hr:r < Rn) (hk:k ≤ J) :
    ((r.descFactorial k:ℕ):ℝ)*e ^ (r - k)*e ^ s ≤ T ^ (r+s)*(R / T) ^ J:=by
  have hT0:0 < T:=by linarith
  have hR0:0 ≤ R:=by
    have:=(le_div_iff₀ hT0).mp hRT
    linarith
  by_cases hkr:k ≤ r
  · have hd:((r.descFactorial k:ℕ):ℝ) ≤ R ^ k:=by
      have h1:r.descFactorial k ≤ r ^ k:=Nat.descFactorial_le_pow r k
      have h2:r ^ k ≤ Rn ^ k:=Nat.pow_le_pow_left hr.le k
      rw [← hRn]; exact_mod_cast h1.trans h2
    have hRk:R ^ k=(R / T) ^ k*T ^ k:=by
      rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hT0.ne')]
    have hpow:T ^ (r - k)*T ^ k=T ^ r:=by
      rw [← pow_add,Nat.sub_add_cancel hkr]
    calc ((r.descFactorial k:ℕ):ℝ)*e ^ (r - k)*e ^ s
        ≤ R ^ k*T ^ (r - k)*T ^ s:=by
          have h1:=pow_le_pow_left₀ he0 he (r - k)
          have h2:=pow_le_pow_left₀ he0 he s
          have h3:0 ≤ R ^ k:=pow_nonneg hR0 k
          have h4:0 ≤ T ^ (r - k):=by positivity
          exact mul_le_mul (mul_le_mul hd h1 (by positivity) h3) h2 (by positivity)
            (mul_nonneg h3 h4)
      _=(R / T) ^ k*(T ^ (r - k)*T ^ k)*T ^ s:=by rw [hRk]; ring
      _=(R / T) ^ k*T ^ (r+s):=by rw [hpow,pow_add]; ring
      _ ≤ (R / T) ^ J*T ^ (r+s):=by
          gcongr
      _=T ^ (r+s)*(R / T) ^ J:=by ring
  · have hd:r.descFactorial k=0:=Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [hd]
    have:0 ≤ T ^ (r+s)*(R / T) ^ J:=by positivity
    simpa using this
abbrev norm_entry_le {q R:ℕ} (hq:32768 ≤ q) (hq4div:4 ∣ q) (hq4:64*q < R)
    (hc1:1 ≤ cq q) (f:Row R → Col q R) (i j:Row R) :
    ‖emb (cq q) hc1 (M q R i (f j))‖ ≤ rowBound q R i:=by
  have hT1:=one_le_Tof hq hq4
  have hTR:=Tof_le hq hq4
  have hRT:1 ≤ (R:ℝ) / Tof q R:=by rw [le_div_iff₀ (by linarith)]; linarith
  have he:=norm_node_le hq hq4div hq4 hc1 (f j).1
  unfold M rowBound
  rw [map_mul,map_mul,map_pow,map_pow,map_natCast,norm_mul,norm_mul,norm_pow,norm_pow,
    norm_emb_star,Complex.norm_natCast]
  exact entry_real_le rfl hT1 hRT (norm_nonneg _) he i.1.isLt ((f j).2.isLt).le
abbrev norm_minor_le {q R:ℕ} (hq:32768 ≤ q) (hq4div:4 ∣ q) (hq4:64*q < R)
    (hc1:1 ≤ cq q) (f:Row R → Col q R) :
    ‖emb (cq q) hc1 (minor q R f)‖ ≤
      ((R*Sof R).factorial:ℝ) * ∏ i,rowBound q R i:=by
  have h:=norm_det_le_factorial_mul_prod
    ((emb (cq q) hc1:OK (cq q) →+* ℂ).mapMatrix ((M q R).submatrix id f)) (rowBound q R)
    (fun i j => norm_entry_le hq hq4div hq4 hc1 f i j)
  have hcard:Fintype.card (Row R)=R*Sof R:=by simp [Row]
  rw [hcard,← RingHom.map_det] at h
  exact h
abbrev log_rowBound {q R:ℕ} (hq:32768 ≤ q) (hq4:64*q < R) (i:Row R) :
    Real.log (rowBound q R i)=(((i.1:ℕ)+(i.2:ℕ):ℕ):ℝ)*Real.log (Tof q R) +
      (Jof R:ℝ)*(Real.log R - Real.log (Tof q R)):=by
  have hT0:0 < Tof q R:=by linarith [one_le_Tof hq hq4]
  have hR0:(0:ℝ) < R:=by linarith [Tof_le hq hq4]
  unfold rowBound
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
    Real.log_div hR0.ne' hT0.ne']
abbrev one_le_rowBound {q R:ℕ} (hq:32768 ≤ q) (hq4:64*q < R) (i:Row R) :
    1 ≤ rowBound q R i:=by
  have hT1:=one_le_Tof hq hq4
  have hTR:=Tof_le hq hq4
  have hRT:1 ≤ (R:ℝ) / Tof q R:=by rw [le_div_iff₀ (by linarith)]; linarith
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hT1) (one_le_pow₀ hRT)
abbrev log_Delta_le {q R:ℕ} (hq:32768 ≤ q) (hq4div:4 ∣ q) (hq4:64*q < R)
    (f:Row R → Col q R) :
    Real.log (Delta q R f) ≤
      2*(Real.log ((R*Sof R).factorial:ℝ) + ∑ i,Real.log (rowBound q R i)):=by
  have hc1:1 ≤ cq q:=by have:=cq_four_mul hq4div; omega
  have hD:=norm_minor_le hq hq4div hq4 hc1 f
  have hb1:=one_le_rowBound hq hq4
  have hprod1:1 ≤ ∏ i,rowBound q R i:=by
    exact Finset.one_le_prod (fun i _ => hb1 i)
  have hfac1:(1:ℝ) ≤ ((R*Sof R).factorial:ℝ):=by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hP1:=one_le_mul_of_one_le_of_one_le hfac1 hprod1
  have hlogP:Real.log (((R*Sof R).factorial:ℝ) * ∏ i,rowBound q R i) =
      Real.log ((R*Sof R).factorial:ℝ) + ∑ i,Real.log (rowBound q R i):=by
    rw [Real.log_mul (by positivity) (by linarith),
      Real.log_prod (fun i _ => (by linarith [hb1 i]:rowBound q R i ≠ 0))]
  rw [← hlogP]
  have hDelta:Delta q R f = ‖emb (cq q) hc1 (minor q R f)‖ ^ 2:=by
    rw [norm_emb_sq]; rfl
  have hle:Delta q R f ≤ (((R*Sof R).factorial:ℝ) * ∏ i,rowBound q R i) ^ 2:=by
    rw [hDelta]; exact pow_le_pow_left₀ (norm_nonneg _) hD 2
  rcases (show (0:ℝ) ≤ Delta q R f by rw [hDelta]; positivity).eq_or_lt with h0 | h0
  · rw [← h0,Real.log_zero]
    have:=Real.log_nonneg hP1
    linarith
  · calc Real.log (Delta q R f)
        ≤ Real.log ((((R*Sof R).factorial:ℝ) * ∏ i,rowBound q R i) ^ 2) :=
          Real.log_le_log h0 hle
      _=2*Real.log (((R*Sof R).factorial:ℝ) * ∏ i,rowBound q R i):=by
          rw [Real.log_pow]; norm_num
abbrev final_arith {R S J lR lT lN sm lF lB Y l2 lq:ℝ} (hR:0 < R) (hS:0 < S)
    (hS12:S*64 ≤ R) (hJ48:J*256 ≤ R+255) (hlT0:0 ≤ lT) (hlTR:lT ≤ lR)
    (hlN:lN ≤ 2*lR) (hsm:2*sm ≤ R*S*(R+S)) (hlF:lF ≤ R*S*lN)
    (hlB:lB=sm*lT+R*S*(J*(lR - lT)))
    (hY:Y ≤ 2*(lF+lB)) (hlT:lT=l2+lR / 2+lq / 4) :
    Y / (R ^ 2*S) ≤ 131/256*lR+129/512*lq+129/128*l2+6*lR / R:=by
  rw [div_le_iff₀ (by positivity)]
  have hRS0:0 ≤ R*S:=by positivity
  have pa:2*lF ≤ 4*(R*S*lR):=by nlinarith
  have pb:2*sm*lT ≤ 65 / 64*(R ^ 2*S*lT):=by
    have h1:=mul_le_mul_of_nonneg_right hsm hlT0
    have h2:R*S*(R+S) ≤ 65 / 64*(R ^ 2*S):=by nlinarith
    have h3:=mul_le_mul_of_nonneg_right h2 hlT0
    linarith
  have pc:2*(R*S*(J*(lR - lT))) ≤ R ^ 2*S*(lR - lT) / 128+2*(R*S*lR):=by
    have hd:0 ≤ lR - lT:=by linarith
    have h1:J ≤ R / 256+1:=by linarith
    have h2:0 ≤ R*S*(lR - lT):=mul_nonneg hRS0 hd
    have h3:0 ≤ R*S*lT:=mul_nonneg hRS0 hlT0
    have h4:=mul_le_mul_of_nonneg_left h1 h2
    nlinarith
  have hrhs:(131/256*lR+129/512*lq+129/128*l2+6*lR / R)*(R ^ 2*S) =
      R ^ 2*S*(129/128*lT+lR / 128)+6*(R*S*lR):=by
    rw [hlT]; field_simp; ring
  rw [hrhs,hlB] at *
  nlinarith
abbrev sizeBound:A004432Det.SizeBound:=by
  intro q R hq _hRp _hRi hq4 _hR5 f _hf
  have hq0:=hq.large
  have hq4div:=hq.four
  have hT1:=one_le_Tof hq0 hq4
  have hTR:=Tof_le hq0 hq4
  have hR0:(0:ℝ) < R:=by linarith
  have hS1:1 ≤ Sof R:=by
    have h:(64:ℝ) ≤ R:=by
      obtain ⟨hu,-,-,hRu⟩:=params hq0 hq4
      linarith
    have:64 ≤ R:=by exact_mod_cast h
    unfold Sof; omega
  have hSpos:(0:ℝ) < Sof R:=by exact_mod_cast hS1
  have hS12:(Sof R:ℝ)*64 ≤ R:=by exact_mod_cast Nat.div_mul_le_self R 64
  have hJ48:(Jof R:ℝ)*256 ≤ R+255:=by
    have:(R+255) / 256*256 ≤ R+255:=Nat.div_mul_le_self _ _
    exact_mod_cast this
  have hNR:((R*Sof R:ℕ):ℝ)=R*Sof R:=by push_cast; ring
  have hNpos:(0:ℝ) < ((R*Sof R:ℕ):ℝ):=by rw [hNR]; positivity
  have hlogfac:Real.log ((R*Sof R).factorial:ℝ) ≤
      (R:ℝ)*Sof R*Real.log ((R*Sof R:ℕ):ℝ):=by
    have h:((R*Sof R).factorial:ℝ) ≤ ((R*Sof R:ℕ):ℝ) ^ (R*Sof R):=by
      exact_mod_cast Nat.factorial_le_pow _
    calc Real.log ((R*Sof R).factorial:ℝ)
        ≤ Real.log (((R*Sof R:ℕ):ℝ) ^ (R*Sof R)):=Real.log_le_log (by positivity) h
      _=(R:ℝ)*Sof R*Real.log ((R*Sof R:ℕ):ℝ):=by
          rw [Real.log_pow,hNR]
  have hlN:Real.log ((R*Sof R:ℕ):ℝ) ≤ 2*Real.log R:=by
    have h:((R*Sof R:ℕ):ℝ) ≤ (R:ℝ) ^ 2:=by
      rw [hNR]
      have:(Sof R:ℝ) ≤ R:=by linarith
      nlinarith
    calc Real.log ((R*Sof R:ℕ):ℝ) ≤ Real.log ((R:ℝ) ^ 2):=Real.log_le_log hNpos h
      _=2*Real.log R:=by rw [Real.log_pow]; norm_num
  have hsumb : ∑ i:Row R,Real.log (rowBound q R i) =
      ((∑ i:Row R,((i.1:ℕ)+(i.2:ℕ)):ℕ):ℝ)*Real.log (Tof q R) +
        (R:ℝ)*Sof R*((Jof R:ℝ)*(Real.log R - Real.log (Tof q R))):=by
    simp only [log_rowBound hq0 hq4,Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul]
    simp [Row,Finset.sum_add_distrib]
    ring
  have hsum2:2*((∑ i:Row R,((i.1:ℕ)+(i.2:ℕ)):ℕ):ℝ) ≤
      (R:ℝ)*Sof R*(R+Sof R):=by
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
abbrev det_eq_one_of_fst_unitriangular {K:Type*} [CommRing K] {R S:ℕ}
    (U:Matrix (Fin R × Fin S) (Fin R × Fin S) K) (hdiag:∀ i,U i i=1)
    (hlow:∀ i j,i ≠ j → ¬ (j.1 < i.1) → U i j=0):U.det=1:=by
  classical
  let e:Fin R × Fin S ≃ Lex (Fin R × Fin S):=toLex
  rw [← det_reindex_self e U]
  have htri:(reindex e e U).IsLowerTriangular:=by
    intro i j hij
    have hij':i < j:=hij
    simp only [reindex_apply,submatrix_apply]
    apply hlow
    · intro h
      exact (ne_of_lt hij') (e.symm.injective h)
    · intro h
      have h1:(ofLex j).1 < (ofLex i).1:=h
      rcases Prod.Lex.lt_iff.mp hij' with h2 | ⟨h2,-⟩
      · exact absurd (h1.trans h2) (lt_irrefl _)
      · exact absurd (h2 ▸ h1) (lt_irrefl _)
  rw [det_of_isLowerTriangular _ htri]
  refine Finset.prod_eq_one fun i _ => ?_
  simp only [reindex_apply,submatrix_apply]
  exact hdiag _
abbrev det_submatrix_mul_of_fst_unitriangular {K:Type*} [CommRing K] {R S:ℕ} {ι:Type*}
    (U:Matrix (Fin R × Fin S) (Fin R × Fin S) K) (hdiag:∀ i,U i i=1)
    (hlow:∀ i j,i ≠ j → ¬ (j.1 < i.1) → U i j=0)
    (M:Matrix (Fin R × Fin S) ι K) (f:Fin R × Fin S → ι) :
    ((U*M).submatrix id f).det=(M.submatrix id f).det:=by
  have h:(U*M).submatrix id f=U*M.submatrix id f:=by
    ext i j
    simp [Matrix.mul_apply]
  rw [h,det_mul,det_eq_one_of_fst_unitriangular U hdiag hlow,one_mul]
abbrev pow_sum_dvd_det {K:Type*} [CommRing K] {m:Type*} [Fintype m] [DecidableEq m]
    (A:Matrix m m K) (x:K) (e:m → ℕ) (h:∀ i j,x ^ e i ∣ A i j) :
    x ^ (∑ i,e i) ∣ A.det:=by
  rw [det_apply]
  refine Finset.dvd_sum fun σ _ => ?_
  rw [Units.smul_def,zsmul_eq_mul]
  apply Dvd.dvd.mul_left
  rw [← Equiv.sum_comp σ e,← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => h (σ i) i
end A004432Det.Divisibility
end
/- ELEM/Divisibility/Rows.lean -/
section
open Polynomial QuadraticAlgebra Finset
namespace A004432Det.Divisibility
section poly
variable {K:Type*} [CommRing K]
abbrev iterate_derivative_add' (k:ℕ) (a b:K[X]) :
    derivative^[k] (a+b)=derivative^[k] a+derivative^[k] b:=by
  simp_rw [← Module.End.pow_apply,map_add]
abbrev pow_dvd_eval_iterate_derivative (p:ℕ) {z t:K} (hz:(p:K) ∣ z ^ p - t) :
    ∀ (h k:ℕ) (G:K[X]),(p:K) ^ h ∣ (derivative^[k] (G*(X ^ p - C t) ^ h)).eval z:=by
  intro h
  induction h with
  | zero => intro k G; simp
  | succ h ih =>
    intro k
    induction k with
    | zero =>
      intro G
      simp only [Function.iterate_zero,id_eq,eval_mul,eval_pow,eval_sub,eval_X,eval_C]
      exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hz _) _
    | succ k ihk =>
      intro G
      have hd:derivative (G*(X ^ p - C t) ^ (h+1)) =
          derivative G*(X ^ p - C t) ^ (h+1) +
            C (p:K)*((G*C ((h+1:ℕ):K)*X ^ (p - 1))*(X ^ p - C t) ^ h):=by
        rw [derivative_mul,derivative_pow,derivative_sub,derivative_X_pow,derivative_C,
          Nat.add_one_sub_one]
        ring
      rw [Function.iterate_succ_apply,hd,iterate_derivative_add',iterate_derivative_C_mul,
        eval_add,eval_mul,eval_C]
      exact dvd_add (ihk _) (by rw [pow_succ']; exact mul_dvd_mul_left _ (ih k _))
abbrev expand_row (p r s h:ℕ) (hph:p*h ≤ r) (t:K) :
    C (t ^ s)*X ^ (r - p*h)*(X ^ p - C t) ^ h =
      ∑ i ∈ range (h+1),C ((-1) ^ i*(h.choose i:K)*t ^ (s+i))*X ^ (r - p*i):=by
  rw [show (X ^ p - C t:K[X]) = -C t+X ^ p by ring,add_pow,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hih:i ≤ h:=Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hpi:p*i ≤ p*h:=Nat.mul_le_mul_left p hih
  have hsplit:r - p*i=(r - p*h)+p*(h - i):=by
    rw [Nat.mul_sub]
    generalize p*i=a at *
    generalize p*h=b at *
    omega
  rw [hsplit]
  simp only [map_mul,map_pow,map_neg,map_one,map_natCast,pow_add,pow_mul]
  ring
abbrev eval_iterate_derivative_row (p r s h k:ℕ) (hph:p*h ≤ r) (z t:K) :
    (derivative^[k] (C (t ^ s)*X ^ (r - p*h)*(X ^ p - C t) ^ h)).eval z =
      ∑ i ∈ range (h+1),(-1) ^ i*(h.choose i:K) *
        (((r - p*i).descFactorial k:ℕ)*z ^ (r - p*i - k)*t ^ (s+i)):=by
  rw [expand_row p r s h hph,iterate_derivative_sum,eval_finsetSum]
  refine sum_congr rfl fun i _ => ?_
  rw [iterate_derivative_C_mul,iterate_derivative_X_pow_eq_natCast_mul,eval_mul,eval_C,
    eval_mul,eval_natCast,eval_pow,eval_X]
  ring
end poly
def hgt (p S r s:ℕ):ℕ:=min (r / p) (S - 1 - s)
abbrev mul_hgt_le (p S r s:ℕ):p*hgt p S r s ≤ r :=
  (Nat.mul_le_mul_left p (min_le_left _ _)).trans (Nat.mul_div_le r p)
def Umat (K:Type*) [CommRing K] (R S p:ℕ):Matrix (Fin R × Fin S) (Fin R × Fin S) K :=
  fun a b =>
    if (a.2:ℕ) ≤ b.2∧(b.2:ℕ) - a.2 ≤ hgt p S a.1 a.2∧(b.1:ℕ)+p*((b.2:ℕ) - a.2)=a.1
    then (-1) ^ ((b.2:ℕ) - a.2)*((hgt p S a.1 a.2).choose ((b.2:ℕ) - a.2):K) else 0
abbrev Umat_diag (K:Type*) [CommRing K] (R S p:ℕ) (a:Fin R × Fin S) :
    Umat K R S p a a=1:=by
  simp [Umat]
abbrev Umat_low (K:Type*) [CommRing K] (R S p:ℕ) (hp:0 < p) (a b:Fin R × Fin S)
    (hab:a ≠ b) (hlt:¬ (b.1 < a.1)):Umat K R S p a b=0:=by
  unfold Umat
  rw [if_neg]
  rintro ⟨h1,-,h3⟩
  rcases Nat.eq_zero_or_pos ((b.2:ℕ) - a.2) with h0 | h0
  · apply hab
    rw [h0,mul_zero,add_zero] at h3
    exact Prod.ext (Fin.ext h3.symm) (Fin.ext (by omega))
  · apply hlt
    have:0 < p*((b.2:ℕ) - a.2):=Nat.mul_pos hp h0
    show (b.1:ℕ) < a.1
    omega
variable (q R:ℕ)
noncomputable def Mtil (p:ℕ):Matrix (Row R) (Col q R) (OK (cq q)):=fun rs zk =>
  (derivative^[zk.2] (C (star (node q R zk.1) ^ (rs.2:ℕ)) *
      X ^ ((rs.1:ℕ) - p*hgt p (Sof R) rs.1 rs.2) *
      (X ^ p - C (star (node q R zk.1))) ^ hgt p (Sof R) rs.1 rs.2)).eval (node q R zk.1)
abbrev sum_fst_Umat_mul (p:ℕ) (rs:Row R) (zk:Col q R) (y:Fin (Sof R)) :
    ∑ x:Fin R,Umat (OK (cq q)) R (Sof R) p rs (x,y)*M q R (x,y) zk =
      if (rs.2:ℕ) ≤ y∧(y:ℕ) - rs.2 ≤ hgt p (Sof R) rs.1 rs.2 then
        (-1) ^ ((y:ℕ) - rs.2)*((hgt p (Sof R) rs.1 rs.2).choose ((y:ℕ) - rs.2):OK (cq q)) *
          ((((rs.1:ℕ) - p*((y:ℕ) - rs.2)).descFactorial zk.2:ℕ) *
            node q R zk.1 ^ ((rs.1:ℕ) - p*((y:ℕ) - rs.2) - zk.2) *
            star (node q R zk.1) ^ (y:ℕ))
      else 0:=by
  obtain ⟨r,s⟩:=rs
  set h:=hgt p (Sof R) r s
  split_ifs with hc
  · have hle:p*((y:ℕ) - s) ≤ r :=
      (Nat.mul_le_mul_left p hc.2).trans (mul_hgt_le p (Sof R) r s)
    have hlt:(r:ℕ) - p*((y:ℕ) - s) < R:=by omega
    rw [sum_eq_single ⟨(r:ℕ) - p*((y:ℕ) - s),hlt⟩]
    · rw [Umat,if_pos ⟨hc.1,hc.2,by simp only; omega⟩]
      rfl
    · intro x _ hx
      rw [Umat,if_neg,zero_mul]
      rintro ⟨-,-,h3⟩
      apply hx
      ext
      simp only at h3 ⊢
      omega
    · simp
  · refine sum_eq_zero fun x _ => ?_
    rw [Umat,if_neg (fun h' => hc ⟨h'.1,h'.2.1⟩),zero_mul]
abbrev Umat_mul_M (p:ℕ):Umat (OK (cq q)) R (Sof R) p*M q R=Mtil q R p:=by
  refine Matrix.ext fun rs zk => ?_
  obtain ⟨r,s⟩:=rs
  set h:=hgt p (Sof R) r s with hh
  rw [Matrix.mul_apply,Fintype.sum_prod_type,sum_comm]
  simp_rw [sum_fst_Umat_mul q R p (r,s) zk]
  rw [Mtil,eval_iterate_derivative_row p r s h zk.2 (mul_hgt_le p (Sof R) r s)]
  set F:ℕ → OK (cq q):=fun y =>
    if (s:ℕ) ≤ y∧y - s ≤ h then
      (-1) ^ (y - s)*(h.choose (y - s):OK (cq q)) *
        ((((r:ℕ) - p*(y - s)).descFactorial zk.2:ℕ) *
          node q R zk.1 ^ ((r:ℕ) - p*(y - s) - zk.2)*star (node q R zk.1) ^ y)
    else 0 with hF
  have hS:(s:ℕ)+(h+1) ≤ Sof R:=by
    have:h ≤ Sof R - 1 - s:=min_le_right _ _
    have:=s.isLt
    omega
  refine (Fin.sum_univ_eq_sum_range F (Sof R)).trans ?_
  have hsub:Ico (s:ℕ) (s+(h+1)) ⊆ range (Sof R):=by
    intro y hy
    simp only [mem_Ico] at hy
    simp only [mem_range]
    omega
  rw [← sum_subset hsub]
  · rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
    refine sum_congr rfl fun i hi => ?_
    have hi':i ≤ h:=Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [hF]
    simp only [Nat.add_sub_cancel_left,le_add_iff_nonneg_right,zero_le,true_and,hi',if_true]
  · intro y _ hy
    simp only [mem_Ico,not_and,not_lt] at hy
    rw [hF]
    simp only
    rw [if_neg]
    rintro ⟨h1,h2⟩
    have:=hy h1
    omega
abbrev minor_eq_det_Mtil {p:ℕ} (hp:0 < p) (f:Row R → Col q R) :
    minor q R f=((Mtil q R p).submatrix id f).det:=by
  rw [minor,← Umat_mul_M q R p,det_submatrix_mul_of_fst_unitriangular _ (Umat_diag _ _ _ p)
    (Umat_low _ _ _ p hp)]
abbrev pow_dvd_minor {p:ℕ} (hp:p.Prime) (hi:IsInert (cq q) p) (f:Row R → Col q R) :
    (p:OK (cq q)) ^ (∑ i:Row R,hgt p (Sof R) i.1 i.2) ∣ minor q R f:=by
  classical
  rw [minor_eq_det_Mtil q R hp.pos]
  refine pow_sum_dvd_det _ _ (fun i:Row R => hgt p (Sof R) i.1 i.2) fun i j => ?_
  exact pow_dvd_eval_iterate_derivative p (frobenius_dvd hp hi _) _ _ _
abbrev pow_two_mul_dvd_norm_minor {p:ℕ} (hp:p.Prime) (hi:IsInert (cq q) p)
    (f:Row R → Col q R) :
    (p:ℤ) ^ (2 * ∑ i:Row R,hgt p (Sof R) i.1 i.2) ∣ QuadraticAlgebra.norm (minor q R f):=by
  obtain ⟨y,hy⟩:=pow_dvd_minor q R hp hi f
  rw [hy,map_mul,map_pow,QuadraticAlgebra.norm_natCast,← pow_mul]
  exact dvd_mul_right _ _
end A004432Det.Divisibility
end
/- ELEM/Divisibility/Count.lean -/
section
open Finset
namespace A004432Det.Divisibility
abbrev two_mul_sum_range_id_real (n:ℕ):2 * ∑ j ∈ range n,(j:ℝ)=n*((n:ℝ) - 1):=by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih]
    push_cast
    ring
abbrev two_mul_sum_min_ge (k S:ℕ) :
    2*(S:ℝ)*k - (k:ℝ) ^ 2 - k ≤ 2 * ∑ j ∈ range S,((min k j:ℕ):ℝ):=by
  rcases le_total S k with hSk | hkS
  · have : ∑ j ∈ range S,((min k j:ℕ):ℝ) = ∑ j ∈ range S,(j:ℝ) :=
      sum_congr rfl fun j hj => by
        rw [min_eq_right (by have:=mem_range.mp hj; omega)]
    rw [this,two_mul_sum_range_id_real]
    have:(S:ℝ) ≤ k:=by exact_mod_cast hSk
    nlinarith
  · rw [← sum_range_add_sum_Ico _ hkS]
    have h1 : ∑ j ∈ range k,((min k j:ℕ):ℝ) = ∑ j ∈ range k,(j:ℝ) :=
      sum_congr rfl fun j hj => by
        rw [min_eq_right (by have:=mem_range.mp hj; omega)]
    have h2 : ∑ j ∈ Ico k S,((min k j:ℕ):ℝ) = ∑ j ∈ Ico k S,(k:ℝ) :=
      sum_congr rfl fun j hj => by
        rw [min_eq_left (mem_Ico.mp hj).1]
    rw [h1,h2,mul_add,two_mul_sum_range_id_real,sum_const,Nat.card_Ico,nsmul_eq_mul,
      Nat.cast_sub hkS]
    ring_nf
    exact le_refl _
abbrev floor_sum_ge (p:ℕ) (hp:0 < p) (R:ℕ) :
    (R:ℝ)*((R:ℝ) - p) ≤ 2*p * ∑ r ∈ range R,((r / p:ℕ):ℝ):=by
  induction R using Nat.strong_induction_on with
  | _ R ih =>
    rcases lt_or_ge R p with hRp | hRp
    · have h0:0 ≤ ∑ r ∈ range R,((r / p:ℕ):ℝ):=sum_nonneg fun _ _ => Nat.cast_nonneg _
      have:((R:ℝ) - p) < 0:=by
        have:(R:ℝ) < p:=by exact_mod_cast hRp
        linarith
      have hR0:(0:ℝ) ≤ R:=Nat.cast_nonneg _
      have hp0:(0:ℝ) ≤ p:=Nat.cast_nonneg _
      nlinarith
    · obtain ⟨m,rfl⟩:=Nat.exists_eq_add_of_le hRp
      have hm:m < p+m:=by omega
      have ihm:=ih m hm
      rw [sum_range_add]
      have hzero : ∑ x ∈ range p,((x / p:ℕ):ℝ)=0 :=
        sum_eq_zero fun x hx => by rw [Nat.div_eq_of_lt (mem_range.mp hx),Nat.cast_zero]
      have hstep:∀ x:ℕ,(((p+x) / p:ℕ):ℝ)=((x / p:ℕ):ℝ)+1:=fun x => by
        rw [add_comm p x,Nat.add_div_right x hp,Nat.cast_add,Nat.cast_one]
      rw [hzero,sum_congr rfl fun x _ => hstep x,sum_add_distrib,sum_const,card_range,
        nsmul_eq_mul,mul_one,Nat.cast_add]
      nlinarith
abbrev sum_range_sq_le (R:ℕ) : ∑ r ∈ range R,((r:ℝ)) ^ 2 ≤ (R:ℝ) ^ 3 / 3:=by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ]
    push_cast
    have:(0:ℝ) ≤ R:=Nat.cast_nonneg _
    nlinarith
abbrev sum_range_le (R:ℕ) : ∑ r ∈ range R,(r:ℝ) ≤ (R:ℝ) ^ 2 / 2:=by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ]
    push_cast
    have:(0:ℝ) ≤ R:=Nat.cast_nonneg _
    nlinarith
abbrev two_mul_sum_hgt_ge (p R S:ℕ) (hp:0 < p) :
    (S:ℝ)*R*(R - p) / p - (R:ℝ) ^ 3 / (3*p ^ 2) - (R:ℝ) ^ 2 / (2*p) ≤
      2 * ∑ i:Fin R × Fin S,(hgt p S i.1 i.2:ℝ):=by
  have hp':(0:ℝ) < p:=by exact_mod_cast hp
  have hrow:∀ r:Fin R,∑ s:Fin S,(hgt p S r s:ℝ) =
      ((∑ j ∈ range S,min ((r:ℕ) / p) j:ℕ):ℝ):=by
    intro r
    rw [← Nat.cast_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun s => hgt p S r s) S]
    exact sum_range_reflect (fun j => min ((r:ℕ) / p) j) S
  have hper:∀ r:ℕ,2*(S:ℝ)*((r / p:ℕ):ℝ) - ((r:ℝ) / p) ^ 2 - (r:ℝ) / p ≤
      2*((∑ j ∈ range S,min (r / p) j:ℕ):ℝ):=by
    intro r
    have hk0:(0:ℝ) ≤ ((r / p:ℕ):ℝ):=Nat.cast_nonneg _
    have hk:((r / p:ℕ):ℝ) ≤ (r:ℝ) / p:=Nat.cast_div_le
    generalize r / p=k at hk hk0 ⊢
    have h1:=two_mul_sum_min_ge k S
    rw [Nat.cast_sum]
    nlinarith
  rw [Fintype.sum_prod_type]
  simp_rw [hrow]
  rw [Fin.sum_univ_eq_sum_range (fun r => ((∑ j ∈ range S,min (r / p) j:ℕ):ℝ)) R]
  have hfl:(R:ℝ)*(R - p) ≤ 2*p * ∑ r ∈ range R,((r / p:ℕ):ℝ) :=
    floor_sum_ge p hp R
  have hsum:=sum_le_sum fun r (_:r ∈ range R) => hper r
  rw [← mul_sum] at hsum
  have e1 : ∑ r ∈ range R,(2*(S:ℝ)*((r / p:ℕ):ℝ) - ((r:ℝ) / p) ^ 2 - (r:ℝ) / p) =
      2*S * ∑ r ∈ range R,((r / p:ℕ):ℝ) - (∑ r ∈ range R,(r:ℝ) ^ 2) / p ^ 2 -
        (∑ r ∈ range R,(r:ℝ)) / p:=by
    rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,sum_div,sum_div]
    simp only [div_pow]
  rw [e1] at hsum
  have a1:(S:ℝ)*R*(R - p) / p ≤ 2*S * ∑ r ∈ range R,((r / p:ℕ):ℝ):=by
    rw [div_le_iff₀ hp']
    have:(0:ℝ) ≤ S:=Nat.cast_nonneg _
    nlinarith
  have a2:(∑ r ∈ range R,(r:ℝ) ^ 2) / p ^ 2 ≤ (R:ℝ) ^ 3 / (3*p ^ 2):=by
    rw [show (R:ℝ) ^ 3 / (3*p ^ 2)=(R:ℝ) ^ 3 / 3 / p ^ 2 by ring]
    exact div_le_div_of_nonneg_right (sum_range_sq_le R) (by positivity)
  have a3:(∑ r ∈ range R,(r:ℝ)) / p ≤ (R:ℝ) ^ 2 / (2*p):=by
    rw [show (R:ℝ) ^ 2 / (2*p)=(R:ℝ) ^ 2 / 2 / p by ring]
    exact div_le_div_of_nonneg_right (sum_range_le R) hp'.le
  linarith
end A004432Det.Divisibility
end
/- ELEM/Primes/Numerics.lean -/
section
namespace A004432Det.Primes
open Real
abbrev log_four_eq:log 4=2*log 2:=by
  rw [show (4:ℝ)=2 ^ 2 by norm_num,Real.log_pow]
  norm_num
abbrev log_four_lt_three_halves:log 4 < 3 / 2:=by
  rw [log_four_eq]
  linarith [log_two_lt_d9]
abbrev log_three_lt:log 3 < 5 / 3*log 2:=by
  have h:log ((3:ℝ) ^ 3) < log ((2:ℝ) ^ 5) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow,Real.log_pow] at h
  push_cast at h
  linarith
abbrev log_five_lt:log 5 < 7 / 3*log 2:=by
  have h:log ((5:ℝ) ^ 3) < log ((2:ℝ) ^ 7) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow,Real.log_pow] at h
  push_cast at h
  linarith
abbrev three_halves_lt_log_seven:3 / 2 < log 7:=by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h3:exp 3 < 49:=by
    have he:exp 3=exp 1 ^ 3:=by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [he]
    have h1:=exp_one_lt_d9
    have h0:=(exp_pos 1).le
    calc exp 1 ^ 3 < (2.7182818286:ℝ) ^ 3:=by gcongr
      _ < 49:=by norm_num
  have hsq:exp (3 / 2) ^ 2=exp 3:=by
    rw [← Real.exp_nat_mul]
    norm_num
  nlinarith [exp_pos (3 / 2)]
end A004432Det.Primes
end
/- ELEM/Primes/Theta.lean -/
section
namespace A004432Det.Primes
open Real Finset
abbrev theta_lt_three_halves_mul {x:ℝ} (hx:0 < x):Chebyshev.theta x < 3 / 2*x :=
  (Chebyshev.theta_le_log4_mul_x hx.le).trans_lt
    (mul_lt_mul_of_pos_right log_four_lt_three_halves hx)
abbrev sum_log_le_theta {s:Finset ℕ} {n:ℕ} (hs:s ⊆ Nat.primesLE n) :
    ∑ p ∈ s,log (p:ℝ) ≤ Chebyshev.theta n:=by
  rw [Chebyshev.theta_eq_sum_primesLE_log]
  exact sum_le_sum_of_subset_of_nonneg hs fun p _ _ => log_natCast_nonneg p
abbrev sum_log_lt_three_halves_mul {s:Finset ℕ} {n:ℕ} (hs:s ⊆ Nat.primesLE n)
    (hn:0 < n) : ∑ p ∈ s,log (p:ℝ) < 3 / 2*n :=
  (sum_log_le_theta hs).trans_lt (theta_lt_three_halves_mul (by exact_mod_cast hn))
end A004432Det.Primes
end
/- ELEM/Primes/SumLogDivSq.lean -/
section
namespace A004432Det.Primes
open Real Finset
noncomputable def sumLogDivSqBound:ℝ :=
  log 2 / 4+log 3 / 9+log 5 / 25+(log 5+1) / 10
abbrev sumLogDivSqBound_lt:sumLogDivSqBound < 2 / 3:=by
  unfold sumLogDivSqBound
  linarith [log_three_lt,log_five_lt,log_two_lt_d9]
abbrev two_mul_log_div_sq_le {n:ℝ} (hn:7 ≤ n) :
    2*(log n / n ^ 2) ≤ (log (n - 2)+1) / (n - 2) - (log n+1) / n:=by
  have ha:0 < n - 2:=by linarith
  have hn0:0 < n:=by linarith
  have h1:(n - 2)*log n - 2 ≤ (n - 2)*log (n - 2):=by
    have h:=Real.log_le_sub_one_of_pos (div_pos hn0 ha)
    rw [Real.log_div hn0.ne' ha.ne'] at h
    have h':n / (n - 2) - 1=2 / (n - 2):=by field_simp; ring
    rw [h'] at h
    have h'':=mul_le_mul_of_nonneg_left h ha.le
    rw [mul_div_cancel₀ _ ha.ne'] at h''
    nlinarith
  have hl:3 / 2 ≤ log n :=
    (three_halves_lt_log_seven.trans_le (Real.log_le_log (by norm_num) hn)).le
  have h2:n ≤ (n - 2)*log n:=by nlinarith
  have key:(n - 2)*((n - 2)*(2*log n+(log n+1)*n)) ≤
      (n - 2)*((log (n - 2)+1)*n ^ 2):=by
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg n)]
  have key':(n - 2)*(2*log n+(log n+1)*n) ≤ (log (n - 2)+1)*n ^ 2 :=
    le_of_mul_le_mul_left key ha
  have hq:(2*log n+(log n+1)*n) / n ^ 2 ≤ (log (n - 2)+1) / (n - 2):=by
    rw [div_le_div_iff₀ (by positivity) ha]
    linarith
  have he:(2*log n+(log n+1)*n) / n ^ 2=2*(log n / n ^ 2)+(log n+1) / n:=by
    field_simp
  linarith
abbrev sum_odd_tail_le (K:ℕ) :
    ∑ k ∈ range K,log ((2*k+7:ℕ):ℝ) / ((2*k+7:ℕ):ℝ) ^ 2 ≤
      (log 5+1) / 10:=by
  set G:ℕ → ℝ:=fun k => (log ((2*k+5:ℕ):ℝ)+1) / ((2*k+5:ℕ):ℝ) with hG
  have hstep:∀ k,2*(log ((2*k+7:ℕ):ℝ) / ((2*k+7:ℕ):ℝ) ^ 2) ≤
      G k - G (k+1):=by
    intro k
    have h7:(7:ℝ) ≤ ((2*k+7:ℕ):ℝ):=by push_cast; linarith [k.cast_nonneg (α:=ℝ)]
    have h:=two_mul_log_div_sq_le h7
    have e1:((2*k+7:ℕ):ℝ) - 2=((2*k+5:ℕ):ℝ):=by push_cast; ring
    have e2:((2*(k+1)+5:ℕ):ℝ)=((2*k+7:ℕ):ℝ):=by push_cast; ring
    rw [e1] at h
    simp only [hG,e2]
    exact h
  have htel:=Finset.sum_range_sub' G K
  have hGK:0 ≤ G K:=by
    simp only [hG]
    have:(1:ℝ) ≤ ((2*K+5:ℕ):ℝ):=by push_cast; linarith [K.cast_nonneg (α:=ℝ)]
    exact div_nonneg (by linarith [Real.log_nonneg this]) (by linarith)
  have hG0:G 0=(log 5+1) / 5:=by norm_num [hG]
  have hsum:=Finset.sum_le_sum fun k (_:k ∈ range K) => hstep k
  rw [← Finset.mul_sum,htel,hG0] at hsum
  linarith
abbrev sum_log_div_sq_le {s:Finset ℕ} (hs:∀ p ∈ s,p.Prime) :
    ∑ p ∈ s,log (p:ℝ) / (p:ℝ) ^ 2 ≤ sumLogDivSqBound:=by
  set f:ℕ → ℝ:=fun p => log (p:ℝ) / (p:ℝ) ^ 2 with hf
  have hf0:∀ p,0 ≤ f p:=fun p => div_nonneg (log_natCast_nonneg p) (sq_nonneg _)
  set K:=s.sup id+1
  set img:=(range K).image (fun k => 2*k+7)
  have hsub:s ⊆ {2,3,5} ∪ img:=by
    intro p hp
    have hpp:=hs p hp
    have hle:p ≤ s.sup id:=Finset.le_sup (f:=id) hp
    rcases hpp.eq_two_or_odd' with h2 | hodd
    · simp [h2]
    · by_cases h35:p=3∨p=5
      · rcases h35 with h | h <;> simp [h]
      · have h7:7 ≤ p:=by
          have h2le:=hpp.two_le
          obtain ⟨j,hj⟩:=hodd
          push Not at h35
          have h4:p ≠ 4:=by omega
          have h6:p ≠ 6:=by omega
          omega
        apply Finset.mem_union_right
        simp only [img,Finset.mem_image,Finset.mem_range]
        obtain ⟨j,hj⟩:=hodd
        refine ⟨(p - 7) / 2,by omega,by omega⟩
  have hdisj:Disjoint ({2,3,5}:Finset ℕ) img:=by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [img,Finset.mem_image] at hb
    obtain ⟨k,_,rfl⟩:=hb
    simp at ha
  have hinj:Set.InjOn (fun k => 2*k+7) (range K:Set ℕ):=by
    intro a _ b _ h
    simp only at h
    omega
  calc ∑ p ∈ s,f p ≤ ∑ p ∈ {2,3,5} ∪ img,f p :=
        sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hf0 p
    _ = ∑ p ∈ ({2,3,5}:Finset ℕ),f p + ∑ p ∈ img,f p:=sum_union hdisj
    _=(log 2 / 4+log 3 / 9+log 5 / 25) +
          ∑ k ∈ range K,log ((2*k+7:ℕ):ℝ) / ((2*k+7:ℕ):ℝ) ^ 2:=by
        rw [sum_image hinj]
        simp only [hf]
        norm_num
        ring
    _ ≤ (log 2 / 4+log 3 / 9+log 5 / 25)+(log 5+1) / 10:=by
        linarith [sum_odd_tail_le K]
    _=sumLogDivSqBound:=by unfold sumLogDivSqBound; ring
abbrev sum_log_div_sq_lt_two_thirds {s:Finset ℕ} (hs:∀ p ∈ s,p.Prime) :
    ∑ p ∈ s,log (p:ℝ) / (p:ℝ) ^ 2 < 2 / 3 :=
  (sum_log_div_sq_le hs).trans_lt sumLogDivSqBound_lt
abbrev tail64 (K:ℕ) :
    ∑ k ∈ range K,log ((2*k+65:ℕ):ℝ) / ((2*k+65:ℕ):ℝ) ^ 2 ≤
      (log 63+1) / 126:=by
  set G:ℕ → ℝ:=fun k => (log ((2*k+63:ℕ):ℝ)+1) / ((2*k+63:ℕ):ℝ) with hG
  have hstep:∀ k,2*(log ((2*k+65:ℕ):ℝ) / ((2*k+65:ℕ):ℝ) ^ 2) ≤
      G k - G (k+1):=by
    intro k
    have h7:(7:ℝ) ≤ ((2*k+65:ℕ):ℝ):=by push_cast; linarith [k.cast_nonneg (α:=ℝ)]
    have h:=two_mul_log_div_sq_le h7
    have e1:((2*k+65:ℕ):ℝ) - 2=((2*k+63:ℕ):ℝ):=by push_cast; ring
    have e2:((2*(k+1)+63:ℕ):ℝ)=((2*k+65:ℕ):ℝ):=by push_cast; ring
    rw [e1] at h
    simp only [hG,e2]
    exact h
  have htel:=Finset.sum_range_sub' G K
  have hGK:0 ≤ G K:=by
    simp only [hG]
    have:(1:ℝ) ≤ ((2*K+63:ℕ):ℝ):=by push_cast; linarith [K.cast_nonneg (α:=ℝ)]
    exact div_nonneg (by linarith [Real.log_nonneg this]) (by linarith)
  have hG0:G 0=(log 63+1) / 63:=by norm_num [hG]
  have hsum:=Finset.sum_le_sum fun k (_:k ∈ range K) => hstep k
  rw [← Finset.mul_sum,htel,hG0] at hsum
  linarith
abbrev large_primes {P:Finset ℕ} (hp:∀ p ∈ P,p.Prime) (hb:∀ p ∈ P,64<p) :
    ∑ p ∈ P,log (p:ℝ) / (p:ℝ) ^ 2 < 1 / 24:=by
  let a:=range (P.sup id+1)
  have s:P ⊆ a.image (fun k => 2*k+65):=by
    intro p h
    have l:p ≤ P.sup id:=Finset.le_sup (f:=id) h
    have:=hb p h
    rcases (hp p h).eq_two_or_odd' with r|⟨j,e⟩
    · omega
    exact mem_image.mpr ⟨(p-65)/2,mem_range.mpr (by omega),by omega⟩
  have i:Set.InjOn (fun k => 2*k+65) (a:Set ℕ):=by intro x _ y _ h;simp only at h;omega
  apply lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg s
    (fun p _ _ => div_nonneg (log_natCast_nonneg _) (sq_nonneg _)))
  rw [sum_image i]
  apply (tail64 _).trans_lt
  have g:=log_le_log (by norm_num:(0:ℝ)<63) (show (63:ℝ)≤2^6 by norm_num)
  rw [log_pow] at g
  norm_num at g
  linarith [log_two_lt_d9]
end A004432Det.Primes
end
/- ELEM/Divisibility/Main.lean -/
section
open Finset Real
namespace A004432Det.Divisibility
abbrev norm_pos_of_ne_zero {c:ℕ} (hc:1 ≤ c) {z:OK c} (hz:z ≠ 0) :
    0 < QuadraticAlgebra.norm z:=by
  rw [QuadraticAlgebra.norm_def]
  have hc':(1:ℤ) ≤ c:=by exact_mod_cast hc
  rcases eq_or_ne z.im 0 with him | him
  · have hre:z.re ≠ 0:=by
      intro hre
      exact hz (QuadraticAlgebra.ext hre him)
    rw [him]
    simp only [mul_zero,sub_zero,add_zero]
    exact mul_self_pos.mpr hre
  · have h1:0 < z.im*z.im:=mul_self_pos.mpr him
    have hcpos:(0:ℤ) < c:=by omega
    nlinarith only [mul_pos hcpos h1,sq_nonneg z.re]
variable (q R:ℕ)
abbrev divisibility_of_subset (hq:AnalyticSetting q) (hq4:64*q < R)
    (f:Row R → Col q R) (hf:minor q R f ≠ 0) (P:Finset ℕ) (hPR:P ⊆ Nat.primesLE R)
    (hPi:∀ p ∈ P,IsInert (cq q) p) (h3:∀ p ∈ P,64<p) :
    (∑ p ∈ P,Real.log p / p) - (∑ p ∈ P,Real.log p / p) / (2*Sof R) - 5/2 ≤
      Real.log (Delta q R f) / ((R:ℝ) ^ 2*Sof R):=by
  classical
  have hPp:∀ p ∈ P,p.Prime:=fun p hp => Nat.prime_of_mem_primesLE (hPR hp)
  have hR:4096 ≤ R:=by
    have h1:32768 ≤ q:=hq.large
    omega
  have hS0:0 < Sof R:=by unfold Sof; omega
  have hS13:R ≤ 65*Sof R:=by unfold Sof; omega
  set S:=Sof R with hSdef
  set H:ℕ → ℕ:=fun p => ∑ i:Row R,hgt p (Sof R) i.1 i.2 with hH
  set N:=QuadraticAlgebra.norm (minor q R f) with hN
  have hc:1 ≤ cq q:=by unfold cq; have:=hq.large; omega
  have hNpos:0 < N:=norm_pos_of_ne_zero hc hf
  have hdvd : ∏ p ∈ P,(p:ℤ) ^ (2*H p) ∣ N:=by
    refine Finset.prod_dvd_of_coprime ?_ fun p hp => pow_two_mul_dvd_norm_minor q R (hPp p hp)
      (hPi p hp) f
    intro p hp p' hp' hne
    exact (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (hPp p hp) (hPp p' hp')).mpr hne)).pow
  have hle : ∏ p ∈ P,(p:ℤ) ^ (2*H p) ≤ N:=Int.le_of_dvd hNpos hdvd
  have hpow:∀ p ∈ P,(0:ℝ) < (p:ℝ) ^ (2*H p):=fun p hp =>
    pow_pos (by exact_mod_cast (hPp p hp).pos) _
  have hlog : ∑ p ∈ P,2*(H p:ℝ)*Real.log p ≤ Real.log (Delta q R f):=by
    have e : ∑ p ∈ P,2*(H p:ℝ)*Real.log p=Real.log (∏ p ∈ P,(p:ℝ) ^ (2*H p)):=by
      rw [Real.log_prod (fun p hp => (hpow p hp).ne')]
      refine sum_congr rfl fun p _ => ?_
      rw [Real.log_pow]
      push_cast
      ring
    rw [e,Delta]
    refine Real.log_le_log (prod_pos hpow) ?_
    rw [← hN]
    exact_mod_cast hle
  have hR0:(0:ℝ) < R:=by exact_mod_cast (show 0 < R by omega)
  have hSr:(0:ℝ) < S:=by exact_mod_cast hS0
  have hterm:∀ p ∈ P,
      (S:ℝ)*R ^ 2*(Real.log p / p) - S*R*Real.log p - (R:ℝ) ^ 3 / 3*(Real.log p / p ^ 2)
        - (R:ℝ) ^ 2 / 2*(Real.log p / p) ≤ 2*(H p:ℝ)*Real.log p:=by
    intro p hp
    have hp0:(0:ℝ) < p:=by exact_mod_cast (hPp p hp).pos
    have hlogp:0 ≤ Real.log p:=Real.log_nonneg (by exact_mod_cast (hPp p hp).one_lt.le)
    have h13:=two_mul_sum_hgt_ge p R S (hPp p hp).pos
    have hHc:(H p:ℝ) = ∑ i:Fin R × Fin S,(hgt p S i.1 i.2:ℝ):=by
      rw [hH]
      push_cast
      rfl
    rw [← hHc] at h13
    have e:(S:ℝ)*R ^ 2*(Real.log p / p) - S*R*Real.log p -
        (R:ℝ) ^ 3 / 3*(Real.log p / p ^ 2) - (R:ℝ) ^ 2 / 2*(Real.log p / p) =
        ((S:ℝ)*R*(R - p) / p - (R:ℝ) ^ 3 / (3*p ^ 2) - (R:ℝ) ^ 2 / (2*p)) *
          Real.log p:=by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right h13 hlogp
  have hsum:=sum_le_sum hterm
  rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,
    ← mul_sum] at hsum
  have hθ : ∑ p ∈ P,Real.log p < 3 / 2*R :=
    A004432Det.Primes.sum_log_lt_three_halves_mul hPR (by omega)
  have hB : ∑ p ∈ P,Real.log p / (p:ℝ) ^ 2 < 1 / 24:=A004432Det.Primes.large_primes hPp h3
  have hI:0 ≤ ∑ p ∈ P,Real.log p / p:=sum_nonneg fun p hp =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast (hPp p hp).one_lt.le)) (Nat.cast_nonneg _)
  set I := ∑ p ∈ P,Real.log p / p
  set θ := ∑ p ∈ P,Real.log p
  set B := ∑ p ∈ P,Real.log p / (p:ℝ) ^ 2
  have t1:(S:ℝ)*R*θ ≤ S*R*(3 / 2*R) :=
    mul_le_mul_of_nonneg_left hθ.le (by positivity)
  have t2:(R:ℝ) ^ 3 / 3*B ≤ (R:ℝ) ^ 3 / 3*(1 / 24) :=
    mul_le_mul_of_nonneg_left hB.le (by positivity)
  have t3:(R:ℝ) ^ 3 ≤ (R:ℝ) ^ 2*(65*S):=by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hS13) (by positivity)
  rw [le_div_iff₀ (by positivity)]
  have e:(I - I / (2*S) - 5/2)*((R:ℝ) ^ 2*S) =
      S*R ^ 2*I - (R:ℝ) ^ 2 / 2*I - 5/2*R ^ 2*S:=by
    field_simp
  rw [e]
  nlinarith
end A004432Det.Divisibility
namespace A004432Det
abbrev divisibilityBound:DivisibilityBound:=by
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
abbrev log_factorial_eq_sum (m:ℕ) :
    log ((m !:ℕ):ℝ) = ∑ p ∈ primesLE m,((m !).factorization p:ℝ)*log (p:ℝ):=by
  rw [Real.log_nat_eq_sum_factorization]
  refine Finsupp.sum_of_support_subset _ ?_ _ (fun p _ => by simp)
  intro p hp
  rw [Nat.support_factorization,Nat.mem_primeFactors] at hp
  exact mem_primesLE.mpr ⟨(Nat.Prime.dvd_factorial hp.1).mp hp.2.1,hp.1⟩
abbrev factorization_factorial_mul_le {p:ℕ} (hp:p.Prime) (m:ℕ) :
    (p - 1)*(m !).factorization p ≤ m:=by
  have:=Fact.mk hp
  rw [Nat.factorization_def _ hp,sub_one_mul_padicValNat_factorial]
  exact Nat.sub_le _ _
abbrev div_le_factorization_factorial {p:ℕ} (hp:p.Prime) (m:ℕ) :
    m / p ≤ (m !).factorization p:=by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hb:Nat.log p m < m+1:=Nat.lt_succ_of_lt (Nat.log_lt_self p hm.ne')
  rw [Nat.factorization_factorial hp hb]
  have h1:1 ∈ Ico 1 (m+1):=by simp; omega
  have:=Finset.single_le_sum (f:=fun i => m / p ^ i) (fun _ _ => Nat.zero_le _) h1
  simpa using this
abbrev factorization_factorial_mul_log_le {p:ℕ} (hp:p.Prime) (m:ℕ) :
    ((m !).factorization p:ℝ)*log (p:ℝ) ≤
      m*(log (p:ℝ) / p)+2*m*(log (p:ℝ) / (p:ℝ) ^ 2):=by
  have hp2:(2:ℝ) ≤ p:=by exact_mod_cast hp.two_le
  have hp1:(0:ℝ) < (p:ℝ) - 1:=by linarith
  have hl:0 ≤ log (p:ℝ):=log_natCast_nonneg p
  have hv:((p:ℝ) - 1)*((m !).factorization p:ℝ) ≤ m:=by
    have:=(Nat.cast_le (α:=ℝ)).mpr (factorization_factorial_mul_le hp m)
    rwa [Nat.cast_mul,Nat.cast_sub hp.one_le,Nat.cast_one] at this
  have hdiv:((m !).factorization p:ℝ) ≤ m / ((p:ℝ) - 1):=by
    rw [le_div_iff₀ hp1]; linarith
  have hfrac:(m:ℝ) / ((p:ℝ) - 1) ≤ m / p+2*m / (p:ℝ) ^ 2:=by
    have hm:(0:ℝ) ≤ m:=m.cast_nonneg
    have hp0:(0:ℝ) < p:=by linarith
    rw [div_add_div _ _ hp0.ne' (by positivity),div_le_div_iff₀ hp1 (by positivity)]
    nlinarith [mul_nonneg hm (sub_nonneg.mpr hp2),mul_nonneg (mul_nonneg hm hp0.le)
      (sub_nonneg.mpr hp2)]
  calc ((m !).factorization p:ℝ)*log (p:ℝ) ≤ (m / p+2*m / (p:ℝ) ^ 2)*log p :=
        mul_le_mul_of_nonneg_right (hdiv.trans hfrac) hl
    _=m*(log (p:ℝ) / p)+2*m*(log (p:ℝ) / (p:ℝ) ^ 2):=by ring
abbrev mul_log_div_sub_le {p:ℕ} (hp:p.Prime) (m:ℕ) :
    m*(log (p:ℝ) / p) - log (p:ℝ) ≤ ((m !).factorization p:ℝ)*log (p:ℝ):=by
  have hp0:(0:ℝ) < p:=by exact_mod_cast hp.pos
  have hl:0 ≤ log (p:ℝ):=log_natCast_nonneg p
  have hfl:(m:ℝ) / p - 1 ≤ ((m / p:ℕ):ℝ):=by
    rw [← Nat.floor_div_eq_div (K:=ℝ)]
    exact (Nat.sub_one_lt_floor _).le
  have hv:(m:ℝ) / p - 1 ≤ ((m !).factorization p:ℝ) :=
    hfl.trans (by exact_mod_cast div_le_factorization_factorial hp m)
  calc m*(log (p:ℝ) / p) - log (p:ℝ)=((m:ℝ) / p - 1)*log p:=by ring
    _ ≤ ((m !).factorization p:ℝ)*log (p:ℝ):=mul_le_mul_of_nonneg_right hv hl
abbrev mul_log_sub_le_log_factorial (m:ℕ) :
    (m:ℝ)*log m - m ≤ log ((m !:ℕ):ℝ):=by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm0:(0:ℝ) < m:=by exact_mod_cast hm
  have hf0:(0:ℝ) < (m !:ℕ):=by exact_mod_cast m.factorial_pos
  have h:=Real.pow_div_factorial_le_exp (m:ℝ) hm0.le m
  have h':=Real.log_le_log (by positivity) h
  rw [Real.log_exp,Real.log_div (by positivity) hf0.ne',Real.log_pow] at h'
  linarith
abbrev log_factorial_le_mul_log (m:ℕ):log ((m !:ℕ):ℝ) ≤ m*log m:=by
  have hf0:(0:ℝ) < (m !:ℕ):=by exact_mod_cast m.factorial_pos
  have h:((m !:ℕ):ℝ) ≤ (m:ℝ) ^ m:=by exact_mod_cast Nat.factorial_le_pow m
  have:=Real.log_le_log hf0 h
  rwa [Real.log_pow] at this
abbrev log_sub_lt_sum_log_div {m:ℕ} (hm:1 ≤ m) :
    log (m:ℝ) - 7 / 3 < ∑ p ∈ primesLE m,log (p:ℝ) / p:=by
  have hm0:(0:ℝ) < m:=by exact_mod_cast hm
  have hB:=sum_log_div_sq_lt_two_thirds (s:=primesLE m) fun p hp => prime_of_mem_primesLE hp
  have hsum:log ((m !:ℕ):ℝ) ≤
      m * ∑ p ∈ primesLE m,log (p:ℝ) / p +
        2*m * ∑ p ∈ primesLE m,log (p:ℝ) / (p:ℝ) ^ 2:=by
    rw [log_factorial_eq_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun p hp =>
      factorization_factorial_mul_log_le (prime_of_mem_primesLE hp) m
  have hlow:=mul_log_sub_le_log_factorial m
  have:(m:ℝ)*(log m - 7 / 3) < m * ∑ p ∈ primesLE m,log (p:ℝ) / p:=by
    nlinarith
  exact lt_of_mul_lt_mul_left this hm0.le
abbrev sum_log_div_lt_log_add {m:ℕ} (hm:1 ≤ m) :
    ∑ p ∈ primesLE m,log (p:ℝ) / p < log (m:ℝ)+3 / 2:=by
  have hm0:(0:ℝ) < m:=by exact_mod_cast hm
  have hθ:=sum_log_lt_three_halves_mul (s:=primesLE m) (n:=m) (subset_refl _) hm
  have hsum:m * ∑ p ∈ primesLE m,log (p:ℝ) / p - ∑ p ∈ primesLE m,log (p:ℝ) ≤
      log ((m !:ℕ):ℝ):=by
    rw [log_factorial_eq_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun p hp => mul_log_div_sub_le (prime_of_mem_primesLE hp) m
  have hup:=log_factorial_le_mul_log m
  have:(m:ℝ) * ∑ p ∈ primesLE m,log (p:ℝ) / p < m*(log m+3 / 2):=by
    nlinarith
  exact lt_of_mul_lt_mul_left this hm0.le
abbrev sum_Ioc_eq_sub {m n:ℕ} (hmn:m ≤ n) :
    ∑ p ∈ (Ioc m n).filter Nat.Prime,log (p:ℝ) / p =
      ∑ p ∈ primesLE n,log (p:ℝ) / p - ∑ p ∈ primesLE m,log (p:ℝ) / p:=by
  rw [eq_sub_iff_add_eq,← Finset.sum_filter_add_sum_filter_not (primesLE n) (fun p => m < p)]
  congr 2
  · ext p
    by_cases hp:p.Prime <;> simp only [mem_filter,mem_Ioc,mem_primesLE,hp,and_true,
      and_false,false_and]
    omega
  · ext p
    by_cases hp:p.Prime <;> simp only [mem_filter,mem_primesLE,not_lt,hp,and_true,
      and_false,false_and]
    omega
abbrev log_sub_log_sub_lt_sum_Ioc {m n:ℕ} (hm:1 ≤ m) (hmn:m ≤ n) :
    log (n:ℝ) - log (m:ℝ) - 23 / 6 < ∑ p ∈ (Ioc m n).filter Nat.Prime,log (p:ℝ) / p:=by
  rw [sum_Ioc_eq_sub hmn]
  linarith [log_sub_lt_sum_log_div (hm.trans hmn),sum_log_div_lt_log_add hm]
abbrev sum_log_div_lt_log_add_of_subset {s:Finset ℕ} {n:ℕ} (hs:s ⊆ primesLE n)
    (hn:1 ≤ n) : ∑ p ∈ s,log (p:ℝ) / p < log (n:ℝ)+3 / 2 :=
  (sum_le_sum_of_subset_of_nonneg hs fun p _ _ =>
    div_nonneg (log_natCast_nonneg p) p.cast_nonneg).trans_lt (sum_log_div_lt_log_add hn)
end A004432Det.Primes
end
/- ELEM/Primes/LemmaTwo.lean -/
section
namespace A004432Det.Primes
abbrev lemmaTwoTheta:A004432Det.LemmaTwoTheta:=fun _ hx =>
  theta_lt_three_halves_mul (by linarith)
abbrev lemmaTwoA:A004432Det.LemmaTwoA:=fun _ hm =>
  ⟨log_sub_lt_sum_log_div (by omega),sum_log_div_lt_log_add (by omega)⟩
end A004432Det.Primes
end
namespace A004432Det
/-- The determinant upper bound on the total inert weight uses only a
large multiple of four and one inert auxiliary prime. -/
abbrev inert_weight_bound {n R:ℕ} (hn:8192 ≤ n) (hR:R.Prime)
    (hi:IsInert n R) (hlo:64*(4*n) < R) (hhi:R ≤ (4*n)^5) :
    Iinert (4*n) R-Iinert (4*n) R/(2*(Sof R:ℝ))-5/2 ≤
      131/256*Real.log R+129/512*Real.log (4*n:ℕ)+129/128*Real.log 2+6*Real.log R/R:=by
  have hq:AnalyticSetting (4*n):=⟨by omega,dvd_mul_right _ _⟩
  have he:IsInert (cq (4*n)) R:=by simpa [cq] using hi
  obtain ⟨f,hf⟩:=nonvanishing _ _ hq hR he hlo hhi
  exact (divisibilityBound _ _ hq hR he hlo hhi f hf).trans (Size.sizeBound _ _ hq hR he hlo hhi f hf)
end A004432Det
namespace A004432Spacing
open Real Finset MeasureTheory
private abbrev rd {x:ℝ} (hx:0 < x) :
    HasDerivAt (fun t:ℝ => log t/t) ((1-log x)/x^2) x:=by
  simpa only [inv_mul_cancel₀ hx.ne',mul_one] using
    (Real.hasDerivAt_log hx.ne').fun_div (hasDerivAt_id' x) hx.ne'
lemma root_weight (v:ℕ → ℝ) (hv:∀ p,0 ≤ v p) {a b A B:ℝ}
    (hA:0 ≤ A) (ha:exp 1 ≤ a) (hab:a ≤ b)
    (hN:∀ t ∈ Set.Icc a b,∑ k ∈ Icc 0 ⌊t⌋₊,v k ≤ A*√t+B*t) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,(log (k:ℝ)/k)*v k ≤
      A*(2*(log a+1)/√a)+B*(log a+(log b^2-log a^2)/2):=by
  let f (t:ℝ):=log t/t
  let N (t:ℝ) := ∑ k ∈ Icc 0 ⌊t⌋₊,v k
  let G (t:ℝ):=A*√t+B*t
  let H (t:ℝ):=A*(2*(log t+1)/√t)+B*(log t-log t^2/2)
  have ha0:=(exp_pos 1).trans_le ha
  have hloga:1 ≤ log a:=by
    simpa only [log_exp] using log_le_log (exp_pos 1) ha
  have hpos (t:ℝ) (ht:t ∈ Set.Icc a b):0 < t:=ha0.trans_le ht.1
  have hdiff (t:ℝ) (ht:t ∈ Set.Icc a b):DifferentiableAt ℝ f t :=
    (rd (hpos t ht)).differentiableAt
  have hdf (t:ℝ) (ht:t ∈ Set.Icc a b):deriv f t=(1-log t)/t^2 :=
    (rd (hpos t ht)).deriv
  have hcont:ContinuousOn (fun t:ℝ => (1-log t)/t^2) (Set.Icc a b):=by
    refine ContinuousOn.div (continuousOn_const.sub (Real.continuousOn_log.mono fun t ht => ?_))
      (continuousOn_pow 2) fun t ht => (pow_pos (hpos t ht) 2).ne'
    exact (hpos t ht).ne'
  have hfint:IntegrableOn (deriv f) (Set.Icc a b) :=
    hcont.integrableOn_Icc.congr_fun (fun t ht => (hdf t ht).symm) measurableSet_Icc
  have hGcont:ContinuousOn G (Set.Icc a b):=by dsimp [G]; fun_prop
  have hGint:IntegrableOn (fun t => deriv f t*G t) (Set.Icc a b) :=
    (hcont.mul hGcont).integrableOn_Icc.congr_fun (fun t ht => by rw [hdf t ht]; rfl) measurableSet_Icc
  have hNint:IntegrableOn (fun t => deriv f t*N t) (Set.Icc a b) :=
    integrableOn_mul_sum_Icc v ha0.le hfint
  have hmono : ∫ t in Set.Ioc a b,deriv f t*G t ≤ ∫ t in Set.Ioc a b,deriv f t*N t:=by
    refine setIntegral_mono_on (hGint.mono_set Set.Ioc_subset_Icc_self)
      (hNint.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc fun t ht => ?_
    have hmem:t ∈ Set.Icc a b:=⟨ht.1.le,ht.2⟩
    have hneg:deriv f t ≤ 0:=by
      rw [hdf t hmem]
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hloga.trans (log_le_log ha0 ht.1.le))) (sq_nonneg _)
    exact mul_le_mul_of_nonpos_left (hN t hmem) hneg
  have hintegral : ∫ t in Set.Ioc a b,deriv f t*G t=H b-H a:=by
    rw [←intervalIntegral.integral_of_le hab]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have h:=Real.hasDerivAt_log (hpos t ht).ne'
      have ht0:=hpos t ht
      have u:=Real.hasDerivAt_sqrt ht0.ne'
      have hh:HasDerivAt (fun x:ℝ => 2*(log x+1)/√x)
          ((1-log t)/t^2*√t) t:=by
        apply (((h.add_const 1).const_mul 2).fun_div u (sqrt_pos.mpr ht0).ne').congr_deriv
        have hr:=sqrt_pos.mpr ht0
        have hs:=sq_sqrt ht0.le
        generalize √t=r at hr hs ⊢
        rw [← hs]
        field_simp
        <;> ring
      have hd:=(hh.const_mul A).add ((h.sub ((h.pow 2).div_const 2)).const_mul B)
      rw [hdf t ht]
      apply hd.congr_deriv
      dsimp [G]
      field_simp [(hpos t ht).ne'] <;> ring
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hGint
  have hb0:=ha0.trans_le hab
  have hfb:0 ≤ f b:=div_nonneg (by linarith [log_le_log ha0 hab]) hb0.le
  have hfN:=mul_le_mul_of_nonneg_left (hN b ⟨hab,le_rfl⟩) hfb
  have hdrop:0 ≤ f a*N a:=mul_nonneg (div_nonneg (by linarith) ha0.le)
    (sum_nonneg fun k _ => hv k)
  have he:=sum_mul_eq_sub_sub_integral_mul v ha0.le hab hdiff hfint
  change (∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,f k*v k) =
    f b*N b-f a*N a-∫ t in Set.Ioc a b,deriv f t*N t at he
  have he':f b*G b-(H b-H a) ≤ A*(2*(log a+1)/√a)+B*(log a+(log b^2-log a^2)/2):=by
    dsimp [f,G,H]
    have b1:1 ≤ log b:=hloga.trans (log_le_log ha0 hab)
    have ub:A*(log b/b*√b) ≤ A*(2*(log b+1)/√b):=by
      apply mul_le_mul_of_nonneg_left _ hA
      rw [div_mul_eq_mul_div,div_le_div_iff₀ hb0 (sqrt_pos.mpr hb0),mul_assoc,← sq,sq_sqrt hb0.le]
      nlinarith
    have u:log b/b*b=log b:=div_mul_cancel₀ _ hb0.ne'
    have v:=congrArg (fun x => B*x) u
    linarith only [ub,v]
  apply le_trans _ he' 
  change (∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊,f k*v k) ≤ _
  rw [he]
  rw [hintegral] at hmono
  linarith
end A004432Spacing
namespace A004432PrimeMass
open Classical Finset Real A004432Det
def Split (n p:ℕ):=p.Prime∧64 < p∧∃ r:ZMod p,r ≠ 0∧r^2+(n:ZMod p)=0
noncomputable def weight (p:ℕ):ℝ:=log (p:ℝ)/p
lemma W (p:ℕ):0 ≤ weight p :=
  div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg p)
noncomputable def tp (R:ℕ) := ∑ p ∈ Nat.primesLE R,weight p
lemma small:3/2 ≤ tp 16∧tp 16 ≤ 19/10:=by
  have f:Nat.primesLE 16={2,3,5,7,11,13}:=by decide +kernel
  have g (x:ℝ) (a:ℕ) (b:(2:ℝ)^a≤x) (c:x≤2^(a+1)) :
      a*log 2≤log x∧log x≤(a+1)*log 2:=by
    have z:=log_le_log (by positivity) b
    have u:=log_le_log (lt_of_lt_of_le (by positivity) b) c
    rw [log_pow] at z u
    push_cast at u
    exact ⟨z,u⟩
  have u:=g 5 2 (by norm_num) (by norm_num)
  have v:=g 7 2 (by norm_num) (by norm_num)
  have r:=g 11 3 (by norm_num) (by norm_num)
  have s:=g 13 3 (by norm_num) (by norm_num)
  norm_num at u v r s
  unfold tp
  rw [f]
  norm_num [weight]
  constructor <;> linarith [Real.log_two_lt_d9,Real.log_two_gt_d9,Real.log_three_lt_d9,Real.log_three_gt_d9]
private abbrev factor_log_le {n:ℕ} (hn:0 < n) :
    (∑ p ∈ n.primeFactors,log (p:ℝ)) ≤ log n:=by
  have hpos:0 < ∏ p ∈ n.primeFactors,p :=
    Finset.prod_pos fun p hp => (Nat.mem_primeFactors.mp hp).1.pos
  have hle:=Nat.le_of_dvd hn n.prod_primeFactors_dvd
  have hlog:=Real.log_le_log (show 0 < ((∏ p ∈ n.primeFactors,p:ℕ):ℝ) by
    exact_mod_cast hpos) (show ((∏ p ∈ n.primeFactors,p:ℕ):ℝ) ≤ n by
    exact_mod_cast hle)
  rw [Nat.cast_prod,Real.log_prod] at hlog
  · exact hlog
  · intro p hp
    exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero
abbrev determinant_errors {R S I:ℝ} (hR:100000000 ≤ R) (hS:R ≤ 80*S)
    (hI:I ≤ Real.log R+3/2) :
    I/(2*S)+6*Real.log R/R ≤ 1/20:=by
  have hR₀:0 < R:=by linarith
  have hS₀:0 < 2*S:=by linarith
  have hlog:0 ≤ Real.log R:=Real.log_nonneg (by linarith)
  have hs₀:=Real.sqrt_pos.mpr hR₀
  have hsq:=Real.sq_sqrt hR₀.le
  have hs:10000 ≤ Real.sqrt R:=Real.le_sqrt_of_sq_le (by norm_num; exact hR)
  have hy:Real.log R ≤ 2*Real.sqrt R:=by
    have hlog':=Real.log_le_sub_one_of_pos hs₀
    rw [Real.log_sqrt hR₀.le] at hlog'
    linarith
  have hfrac:I/(2*S) ≤ (40*(Real.log R+3/2))/R:=by
    rw [div_le_div_iff₀ hS₀ hR₀]
    have hr:=mul_le_mul_of_nonneg_right hI hR₀.le
    have hr':=mul_le_mul_of_nonneg_left hS (by linarith:0 ≤ Real.log R+3/2)
    nlinarith only [hr,hr']
  calc
    I/(2*S)+6*Real.log R/R ≤ (40*(Real.log R+3/2))/R+6*Real.log R/R :=
      add_le_add_left hfrac _
    _ ≤ 1/20:=by
      rw [← add_div,div_le_iff₀ hR₀]
      have hr:=mul_le_mul_of_nonneg_right hs hs₀.le
      nlinarith only [hy,hs,hsq,hr]
lemma small64:tp 64 ≤ 69/20:=by
  let P:Finset ℕ:={17,19,23,29,31,37,41,43,47,53,59,61}
  have h:Nat.primesLE 64=Nat.primesLE 16 ∪ P:=by decide +kernel
  have g:Disjoint (Nat.primesLE 16) P:=by decide +kernel
  have l : ∑ p∈P,weight p ≤ ∑ p∈P,6*log 2/(p:ℝ):=by
    apply sum_le_sum
    intro p hp
    have j:p∈Nat.primesLE 64:=h.symm ▸ mem_union_right _ hp
    obtain ⟨a,b⟩:=Nat.mem_primesLE.mp j
    have c:=log_le_log (Nat.cast_pos.mpr b.pos:(0:ℝ)<p) (show (p:ℝ)≤2^6 by exact_mod_cast a)
    rw [log_pow] at c
    norm_num at c
    exact div_le_div_of_nonneg_right c (by positivity)
  unfold tp
  rw [h,sum_union g]
  have t:=small.2
  unfold tp at t
  have b:(∑ p∈P,6*log 2/(p:ℝ))≤31/20:=by
    norm_num [P]
    linarith [Real.log_two_lt_d9]
  linarith [Real.log_two_lt_d9]
noncomputable def bank (n R:ℕ):=(Nat.primesLE R).filter (Split n)
noncomputable def ink (n R:ℕ):=(Nat.primesLE R).filter (fun p => 64 < p∧IsInert n p)
lemma pay {n R:ℕ} (hn:10^8 ≤ n) :
    tp R ≤ (∑ p ∈ bank n R,weight p)+tp 64+(∑ p ∈ ink n R,weight p)+log n/65:=by
  let h:=(Nat.primesLE R).filter fun p => 64<p∧p∣n
  have he:(∑ p ∈ h,weight p) ≤ log n/65:=by
    have f:h ⊆ n.primeFactors:=by
      intro p hp
      obtain ⟨g,_,a⟩:=mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE g,a,by omega⟩
    rw [le_div_iff₀ (by norm_num),Finset.sum_mul]
    apply le_trans _ (factor_log_le (show 0<n by omega))
    refine le_trans (sum_le_sum (fun p hp => ?_)) (sum_le_sum_of_subset_of_nonneg f (fun p _ _ => log_natCast_nonneg p))
    have u:(65:ℝ)≤p:=by exact_mod_cast (show 65 ≤ p from (mem_filter.mp hp).2.1)
    unfold weight
    rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith:(0:ℝ)<p)]
    exact mul_le_mul_of_nonneg_left u (log_natCast_nonneg _)
  have s:Nat.primesLE R ⊆ bank n R ∪ Nat.primesLE 64 ∪ ink n R ∪ h:=by
    intro p hp
    have pr:=Nat.prime_of_mem_primesLE hp
    by_cases b:64 < p
    · by_cases d:p ∣ n
      · exact mem_union_right _ (mem_filter.mpr ⟨hp,b,d⟩)
      refine mem_union_left _ ?_
      by_cases a:IsInert n p
      · exact mem_union_right _ (mem_filter.mpr ⟨hp,by omega,a⟩)
      unfold IsInert at a
      push Not at a
      obtain ⟨r,hr⟩:=a
      refine mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,pr,b,r,?_,?_⟩))
      · rintro rfl
        apply d
        rw [← ZMod.natCast_eq_zero_iff]
        simpa using hr.symm
      · simp at hr
        exact eq_neg_iff_add_eq_zero.mp hr
    exact mem_union_left _ (mem_union_left _ (mem_union_right _ (Nat.mem_primesLE.mpr ⟨by omega,pr⟩)))
  have u (a b:Finset ℕ) : ∑ p ∈ a ∪ b,weight p ≤ (∑ p ∈ a,weight p)+(∑ p ∈ b,weight p):=by
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun p _ => W p)
  exact (sum_le_sum_of_subset_of_nonneg s (fun p _ _ => W p)).trans
    ((u _ _).trans (add_le_add ((u _ _).trans (add_le_add_left (u _ _) _)) he))
lemma mass {n:ℕ} (hn:10^8 ≤ n) (ht:29 ≤ log (4*n:ℕ)) :
    177/200*log (4*n:ℕ) ≤ ∑ p ∈ bank n ((4*n)^3),weight p:=by
  let q:=4*n
  let R:=q^3
  let t:=log (q:ℝ)
  have t0:29 ≤ t:=ht
  have kq:64 ≤ q:=by unfold q;omega
  have r1:2 ≤ 64*q:=by omega
  have r2:64*q≤R:=by unfold R;nlinarith [Nat.pow_le_pow_right (show 0<q by omega) (by decide:2≤3)]
  have h2:2≤R:=r1.trans r2
  have low:3*t-7/3 < tp R:=by
    have g:=(Primes.lemmaTwoA R h2).1
    dsimp [R] at *
    rw [Nat.cast_pow,log_pow] at g
    norm_num only [Nat.cast_ofNat] at g
    exact g
  change 177/200*t ≤ ∑ p ∈ bank n R,weight p
  let a:=(ink n R).filter fun p => 64*q<p
  by_cases e:a.Nonempty
  · let m:=a.max' e
    have ma:m ∈ a:=max'_mem a e
    obtain ⟨mi,ml⟩:=mem_filter.mp ma
    obtain ⟨mp,g,mt⟩:=mem_filter.mp mi
    obtain ⟨mr,pr⟩:=Nat.mem_primesLE.mp mp
    have sub:ink n R ⊆ ink n m:=by
      intro p hp
      obtain ⟨u,h⟩:=mem_filter.mp hp
      apply mem_filter.mpr
      refine ⟨Nat.mem_primesLE.mpr ⟨?_,Nat.prime_of_mem_primesLE u⟩,h⟩
      by_cases l:64*q<p
      · exact le_max' a p (mem_filter.mpr ⟨hp,l⟩)
      omega
    have up:=sum_le_sum_of_subset_of_nonneg (f:=weight) sub (fun p _ _ => W p)
    have um:(∑ p ∈ ink n m,weight p) ≤ log m+3/2 :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => W p)).trans
        (Primes.lemmaTwoA m pr.two_le).2.le
    have hb:m ≤ q^5:=mr.trans (Nat.pow_le_pow_right (by omega) (by decide:3 ≤ 5))
    have hD:=inert_weight_bound (by omega:8192≤n) pr mt ml hb
    have eq:Iinert (4*n) m = ∑ p ∈ ink n m,weight p:=by
      change (∑ p ∈ ink (cq (4*n)) m,weight p)=_
      rw [show cq (4*n)=n by unfold cq;omega]
    rw [eq] at hD
    have mm:10^8≤ m:=by unfold q at *;omega
    have er:=determinant_errors (by exact_mod_cast mm:(100000000:ℝ)≤ m)
      (show (m:ℝ)≤80*(Sof m:ℝ) by exact_mod_cast (show m≤80*Sof m by unfold Sof;omega)) um
    have big:log m ≤ 3*t:=by
      have j:=log_le_log (by positivity:(0:ℝ)< m) (Nat.cast_le.mpr mr)
      unfold R at j
      rw [Nat.cast_pow,log_pow] at j
      norm_num only [Nat.cast_ofNat] at j
      exact j
    have nl:log n ≤ t:=log_le_log (by positivity) (by exact_mod_cast (show n≤q by unfold q;omega))
    have k:=pay (R:=R) hn
    change _ ≤ 131/256*log m+129/512*t+_+_ at hD
    linarith only [t0,low,up,hD,er,big,nl,k,small64,Real.log_two_lt_d9]
  have sub:Nat.primesLE R ⊆ Nat.primesLE (64*q) ∪ bank n R:=by
    intro p hp
    have pr:=Nat.prime_of_mem_primesLE hp
    by_cases h:p ≤ 64*q
    · exact mem_union_left _ (Nat.mem_primesLE.mpr ⟨h,pr⟩)
    have l:n<p:=by unfold q at *;omega
    have m:¬ IsInert n p:=fun u =>
      e ⟨p,mem_filter.mpr ⟨mem_filter.mpr ⟨hp,by omega,u⟩,by omega⟩⟩
    unfold IsInert at m
    push Not at m
    obtain ⟨r,hr⟩:=m
    refine mem_union_right _ (mem_filter.mpr ⟨hp,pr,by omega,r,?_,?_⟩)
    · rintro rfl
      have b:=(ZMod.natCast_eq_zero_iff n p).mp (by simpa using hr.symm)
      exact (not_le_of_gt l) (Nat.le_of_dvd (by omega) b)
    · simp at hr
      exact eq_neg_iff_add_eq_zero.mp hr
  have z:tp R ≤ tp (64*q)+(∑ p ∈ bank n R,weight p):=by
    unfold tp
    rw [← sum_union_inter]
    exact (sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => W p)).trans
      (le_add_of_nonneg_right (sum_nonneg fun p _ => W p))
  have j:=(Primes.lemmaTwoA _ r1).2
  change tp (64*q)<log ((↑(64*q:ℕ)):ℝ)+3/2 at j
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity),show (↑(64:ℕ):ℝ)=2^6 by norm_num,log_pow] at j
  norm_num only [Nat.cast_ofNat] at j
  change tp (64*q)<6*log 2+t+3/2 at j
  linarith [Real.log_two_lt_d9]
end A004432PrimeMass
namespace PowerEight
namespace Fan.Ham
structure Q where
  r:ℤ
  x:ℤ
  y:ℤ
  z:ℤ
def mul (a b:Q):Q :=
  ⟨a.r*b.r-a.x*b.x-a.y*b.y-a.z*b.z,
   a.r*b.x+a.x*b.r+a.y*b.z-a.z*b.y,
   a.r*b.y+a.y*b.r+a.z*b.x-a.x*b.z,
   a.r*b.z+a.z*b.r+a.x*b.y-a.y*b.x⟩
def bar (a:Q):Q:=⟨a.r,-a.x,-a.y,-a.z⟩
def mag (a:Q):=a.r^2+a.x^2+a.y^2+a.z^2
def pureQ (v:Vec):Q:=⟨0,v.x,v.y,v.z⟩
def spin (a:Q) (v w:Vec):=mul a (pureQ v)=mul (pureQ w) a
def line (v:Vec) (x y:ℤ):Q:=⟨x,y*v.x,y*v.y,y*v.z⟩
def sizeQ (n:ℤ) (q:Q):Q:=⟨n*q.r,n*q.x,n*q.y,n*q.z⟩
lemma assoc (a b c:Q):mul (mul a b) c=mul a (mul b c):=by
  simp only [mul];congr 1 <;> ring
lemma rev (a b:Q):bar (mul a b)=mul (bar b) (bar a):=by
  simp only [mul,bar];congr 1 <;> ring
lemma back {a:Q} {v w:Vec} (h:spin a v w):spin (bar a) w v:=by
  simp only [spin,mul,bar,pureQ,Q.mk.injEq] at *
  refine ⟨?_,?_,?_,?_⟩ <;> linarith
lemma together {a b:Q} {v w z:Vec} (h:spin a v w) (g:spin b z v) :
    spin (mul a b) z w:=by
  unfold spin at *
  rw [assoc,g,← assoc,h,assoc]
lemma factor (a b:Q):mag (mul (bar a) b)=mag a*mag b:=by
  simp only [mag,mul,bar];ring
lemma mag_line {v:Vec} {n:ℤ} (hv:N v=n) (a b:ℤ) :
    mag (line v a b)=a^2+n*b^2:=by
  rw [← hv]
  simp only [mag,line,N,dot];ring
lemma rotate_zero {F:Type*} [Field F] (x y z A B r s t u:F)
    (hab:A^2+B^2+1=0) (h : -B*x+A*y+z=0)
    (hr:r=A*s+B*t) (hu:u=B*s-A*t) :
    (r^2+s^2-t^2-u^2)*x+2*(s*t+r*u)*y+2*(s*u-r*t)*z=0 ∧
    2*(s*t-r*u)*x+(r^2+t^2-s^2-u^2)*y+2*(t*u+r*s)*z=0 ∧
    2*(s*u+r*t)*x+2*(t*u-r*s)*y+(r^2+u^2-s^2-t^2)*z=0:=by
  rw [hr,hu]
  refine ⟨?_,?_,?_⟩
  · linear_combination ((s^2-t^2)*x+2*s*t*y)*hab+2*(B*(s^2-t^2)-2*A*s*t)*h
  · linear_combination (2*s*t*x-(s^2-t^2)*y)*hab+2*(A*(s^2-t^2)+2*B*s*t)*h
  · linear_combination ((s^2+t^2)*z)*hab-2*(s^2+t^2)*h
def turn (r s t u:ℤ) (v:Vec):Vec :=
  ⟨(r^2+s^2-t^2-u^2)*v.x+2*(s*t+r*u)*v.y+2*(s*u-r*t)*v.z,
   2*(s*t-r*u)*v.x+(r^2+t^2-s^2-u^2)*v.y+2*(t*u+r*s)*v.z,
   2*(s*u+r*t)*v.x+2*(t*u-r*s)*v.y+(r^2+u^2-s^2-t^2)*v.z⟩
lemma turn_div {p:ℕ} [Fact p.Prime] {A B:ZMod p} (v:Vec) (r s t u:ℤ)
    (hab:A^2+B^2+1=0) (h : -B*v.x+A*v.y+v.z=0)
    (hr:(r:ZMod p)=A*s+B*t) (hu:(u:ZMod p)=B*s-A*t):Dvd p (turn r s t u v):=by
  have e:=rotate_zero _ _ _ _ _ _ _ _ _ hab h hr hu
  simp only [Dvd,turn,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact e
def cyc (v:Vec):Vec:=⟨v.y,v.z,v.x⟩
lemma cyc_mag (v:Vec):N (cyc v)=N v:=by simp only [N,dot,cyc];ring
def Lift:=∀ (p:ℕ),0<p → ∀ A B:ℤ,
    (A:ZMod p)^2+(B:ZMod p)^2+1=0 →
    ∃ r s t u:ℤ,r^2+s^2+t^2+u^2=(p:ℤ) ∧
      (r:ZMod p)=(A:ZMod p)*s+(B:ZMod p)*t ∧
      (u:ZMod p)=(B:ZMod p)*s-(A:ZMod p)*t
end Fan.Ham
namespace Fan.Ham
open Real
lemma centreClean {n:ℤ} {v:Vec} (hv:N v=n) (hp:0<n) (hs:Lane.Clean v)
    {q:Q} (g:spin q v v):∃ x y:ℤ,q=line v x y:=by
  let a:=q.x*v.x+q.y*v.y+q.z*v.z
  simp only [spin,mul,pureQ,Q.mk.injEq] at g
  have xy:q.x*v.y=q.y*v.x:=by linarith
  have yz:q.y*v.z=q.z*v.y:=by linarith
  have zx:q.z*v.x=q.x*v.z:=by linarith
  simp only [N,dot] at hv
  have ex:a*v.x=n*q.x:=by unfold a;rw [← hv];linear_combination -v.y*xy+v.z*zx
  have ey:a*v.y=n*q.y:=by unfold a;rw [← hv];linear_combination v.x*xy-v.z*yz
  have ez:a*v.z=n*q.z:=by unfold a;rw [← hv];linear_combination -v.x*zx+v.y*yz
  obtain ⟨y,hy⟩:=clean_dvd (n:=n) (a:=a) hs (lt_of_lt_of_eq hp hv.symm)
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
def Eigen (p:ℕ) (k:ZMod p) (v:Vec) (a:Q):Prop :=
  let b:=mul a (pureQ v)
  (b.r:ZMod p) = -k*a.r∧(b.x:ZMod p) = -k*a.x ∧
  (b.y:ZMod p) = -k*a.y∧(b.z:ZMod p) = -k*a.z
lemma eigen_poly {F:Type*} [Field F] (x y z A B r s t u k:F)
    (h : -B*x+A*y+z=0) (ha:A*x+B*y=k)
    (hb:A*z-y=k*B) (hc:B*z+x= -k*A)
    (hr:r=A*s+B*t) (hu:u=B*s-A*t) :
    s*x+t*y+u*z= -k*r∧r*x-t*z+u*y=k*s ∧
    r*y+s*z-u*x=k*t∧r*z-s*y+t*x=k*u:=by
  rw [hr,hu]
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination s*hc - t*hb
  · linear_combination s*ha - t*h
  · linear_combination t*ha+s*h
  · linear_combination s*hb+t*hc
lemma eigen_plane {F:Type*} [Field F] (x y z k:F)
    (h:x^2+y^2≠0) (g:k^2+(x^2+y^2+z^2)=0) :
    ∃ A B,A^2+B^2+1=0 ∧ -B*x+A*y+z=0∧A*x+B*y=k∧A*z-y=k*B∧B*z+x= -k*A:=by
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
def ToPoint (p:ℕ) (v:Vec) (k:ZMod p) :=
  ∃ (w:Vec) (a:Q),N w=N v∧mag a=p∧spin a v w∧Eigen p k v a
def cycle (a:Q):Q:=⟨a.r,a.y,a.z,a.x⟩
lemma cycle_point {p:ℕ} {v:Vec} {k:ZMod p} (H:ToPoint p v k) :
    ToPoint p (cyc v) k:=by
  obtain ⟨w,a,e,b,g,h⟩:=H
  refine ⟨cyc w,cycle a,by rw [cyc_mag,cyc_mag,e],?_,?_,?_⟩
  · simp only [mag,cycle] at *;linarith
  · simp only [spin,mul,pureQ,cyc,cycle,Q.mk.injEq] at g ⊢
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  · have rot:mul (cycle a) (pureQ (cyc v))=cycle (mul a (pureQ v)):=by
      simp only [mul,pureQ,cycle,cyc];congr 1; ring
    unfold Eigen at h ⊢
    rw [rot]
    exact ⟨h.1,h.2.2.1,h.2.2.2,h.2.1⟩
lemma turns_eigen {p:ℕ} (hp:0<p) (r s t u:ℤ)
    (hq:r^2+s^2+t^2+u^2=(p:ℤ)) {v:Vec} (e:Dvd p (turn r s t u v)) :
    ∃ w,N w=N v∧spin (bar ⟨r,s,t,u⟩) v w:=by
  obtain ⟨w,hw⟩:=Bound.mul_witness e
  have p0:(p:ℤ)≠0:=by omega
  let a:=bar ⟨r,s,t,u⟩
  refine ⟨w,?_,?_⟩
  · have eq:N (turn r s t u v)=(r^2+s^2+t^2+u^2)^2*N v:=by
      simp only [turn,N,dot];ring
    rw [hw,hq] at eq
    apply mul_left_cancel₀ (pow_ne_zero 2 p0)
    rw [← eq];simp only [N,dot,sm];ring
  have eq:sizeQ (r^2+s^2+t^2+u^2) (mul a (pureQ v)) =
      mul (pureQ (turn r s t u v)) a:=by
    simp only [a,sizeQ,bar,mul,pureQ,turn];congr 1 <;> ring
  rw [hw,hq] at eq
  have e:sizeQ p (mul a (pureQ v))=sizeQ p (mul (pureQ w) a):=by
    rw [eq];simp only [sizeQ,mul,pureQ,sm];congr 1 <;> ring
  simp only [sizeQ,Q.mk.injEq,mul_right_inj' p0] at e
  simp only [spin,mul,Q.mk.injEq]
  exact e
lemma eigen_source (L:Lift) {p:ℕ} (hp:p.Prime) (ho:2<p)
    (k:ZMod p) (hk:k≠0) {v:Vec} (g:k^2+(N v:ZMod p)=0) :
    ToPoint p v k:=by
  let _:Fact p.Prime:=⟨hp⟩
  have aux (u:Vec) (e:N u=N v) (h:(u.x:ZMod p)^2+(u.y:ZMod p)^2≠0) :
      ToPoint p u k:=by
    have eu:k^2+((u.x:ZMod p)^2+(u.y:ZMod p)^2+(u.z:ZMod p)^2)=0:=by
      rw [← e] at g
      simpa [N,dot,sq] using g
    obtain ⟨A,B,a,b,b1,b2,b3⟩:=eigen_plane _ _ _ _ h eu
    have cast (z:ZMod p):((z.val:ℤ):ZMod p)=z:=by simp
    obtain ⟨r,s,t,f,n,m,o⟩:=L p hp.pos A.val B.val (by rw [cast,cast];exact a)
    rw [cast,cast] at m o
    obtain ⟨w,g1,g2⟩:=turns_eigen hp.pos r s t f n (turn_div u r s t f a b m o)
    refine ⟨w,bar ⟨r,s,t,f⟩,g1,by simpa [mag,bar] using n,g2,?_⟩
    have H:=eigen_poly _ _ _ _ _ _ _ _ _ _ b b1 b2 b3 m o
    simp only [Eigen,mul,pureQ,bar]
    push_cast
    refine ⟨?_,?_,?_,?_⟩
    · convert H.1 using 1;ring
    · convert H.2.1 using 1 <;> ring
    · convert H.2.2.1 using 1 <;> ring
    · convert H.2.2.2 using 1 <;> ring
  by_cases a:(v.x:ZMod p)^2+(v.y:ZMod p)^2≠0
  · exact aux v rfl a
  by_cases b:(v.y:ZMod p)^2+(v.z:ZMod p)^2≠0
  · exact cycle_point (cycle_point (aux (cyc v) (cyc_mag _) b))
  have c:(v.z:ZMod p)^2+(v.x:ZMod p)^2≠0:=by
    intro f
    have two:(2:ZMod p)≠0:=by
      have h:=ZMod.natCast_eq_zero_iff 2 p
      exact_mod_cast mt h.mp (Nat.not_dvd_of_pos_of_lt (by decide) ho)
    have j:k^2+((v.x:ZMod p)^2+(v.y:ZMod p)^2+(v.z:ZMod p)^2)=0:=by
      simpa [N,dot,sq] using g
    apply (mul_ne_zero two (pow_ne_zero 2 hk))
    push Not at a b
    linear_combination 2*j-a-b-f
  exact cycle_point (aux (cyc (cyc v)) (by rw [cyc_mag,cyc_mag]) c)
/-- The eight integral units act on the left. -/
def base (i:Fin 4):Q :=
  if i.val=0 then ⟨1,0,0,0⟩ else if i.val=1 then ⟨0,1,0,0⟩ else
  if i.val=2 then ⟨0,0,1,0⟩ else ⟨0,0,0,1⟩
def unit (i:Fin 4 × Bool):=sizeQ (if i.2 then 1 else -1) (base i.1)
def flipU (i:Fin 4 × Bool) (w:Vec):Vec :=
  ⟨if i.1.val=0∨i.1.val=1 then w.x else -w.x,
   if i.1.val=0∨i.1.val=2 then w.y else -w.y,
   if i.1.val=0∨i.1.val=3 then w.z else -w.z⟩
lemma unit_good (i:Fin 4 × Bool) (w:Vec) :
    spin (unit i) w (flipU i w)∧N (flipU i w)=N w∧mag (unit i)=1:=by
  rcases i with ⟨i,j⟩
  fin_cases i <;> cases j <;> norm_num [spin,mul,unit,base,flipU,sizeQ,mag,N,dot,pureQ,Q.mk.injEq]
lemma unit_unique {i j:Fin 4 × Bool} (e:unit i=unit j):i=j:=by
  have chk:∀ a b:Fin 4 × Bool,
      (unit a).r=(unit b).r → (unit a).x=(unit b).x →
      (unit a).y=(unit b).y → (unit a).z=(unit b).z → a=b:=by decide +kernel
  exact chk _ _ (congrArg Q.r e) (congrArg Q.x e) (congrArg Q.y e) (congrArg Q.z e)
lemma eigen_unit {p:ℕ} {k:ZMod p} {v:Vec} {a:Q} (h:Eigen p k v a)
    (i:Q):Eigen p k v (mul i a):=by
  unfold Eigen
  rw [assoc]
  let b:=mul a (pureQ v)
  change (b.r:ZMod p) = -k*a.r∧(b.x:ZMod p) = -k*a.x ∧
    (b.y:ZMod p) = -k*a.y∧(b.z:ZMod p) = -k*a.z at h
  change ((mul i b).r:ZMod p)=_∧((mul i b).x:ZMod p)=_ ∧
    ((mul i b).y:ZMod p)=_∧((mul i b).z:ZMod p)=_
  simp only [mul]
  push_cast
  rw [h.1,h.2.1,h.2.2.1,h.2.2.2]
  exact ⟨by ring,by ring,by ring,by ring⟩
lemma eigen_unique {p:ℕ} (hp:p.Prime) {k l:ZMod p} {v:Vec} {a:Q}
    (m:Squarefree (mag a)) (h:Eigen p k v a) (g:Eigen p l v a):k=l:=by
  let _:Fact p.Prime:=⟨hp⟩
  by_contra z
  have step {x:ℤ} (e : -k*(x:ZMod p) = -l*x):(p:ℤ)∣x:=by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    by_contra hx
    exact z (neg_injective (mul_right_cancel₀ hx e))
  obtain ⟨a1,e1⟩:=step (h.1.symm.trans g.1)
  obtain ⟨a2,e2⟩:=step (h.2.1.symm.trans g.2.1)
  obtain ⟨a3,e3⟩:=step (h.2.2.1.symm.trans g.2.2.1)
  obtain ⟨a4,e4⟩:=step (h.2.2.2.symm.trans g.2.2.2)
  apply (Eleven.iPrime hp).not_unit (m _ ?_)
  refine ⟨a1^2+a2^2+a3^2+a4^2,?_⟩
  unfold mag
  rw [e1,e2,e3,e4]
  ring
lemma cancel_spin (a b c:Q) (h:0 < mag c) (e:mul a c=mul b c):a=b:=by
  have inv (q:Q):mul (mul q c) (bar c)=sizeQ (mag c) q:=by
    simp only [mul,sizeQ,bar,mag];congr 1 <;> ring
  have u:=inv a
  rw [e,inv] at u
  cases a;cases b
  simp only [sizeQ,Q.mk.injEq,mul_right_inj' h.ne'] at u
  symm; simp only [Q.mk.injEq]; exact u
abbrev Label:=Bool × Fin 4 × Bool
theorem seed (L:Lift) {v:Vec} {D p:ℕ} (hv:N v=D)
    (sp:A004432PrimeMass.Split D p) :
    ∃ (l:Bool → ZMod p) (W:Bool → Vec) (A:Bool → Q),
      Function.Injective l∧∀ b,N (W b)=N v∧mag (A b)=p∧spin (A b) v (W b)∧Eigen p (l b) v (A b):=by
  obtain ⟨hp,ho0,k,hk,h⟩:=sp
  have ho:2<p:=by omega
  let _:Fact p.Prime:=⟨hp⟩
  let l:Bool → ZMod p:=fun d => if d then k else -k
  have inj:Function.Injective l:=by
    have h2:(2:ZMod p)≠0:=by
      have e:=ZMod.natCast_eq_zero_iff 2 p
      exact_mod_cast mt e.mp (Nat.not_dvd_of_pos_of_lt (by decide) ho)
    have g:k≠ -k:=fun e => mul_ne_zero h2 hk (by rw [two_mul];exact add_eq_zero_iff_eq_neg.mpr e)
    rintro (_|_) (_|_) e <;> first | rfl | exact (g e).elim | exact (g e.symm).elim
  have pnt (b:Bool):ToPoint p v (l b):=by
    apply eigen_source L hp ho
    · cases b <;> simpa [l] using hk
    · rw [hv]
      cases b <;> simpa [l] using h
  unfold ToPoint at pnt
  choose W A hs using pnt
  exact ⟨l,W,A,inj,hs⟩
theorem supply (L:Lift) {v:Vec} {D p:ℕ} (hv:N v=D)
    (sp:A004432PrimeMass.Split D p) :
    ∃ (W:Label → Vec) (A:Label → Q),Function.Injective A ∧
    ∀ i,N (W i)=D∧mag (A i)=p∧spin (A i) v (W i):=by
  have hp:=sp.1
  obtain ⟨l,W,A,inj,hs⟩:=seed L hv sp
  let a (i:Label):=mul (unit i.2) (A i.1)
  have eq (i:Label):mag (a i)=p:=by
    have g:=factor (bar (unit i.2)) (A i.1)
    rw [show bar (bar (unit i.2))=unit i.2 by simp [bar],
      show mag (bar (unit i.2))=1 by simpa [bar,mag] using (unit_good i.2 v).2.2,
      one_mul,(hs i.1).2.1] at g
    exact g
  refine ⟨fun i => flipU i.2 (W i.1),a,?_,?_⟩
  · rintro ⟨b,i⟩ ⟨c,j⟩ e
    have e1:b=c:=by
      apply inj
      apply eigen_unique hp (a:=a (b,i)) (by rw [eq (b,i)]; exact (Eleven.iPrime hp).squarefree) (eigen_unit (hs b).2.2.2 (unit i))
      rw [e]
      exact eigen_unit (hs c).2.2.2 (unit j)
    subst c
    have e2:i=j:=unit_unique (cancel_spin _ _ (A b)
      (by rw [(hs b).2.1];exact_mod_cast hp.pos) e)
    rw [e2]
  · intro i
    have hU:=unit_good i.2 (W i.1)
    exact ⟨hU.2.1.trans ((hs _).1.trans hv),eq i,together hU.1 (hs _).2.2.1⟩
open A004432PrimeMass
lemma prod_sf {p q:ℕ} (a:p.Prime) (b:q.Prime) (h:p≠q) :
    Squarefree ((p:ℤ)*q):=by
  have z:=Eleven.iPrime a
  refine squarefree_mul_iff.mpr ⟨z.irreducible.isRelPrime_iff_not_dvd.mpr ?_,
    z.squarefree,(Eleven.iPrime b).squarefree⟩
  exact fun e => h ((Nat.prime_dvd_prime_iff_eq a b).mp (by exact_mod_cast e))
theorem supply2 (L:Lift) {v:Vec} {D p q:ℕ} (hv:N v=D)
    (sp:Split D p) (sq:Split D q) (h:p≠q) :
    ∃ (W:Bool × Label → Vec) (A:Bool × Label → Q),Function.Injective A ∧
    ∀ i,N (W i)=D∧mag (A i)=(↑(p*q):ℤ)∧spin (A i) v (W i):=by
  obtain ⟨l,W,A,inj,hs⟩:=seed L hv sq
  choose V B HB using fun i => supply L ((hs i).1.trans hv) sp
  let f (i:Bool × Label):=mul (B i.1 i.2) (A i.1)
  have o (i:Bool × Label):mag (f i)=(p:ℤ)*q:=by
    have g:=factor (bar (B i.1 i.2)) (A i.1)
    rw [show bar (bar (B i.1 i.2))=B i.1 i.2 by simp [bar],
      show mag (bar (B i.1 i.2))=p by simpa [bar,mag] using ((HB i.1).2 i.2).2.1,
      (hs i.1).2.1] at g
    exact g
  refine ⟨fun i => V i.1 i.2,f,?_,?_⟩
  · rintro ⟨b,i⟩ ⟨c,j⟩ e
    have u:b=c:=by
      apply inj
      apply eigen_unique sq.1 (a:=f (b,i)) (by rw [o]; exact prod_sf sp.1 sq.1 h)
        (eigen_unit (hs b).2.2.2 (B b i))
      rw [e]
      exact eigen_unit (hs c).2.2.2 (B c j)
    subst c
    have t:i=j:=(HB b).1 (cancel_spin _ _ (A b)
      (by rw [(hs b).2.1]; exact_mod_cast sq.1.pos) e)
    rw [t]
  · intro i
    have a:=(HB i.1).2 i.2
    exact ⟨a.1,by rw [o,Nat.cast_mul],together a.2.2 (hs _).2.2.1⟩
def drift (r b c d:ℤ) (v:Vec):Vec :=
  ⟨-(c^2+d^2)*v.x+(b*c-r*d)*v.y+(b*d+r*c)*v.z,
   (b*c+r*d)*v.x-(b^2+d^2)*v.y+(c*d-r*b)*v.z,
   (b*d-r*c)*v.x+(c*d+r*b)*v.y-(b^2+c^2)*v.z⟩
def total (v:Vec):=v.x+v.y+v.z
lemma drift_sum (r b c d:ℤ) {v:Vec} (x:v.x%2=1) (y:v.y%2=1) (z:v.z%2=1) :
    2 ∣ total (drift r b c d v):=by
  let u:=Vec.mk (v.x/2) (v.y/2) (v.z/2)
  have eq:v=⟨2*u.x+1,2*u.y+1,2*u.z+1⟩:=by
    cases v; simp only [u,Vec.mk.injEq] at *;omega
  refine ⟨total (drift r b c d u)+b*c+b*d+c*d-b^2-c^2-d^2,?_⟩
  conv => lhs; rw [eq]
  simp only [drift,total]
  ring
lemma drift_eq {a:Q} {v w:Vec} (h:spin a v w) :
    sm (mag a) (sub w v)=sm 2 (drift a.r a.x a.y a.z v):=by
  have g:=congrArg (fun b => mul b (bar a)) h
  unfold spin at h
  change mul (mul a (pureQ v)) (bar a)=mul (mul (pureQ w) a) (bar a) at g
  simp only [mul,bar,pureQ,Q.mk.injEq] at g
  simp only [sm,sub,mag,drift,Vec.mk.injEq]
  refine ⟨?_,?_,?_⟩
  · linear_combination -g.2.1
  · linear_combination -g.2.2.1
  · linear_combination -g.2.2.2
def congruent (v w:Vec):=w.x%2=v.x%2∧w.y%2=v.y%2∧w.z%2=v.z%2 ∧
    (v.x%2=1 → v.y%2=1 → v.z%2=1 → total w%4=total v%4)
lemma odd_spin {a:Q} {v w:Vec} (h:spin a v w) (o:mag a%2=1):congruent v w:=by
  let u:=drift a.r a.x a.y a.z v
  have g:sm (mag a) (sub w v)=sm 2 u:=drift_eq h
  simp only [sm,sub,Vec.mk.injEq] at g
  have h1 {x y:ℤ} (e:mag a*x=2*y):2 ∣ x:=by
    have k:(mag a*x)%2=0:=by rw [e];omega
    rw [Int.mul_emod,o,one_mul] at k
    omega
  have p:=h1 g.1
  have q:=h1 g.2.1
  have r:=h1 g.2.2
  refine ⟨by omega,by omega,by omega,?_⟩
  intro x y z
  have b:2∣total u:=drift_sum _ _ _ _ x y z
  have e:mag a*(total w-total v)=2*total u:=by
    unfold total;linear_combination g.1+g.2.1+g.2.2
  have k:(mag a*(total w-total v))%4=0:=by rw [e];omega
  rw [Int.mul_emod] at k
  rcases (by omega:mag a%4=1∨mag a%4=3) with t | t <;> rw [t] at k <;> omega
end Rows
end PowerEight.Fan.Ham
open Finset
namespace PowerEight.Fan.Ham
namespace Rows
variable {ι:Type*} {S:Finset ι} {D r:ℕ} {P:ι → ℕ} {X Y:ι → ℤ}
lemma weight_fibres {α β:Type*} [DecidableEq β] (f:α → β) (S:Finset α)
    {B:ℝ} (h:∀ w ∈ S.image f,((S.filter (fun v => f v=w)).card:ℝ)≤B) :
    (S.card:ℝ) ≤ (S.image f).card*B:=by
  rw [Finset.card_eq_sum_card_image f S,Nat.cast_sum]
  exact (Finset.sum_le_sum h).trans (by rw [Finset.sum_const,nsmul_eq_mul])
def Reg (r:ℕ):=Squarefree (r:ℤ)∧(r:ℤ)%2=1∧¬ (3:ℤ)∣r
noncomputable def loss (D:ℕ):ℝ:=if D%3=0 then 3/2 else 1
lemma loss_ge (D:ℕ):1 ≤ loss D:=by unfold loss;split <;> norm_num
structure Chart (S:Finset ι) (D r:ℕ) (P:ι → ℕ) (X Y:ι → ℤ):Prop where
  prime:Reg r
  large:3<r
  res:D%3≠1
  eqn:∀ i∈S,X i ^ 2+D*Y i ^ 2=(r:ℤ)*P i
  primes:∀ i∈S,Reg (P i)∧3<P i
  unique:∀ i∈S,∀ j∈S,X i=X j → Y i=Y j → i=j
  stride:∀ i∈S,∀ j∈S,Y i=Y j → (r:ℤ) ∣ X i-X j
lemma coordinates {w v:Vec} (hv:N v=D) (hd:0<D) (hs:Lane.Clean v)
    (hm:D%3≠1) {A:ι → Q} (inj:Set.InjOn A S)
    (pv:∀ i∈S,Reg (P i)∧3<P i∧mag (A i)=P i∧spin (A i) v w)
    {b:ι} (hb:b∈S) :
    ∃ X Y,Chart S D (P b) P X Y:=by
  have hD:(0:ℤ)<D:=by omega
  have h (i:ι):∃ x y:ℤ,i∈S → mul (bar (A b)) (A i)=line v x y:=by
    by_cases l:i∈S
    · obtain ⟨x,y,e⟩:=centreClean hv hD hs (together (back (pv _ hb).2.2.2) (pv _ l).2.2.2)
      exact ⟨x,y,fun _ => e⟩
    · exact ⟨0,0,fun g => (l g).elim⟩
  choose x y hh using h
  have hp:=(pv _ hb).1
  have hr:=(pv _ hb).2.2.1
  refine ⟨x,y,hp,(pv _ hb).2.1,hm,?_,fun i hi => ⟨(pv _ hi).1,(pv _ hi).2.1⟩,?_,?_⟩
  · intro i hi
    have g:=factor (A b) (A i)
    rw [hh i hi,mag_line hv,hr,(pv i hi).2.2.1] at g
    exact g
  · intro i hi j hj e f
    have hq:mul (bar (A b)) (A i)=mul (bar (A b)) (A j):=by
      rw [hh i hi,hh j hj,e,f]
    have e1:=congrArg bar hq
    rw [rev,rev] at e1
    have hmag:0 < mag (bar (bar (A b))):=by
      simp only [bar,mag,neg_neg]
      unfold mag at hr
      rw [hr]
      have:=(pv _ hb).2.1;omega
    have e2:=cancel_spin _ _ _ hmag e1
    apply inj hi hj
    have e3:=congrArg bar e2
    simpa only [bar,neg_neg] using e3
  · intro i hi j hj eq
    let subQ:Q:=⟨(A i).r-(A j).r,(A i).x-(A j).x,(A i).y-(A j).y,(A i).z-(A j).z⟩
    have eq2:mul (bar (A b)) subQ=line v (x i-x j) 0:=by
      have q:=hh i hi
      rw [eq] at q
      have g:=hh j hj
      simp only [mul,line,Q.mk.injEq] at g q ⊢
      unfold subQ
      refine ⟨?_,?_,?_,?_⟩ <;> linarith
    have f:=factor (A b) subQ
    rw [eq2,mag_line hv,hr] at f
    exact (hp.1.dvd_pow_iff_dvd (by decide:2≠0)).mp (show (P b:ℤ) ∣ (x i-x j)^2 from ⟨mag subQ,by simpa using f⟩)
lemma Chart.at_zero (c:Chart S D r P X Y) :
    (S.filter (fun i => Y i=0)).card ≤ 2:=by
  let U:=S.filter (fun i => Y i=0)
  have bound:U.image X ⊆ ({(r:ℤ),-(r:ℤ)}:Finset ℤ):=by
    intro x hx
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
    obtain ⟨hi,e⟩:=mem_filter.mp hi
    have g:=c.eqn i hi
    rw [e,zero_pow (by decide:2≠0),mul_zero,add_zero] at g
    have a:r=P i:=by
      have div {a b:ℕ} (ha:Reg a) (l:3<a) (eq:X i^2=(a:ℤ)*b):a∣b:=by
        have u:(a:ℤ) ∣ X i:=(ha.1.dvd_pow_iff_dvd (by decide:2≠0)).mp ⟨b,eq⟩
        obtain ⟨w,h⟩:=u
        rw [h,mul_pow,sq (a:ℤ),mul_assoc] at eq
        have e:=mul_left_cancel₀ (show (a:ℤ)≠0 by omega) eq
        exact_mod_cast (show (a:ℤ)∣(b:ℤ) from ⟨w^2,e.symm⟩)
      exact Nat.dvd_antisymm (div c.prime c.large g)
        (div (c.primes _ hi).1 (c.primes _ hi).2 (g.trans (mul_comm _ _)))
    rw [← a,← sq] at g
    simpa using sq_eq_sq_iff_eq_or_eq_neg.mp g
  have inj:Set.InjOn X U:=by
    intro i hi j hj e
    obtain ⟨hi,a⟩:=mem_filter.mp hi
    obtain ⟨hj,b⟩:=mem_filter.mp hj
    exact c.unique i hi j hj e (a.trans b.symm)
  change U.card ≤ 2
  rw [← card_image_of_injOn inj]
  apply (card_le_card bound).trans
  exact (card_insert_le _ _).trans (by simp)
lemma odd_large {p:ℕ} (hp:p.Prime) (h:3<p):(p:ℤ)%2=1∧¬(3:ℤ)∣p:=by
  have h2:=hp.eq_two_or_odd
  have h3:¬3∣p:=fun u => (show 3≠p by omega)
    ((Nat.prime_dvd_prime_iff_eq (by decide:Nat.Prime 3) hp).mp u)
  omega
lemma Chart.res3 (c:Chart S D r P X Y) (i:ι) (hi:i∈S) :
    (X i % 3=0 ↔ D%3 ≠ 0∧Y i %3 ≠ 0):=by
  have e:¬(3:ℤ) ∣ (r:ℤ)*P i:=by
    rw [(by decide:Prime (3:ℤ)).dvd_mul]
    exact not_or.mpr ⟨c.prime.2.2,
      (c.primes _ hi).1.2.2⟩
  rw [← c.eqn _ hi,Int.dvd_iff_emod_eq_zero,Int.add_emod,Int.mul_emod] at e
  have:=sq_three (X i)
  have:=sq_three (Y i)
  have:=c.res
  rcases (by omega:(D:ℤ)%3=0∨(D:ℤ)%3=2) with t|t <;> rw [t] at e <;> omega
lemma Chart.res2 (c:Chart S D r P X Y) (i:ι) (hi:i∈S) :
    (X i)%2+(D:ℤ)*Y i^2 ≡ 1 [ZMOD 2]:=by
  have e:=congrArg (fun x:ℤ => x%2) (c.eqn i hi)
  have u:=sq_four (X i)
  have h:((r:ℤ)*P i)%2=1:=by
    rw [Int.mul_emod,c.prime.2.1,
      (c.primes _ hi).1.2.1]
    decide
  unfold Int.ModEq;omega
lemma Chart.sep (c:Chart S D r P X Y)
    (i:ι) (hi:i∈S) (j:ι) (hj:j∈S) (hij:i≠j)
    (e:Y i=Y j) (z:X i%3=X j%3):6*(r:ℤ) ≤ |X i-X j| := by
  have ne:X i-X j≠0:=fun h => hij (c.unique i hi j hj (sub_eq_zero.mp h) e)
  have h1:=c.res2 i hi
  have h2:=c.res2 j hj
  rw [e] at h1
  unfold Int.ModEq at h1 h2
  have h6:(6:ℤ) ∣ X i-X j:=by omega
  have d:6*(r:ℤ) ∣ X i-X j:=by
    have h2:=(show Prime (2:ℤ) by decide).irreducible.isRelPrime_iff_not_dvd.mpr
      (show ¬ (2:ℤ) ∣ r by have:=c.prime.2.1;omega)
    have h3:=(show Prime (3:ℤ) by decide).irreducible.isRelPrime_iff_not_dvd.mpr c.prime.2.2
    have h:IsRelPrime (6:ℤ) r:=h2.mul_left h3
    exact h.mul_dvd h6 (c.stride i hi j hj e)
  exact Int.le_of_dvd (abs_pos.mpr ne) (by rcases abs_choice (X i-X j) with g|g <;> rw [g]; exact d; exact dvd_neg.mpr d)
open Real
lemma count_line {S:Finset ι} (f:ι → ℝ) (B:ℝ)
    (h:∀ i ∈ S,|f i|≤B) (sep:∀ i ∈ S,∀ j ∈ S,i≠j → 1≤|f i-f j|)
    (hb:0≤B):(S.card:ℝ) ≤ 1+2*B:=by
  let code:=fun i => ⌊f i+B⌋₊
  have nonneg (i:ι) (hi:i ∈ S):0≤f i+B:=by
    linarith [(abs_le.mp (h i hi)).1]
  have c:S.card ≤ (Finset.range (⌊2*B⌋₊+1)).card:=by
    apply Finset.card_le_card_of_injOn code
    · intro i hi
      apply Finset.mem_range.mpr
      exact Nat.lt_succ_of_le (Nat.floor_mono (by linarith [(abs_le.mp (h i hi)).2]))
    · intro i hi j hj e
      by_contra n
      have u:=sep i hi j hj n
      have a:=Nat.floor_le (nonneg i hi)
      have b:=Nat.floor_le (nonneg j hj)
      have x:=Nat.lt_floor_add_one (f i+B)
      have y:=Nat.lt_floor_add_one (f j+B)
      unfold code at e
      rw [e] at a x
      apply (not_lt_of_ge u)
      rw [abs_lt];constructor <;> linarith
  rw [Finset.card_range] at c
  have e:(S.card:ℝ) ≤ (⌊2*B⌋₊:ℝ)+1:=by exact_mod_cast c
  linarith [Nat.floor_le (show 0≤2*B by positivity)]
noncomputable def row (r:ℕ) (U d z:ℝ):=1 + √(U^2-(d*z)^2)/(3*r)
lemma Chart.single (c:Chart S D r P X Y) {T:ℝ}
    (ub:∀ i∈S,(P i:ℝ) ≤ T) (U d:ℝ)
    (hu:U^2=r*T) (hd:d^2=D) (y:ℤ) :
    ((S.filter (fun i => Y i=y)).card:ℝ) ≤
    row r U d y+if D%3=0∨(3:ℤ)∣y then row r U d y else 0:=by
  let H:=S.filter (fun i => Y i=y)
  let f:=fun i => X i % 3
  have rp:(0:ℝ)<r:=by exact_mod_cast (show 0<r by have:=c.large;omega)
  have b:(H.card:ℝ) ≤ (H.image f).card*row r U d y:=by
    apply weight_fibres
    intro k _
    let V := √(U^2-(d*y)^2)
    have aux:=(show 1+2*(V/(6*r))=row r U d y by
      unfold row V
      ring)
    rw [← aux]
    apply count_line (fun i => X i/(6*(r:ℝ)))
    · intro i hi
      obtain ⟨hi,_⟩:=mem_filter.mp hi
      obtain ⟨hi,hy⟩:=mem_filter.mp hi
      have e:(X i:ℝ)^2+D*(y:ℝ)^2=(r:ℝ)*P i:=by
        have eq:=c.eqn i hi
        rw [hy] at eq
        exact_mod_cast eq
      rw [abs_div,abs_of_pos (show 0<6*(r:ℝ) by positivity)]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Real.le_sqrt_of_sq_le
      rw [sq_abs,hu,mul_pow,hd]
      linarith [mul_le_mul_of_nonneg_left (ub i hi) rp.le]
    · intro i hi j hj n
      obtain ⟨h1,e1⟩:=mem_filter.mp hi
      obtain ⟨h2,e2⟩:=mem_filter.mp hj
      obtain ⟨hi,y1⟩:=mem_filter.mp h1
      obtain ⟨hj,y2⟩:=mem_filter.mp h2
      have l:=c.sep i hi j hj n (y1.trans y2.symm) (e1.trans e2.symm)
      rw [← sub_div,abs_div,abs_of_pos (show 0<6*(r:ℝ) by positivity),
        one_le_div (by positivity)]
      exact_mod_cast l
    · unfold V; positivity
  have h0:0 ≤ row r U d y:=by unfold row;positivity
  by_cases m:D%3=0∨(3:ℤ)∣y
  · have u:H.image f ⊆ ({1,2}:Finset ℤ):=by
      intro a ha
      obtain ⟨i,hi,rfl⟩:=mem_image.mp ha
      obtain ⟨hi,e⟩:=mem_filter.mp hi
      simp only [mem_insert,mem_singleton,f]
      have t:=c.res3 _ hi
      rw [e] at t
      omega
    have us:((H.image f).card:ℝ) ≤ 2:=by
      exact_mod_cast (card_le_card u).trans (by decide:({1,2}:Finset ℤ).card ≤ 2)
    rw [if_pos m,← two_mul]
    exact b.trans (mul_le_mul_of_nonneg_right us h0)
  · have u:H.image f ⊆ ({0}:Finset ℤ):=by
      intro a ha
      obtain ⟨i,hi,rfl⟩:=mem_image.mp ha
      obtain ⟨hi,e⟩:=mem_filter.mp hi
      exact mem_singleton.mpr ((c.res3 _ hi).mpr (by rw [e];omega))
    have us:((H.image f).card:ℝ) ≤ 1:=by
      exact_mod_cast (card_le_card u).trans (by decide:({0}:Finset ℤ).card ≤ 1)
    rw [if_neg m,add_zero]
    exact b.trans (mul_le_of_le_one_left h0 us)
/-- A circumscribed quadratic gives 49/60 in place of the area π/4. -/
lemma arc_telescope {U d:ℝ} (_u:0<U) (h:0<d) (a:ℕ) (ha:d*a ≤ U) :
    120*d*U*(∑ j ∈ range a,√(U^2-(d*(j+1:ℝ))^2)) ≤
      123*(d*a)*U^2 - 25*(d*a)^3:=by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ,mul_add]
    push_cast at ha ⊢
    have h1:d*a ≤ U:=by linarith
    refine (add_le_add (ih h1) (le_refl _)).trans ?_
    let z:=d*(a+1:ℝ)
    have zl:0≤z:=by unfold z;positivity
    have hh:0 ≤ U^2-z^2:=by
      exact sub_nonneg.mpr (pow_le_pow_left₀ zl ha 2)
    have v:120*U*√(U^2-z^2) ≤ 123*U^2-75*z^2:=by
      nlinarith [Real.sq_sqrt hh,sq_nonneg (5*√(U^2-z^2)-4*U)]
    have b:0 ≤ d^3*a:=by positivity
    have k:=mul_le_mul_of_nonneg_left v h.le
    unfold z at k
    linarith only [k,b,show (0:ℝ)≤d^3 by positivity]
lemma arc_sum {U d:ℝ} (u:0<U) (h:0<d) (a:ℕ) (ha:d*a ≤ U) :
    (∑ j ∈ range a,√(U^2-(d*(j+1:ℝ))^2)) ≤ 49*U^2/(60*d):=by
  have b:=arc_telescope u h a ha
  have p:123*(d*a)*U^2-25*(d*a)^3 ≤ 98*U^3:=by
    have x:0 ≤ d*a:=by positivity
    have e:=sub_nonneg.mpr ha
    have w:0 ≤ 98*U^2-25*(d*a)*U-25*(d*a)^2:=by
      nlinarith [mul_le_mul_of_nonneg_right ha u.le]
    linarith only [mul_nonneg e w]
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0<2*U by positivity)
  linarith only [b,p]
lemma rows_sum (r:ℕ) {U d:ℝ} (u:0<U) (h:0<d) (a:ℕ) (ha:d*a ≤ U) :
    (∑ j ∈ range a,row r U d (j+1:ℝ)) ≤ U/d+49*U^2/(180*r*d):=by
  simp only [row,Finset.sum_add_distrib,Finset.sum_const,card_range,nsmul_eq_mul,mul_one,
    ← Finset.sum_div]
  apply add_le_add ((le_div_iff₀ h).mpr (by linarith))
  refine (div_le_div_of_nonneg_right (arc_sum u h a ha) (show 0≤3*(r:ℝ) by positivity)).trans ?_
  rw [div_div]
  exact le_of_eq (by ring)
lemma triple_sum (r:ℕ) (U d:ℝ) (a:ℕ) :
    (∑ j ∈ range a,if (3:ℤ) ∣ (j:ℤ)+1 then row r U d (j+1:ℝ) else 0) =
      ∑ j ∈ range (a/3),row r U (3*d) (j+1:ℝ):=by
  rw [← sum_filter]
  refine sum_bij' (fun j _ => j/3) (fun j _ => 3*j+2) ?_ ?_ ?_ ?_ ?_
  · simp only [mem_filter,mem_range];intros;omega
  · simp only [mem_filter,mem_range];intros;omega
  · simp only [mem_filter,mem_range];intros;omega
  · simp only [mem_range];intros;omega
  · intro j h
    simp only [mem_filter,mem_range] at h
    have e:(j:ℝ)+1=3*((↑(j/3):ℝ)+1):=by exact_mod_cast (show j+1=3*(j/3+1) by omega)
    rw [e]
    simp only [row]
    ring_nf
lemma Chart.both (c:Chart S D r P X Y) {T:ℝ}
    (ub:∀ i∈S,(P i:ℝ) ≤ T) (U d:ℝ)
    (hu:U^2=r*T) (hd:d^2=D) (j:ℕ) :
    (((S.filter (fun i => Y i≠0)).filter (fun i => (Y i).natAbs-1=j)).card:ℝ) ≤
      2*(row r U d (j+1:ℝ)+if D%3=0∨(3:ℤ)∣(j:ℤ)+1 then row r U d (j+1:ℝ) else 0):=by
  classical
  let a:=(j:ℤ)+1
  have sub:((S.filter (fun i => Y i≠0)).filter (fun i => (Y i).natAbs-1=j)) ⊆
      S.filter (fun i => Y i=a) ∪ S.filter (fun i => Y i= -a):=by
    intro i hi
    simp only [mem_filter,mem_union,a] at hi ⊢
    obtain ⟨⟨hi,e⟩,b⟩:=hi
    rcases (show Y i=(j:ℤ)+1∨Y i= -((j:ℤ)+1) by omega) with k|k
    · exact .inl ⟨hi,k⟩
    · exact .inr ⟨hi,k⟩
  have e:=card_le_card sub |>.trans (card_union_le _ _)
  have z:=c.single ub U d hu hd a
  have w:=c.single ub U d hu hd (-a)
  have neg:row r U d (-((a:ℤ):ℝ))=row r U d (a:ℝ):=by simp [row]
  simp only [Int.cast_neg,neg,dvd_neg] at w
  unfold a at z w
  push_cast at z w
  rw [two_mul]
  apply le_trans _ (add_le_add z w)
  exact_mod_cast e
theorem Chart.total (c:Chart S D r P X Y) {T:ℝ} (hT:0<T)
    (ub:∀ i∈S,(P i:ℝ) ≤ T) (hD:0<D) :
    (S.card:ℝ) ≤ 2+2*(loss D*(4/3 * √(r*T)/√D+49/135*T/√D)):=by
  let U := √(r*T)
  let d := √(D:ℝ)
  have rp:0<r:=(show 0<r by have:=c.large;omega)
  have u:0 < U:=by unfold U;positivity
  have h:0 < d:=by unfold d;positivity
  have hu:U^2=r*T:=Real.sq_sqrt (by positivity)
  have hd:d^2=D:=Real.sq_sqrt (by positivity)
  let a := ⌊U/d⌋₊
  have ha:d*a ≤ U:=by rw [mul_comm]; exact (le_div_iff₀ h).mp (Nat.floor_le (by positivity))
  let G:=S.filter (fun i => Y i≠0)
  have g:Set.MapsTo (fun i => (Y i).natAbs-1) (G:Set ι) (range a:Set ℕ):=by
    intro i hi
    obtain ⟨hi,b⟩:=mem_filter.mp hi
    have e:(X i:ℝ)^2+D*(Y i:ℝ)^2=(r:ℝ)*P i:=by exact_mod_cast c.eqn i hi
    have k:(↑(Y i).natAbs:ℝ) ≤ U/d:=by
      rw [le_div_iff₀ h]
      apply le_of_sq_le_sq _ u.le
      have j:((Y i).natAbs:ℝ) = |(Y i:ℝ)| := by rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
      rw [mul_pow,hd,hu,j,sq_abs]
      linarith [sq_nonneg (X i:ℝ),mul_le_mul_of_nonneg_left (ub i hi) (show (0:ℝ)≤r by positivity)]
    have f:(Y i).natAbs ≤ a:=Nat.le_floor k
    exact mem_range.mpr (show (Y i).natAbs-1 < a by omega)
  rw [← card_filter_add_card_filter_not (s:=S) (fun i => Y i=0),Nat.cast_add]
  refine add_le_add (by exact_mod_cast c.at_zero) ?_
  change (G.card:ℝ) ≤ _
  rw [card_eq_sum_card_fiberwise g,Nat.cast_sum]
  apply le_trans (Finset.sum_le_sum (fun j _ => c.both ub U d hu hd j))
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  by_cases m:D%3=0
  · simp only [m,true_or,if_true,loss]
    refine (add_le_add (rows_sum r u h a ha) (rows_sum r u h a ha)).trans ?_
    change _ ≤ 3/2*(4/3*U/d+49/135*T/d)
    rw [hu]
    exact le_of_eq (by field_simp;ring)
  simp only [m,false_or,triple_sum,loss,if_false,one_mul]
  have h3:3*d*(a/3:ℕ) ≤ U:=by
    have e:(3:ℝ)*(a/3:ℕ) ≤ a:=by exact_mod_cast (show 3*(a/3)≤a by omega)
    linarith [mul_le_mul_of_nonneg_left e h.le]
  refine (add_le_add (rows_sum r u h a ha) (rows_sum r u (by positivity:0<3*d) _ h3)).trans ?_
  change _ ≤ 4/3*U/d+49/135*T/d
  rw [hu]
  exact le_of_eq (by field_simp;ring)
end Rows
end PowerEight.Fan.Ham
open Finset
namespace PowerEight.Fan.Ham
namespace Rows
variable {ι:Type*} {S:Finset ι} {D r:ℕ} {P:ι → ℕ} {X Y:ι → ℤ}
open Real
lemma Chart.subset (c:Chart S D r P X Y) {F:Finset ι} (g:F ⊆ S) :
    Chart F D r P X Y where
  prime:=c.prime
  large:=c.large
  res:=c.res
  eqn i e:=c.eqn i (g e)
  primes i e:=c.primes i (g e)
  unique i h j k:=c.unique i (g h) j (g k)
  stride i h j k:=c.stride i (g h) j (g k)
open A004432PrimeMass
lemma Chart.linear (c:Chart S D r P X Y) {T:ℝ} (hT:0<T)
    (ub:∀ i∈S,(P i:ℝ) ≤ T) (hD:0<D) (big:20≤r)
    (b : √(D:ℝ) ≤ r) (m:(r:ℝ)-1 ≤ T) :
    (S.card:ℝ) ≤ (loss D*5*√((r:ℝ)-1)/√D)*√T+(loss D*(91/125)/√D)*T:=by
  apply le_trans (c.total hT ub hD)
  have pos:0<√(D:ℝ):=by positivity
  set a:=(r:ℝ)-1
  have j:20≤(r:ℝ):=by exact_mod_cast big
  have g:0<a:=by unfold a;linarith
  have z:(r:ℝ) ≤ 16/15*a:=by unfold a;linarith
  have e : √(r*T) ≤ 16/15*(√a*√T):=by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity),mul_pow,mul_pow,Real.sq_sqrt g.le,Real.sq_sqrt hT.le]
    nlinarith only [mul_le_mul_of_nonneg_right z hT.le,mul_nonneg g.le hT.le]
  have l : √(D:ℝ) ≤ 16/15*(√a*√T):=by
    apply (b.trans z).trans
    have r:=Real.sqrt_le_sqrt m
    nlinarith only [mul_le_mul_of_nonneg_left r (sqrt_nonneg a),Real.sq_sqrt g.le,sq (√a)]
  have d:=loss_ge D
  have p:0≤loss D:=by linarith
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right d pos.le,mul_le_mul_of_nonneg_left e p,
    mul_le_mul_of_nonneg_left l p,mul_nonneg p hT.le,pos]
noncomputable def rate (R D:ℕ):=loss D*(91/250*log (R:ℝ)^2+90)/√D
lemma w_arithmetic (a:ℝ) (R D:ℕ) (hs:0<D) (ha:0<a) :
    loss D*5*√a/√D*(2*(log a+1)/√a)+(loss D*(91/125)/√D)*(log a+(log (R:ℝ)^2-log a^2)/2) ≤
      rate R D:=by
  unfold rate
  have p:0 < loss D:=by linarith [loss_ge D]
  have g:=Real.sqrt_pos.mpr ha
  field_simp
  nlinarith [sq_nonneg (91*log a-1341)]
lemma Chart.weigh (c:Chart S D r P X Y) {R:ℕ}
    (lo:∀ i∈S,r≤P i) (ub:∀ i∈S,P i≤R)
    (hD:0<D) (big:20≤r) (b : √(D:ℝ) ≤ r) (le:r≤R) :
    ∑ i∈S,weight (P i) ≤ rate R D:=by
  have l:0<loss D:=by linarith [loss_ge D]
  let a:=(r:ℝ)-1
  have e:exp 1 ≤ a:=by unfold a;linarith [Real.exp_one_lt_three,show (20:ℝ)≤r by exact_mod_cast big]
  have g:a≤(R:ℝ):=by unfold a;linarith [show (r:ℝ)≤R by exact_mod_cast le]
  have h:0<a:=(exp_pos _).trans_le e
  let B:=fun k => ((S.filter (fun i => P i=k)).card:ℝ)
  have count (t:ℝ) (ht:t∈Set.Icc a (R:ℝ)) :
      ∑ k ∈ Icc 0 ⌊t⌋₊,B k ≤ (loss D*5*√a/√D)*√t+(loss D*(91/125)/√D)*t:=by
    unfold B
    rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
    apply (c.subset (filter_subset _ _)).linear (h.trans_le ht.1) _ hD big b ht.1
    intro i hi
    have hi':=(mem_Icc.mp (mem_filter.mp hi).2).2
    exact (Nat.cast_le.mpr hi').trans (Nat.floor_le (h.le.trans ht.1))
  have W:=A004432Spacing.root_weight B (fun k => Nat.cast_nonneg _) (by positivity:0 ≤ loss D*5*√a/√D) e g count
  rw [Nat.floor_natCast] at W
  have loc:∀ i ∈ S,P i∈Ioc ⌊a⌋₊ R:=by
    intro i hi
    refine mem_Ioc.mpr ⟨?_,ub _ hi⟩
    have m:(↑⌊a⌋₊:ℝ) < r:=(Nat.floor_le h.le).trans_lt (by unfold a;linarith)
    exact lt_of_lt_of_le (by exact_mod_cast m : ⌊a⌋₊ < r) (lo _ hi)
  rw [← sum_fiberwise_of_maps_to loc]
  apply le_trans _ (W.trans (w_arithmetic a _ _ hD h))
  apply sum_le_sum
  intro k _
  have u : ∑ i ∈ S.filter (fun i => P i=k),A004432PrimeMass.weight (P i) =
      ∑ _i ∈ S.filter (fun i => P i=k),A004432PrimeMass.weight k :=
    sum_congr rfl (fun _ l => by rw [(mem_filter.mp l).2])
  rw [u,sum_const,nsmul_eq_mul,mul_comm]
  exact le_rfl
lemma rate_pos (R D:ℕ):0≤rate R D:=by
  have p:0 < loss D:=by linarith [loss_ge D]
  unfold rate; positivity
lemma weigh_target {v w:Vec} (hv:N v=D) (hd:400≤D)
    (hs:Lane.Clean v) (hm:D%3≠1) {R:ℕ}
    {A:ι → Q} (inj:Set.InjOn A S)
    (pv:∀ i∈S,Reg (P i)∧mag (A i)=P i∧spin (A i) v w)
    (lo:∀ i∈S,√(D:ℝ) ≤ P i) (ub:∀ i∈S,P i≤R) :
    ∑ i∈S,weight (P i) ≤ rate R D:=by
  have hl (i) (hi:i∈S):20≤P i:=by
    have b:(20:ℝ) ≤ √(D:ℝ):=by
      apply Real.le_sqrt_of_sq_le;norm_num;exact_mod_cast hd
    exact_mod_cast b.trans (lo _ hi)
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,sum_empty]; exact rate_pos _ _
  obtain ⟨b,hb,m⟩:=S.exists_min_image P h
  have hD:0<D:=by omega
  obtain ⟨X,Y,C⟩:=coordinates hv hD hs hm inj (P:=P)
    (fun i hi => ⟨(pv i hi).1,lt_of_lt_of_le (by decide:3<20) (hl _ hi),(pv _ hi).2⟩) hb
  exact C.weigh m ub hD (hl _ hb) (lo _ hb) (ub _ hb)
def Pool (v:Vec) (D r k:ℕ):=∃ S:Finset Q,S.card=k ∧
  ∀ a∈S,mag a=r∧∃ w,N w=D∧spin a v w
lemma pool {I:Type} [Fintype I] {v:Vec} {k:ℕ} (hk:(univ:Finset I).card=k)
    (x:∃ (W:I → Vec) (A:I → Q),Function.Injective A ∧
    ∀ i,N (W i)=D∧mag (A i)=r∧spin (A i) v (W i)):Pool v D r k:=by
  classical
  obtain ⟨W,A,e,h⟩:=x
  refine ⟨univ.image A,(card_image_of_injective _ e).trans hk,?_⟩
  intro a ha
  obtain ⟨i,_,rfl⟩:=mem_image.mp ha
  exact ⟨(h i).2.1,W i,(h i).1,(h i).2.2⟩
def Maximal (v:Vec) (D B:ℕ) :=
  ∀ S:Finset Vec,(∀ w∈S,N w=D∧congruent v w) → S.card≤B
lemma aggregate {v:Vec} (hv:N v=D) (hd:400≤D) (hs:Lane.Clean v)
    (hm:D%3≠1) {B R:ℕ} (cap:Maximal v D B)
    {k:ι → ℕ} (inj:Set.InjOn P S)
    (ok:∀ i∈S,Reg (P i) ∧ √(D:ℝ) ≤ P i∧P i ≤ R∧Pool v D (P i) (k i)) :
    ∑ i∈S,k i*weight (P i) ≤ B*rate R D:=by
  classical
  have haveT (i:ι):∃ T:Finset Q,i ∈ S → T.card=k i ∧
      ∀ a∈T,mag a=P i∧∃ w,N w=D∧spin a v w:=by
    by_cases h:i∈S
    · obtain ⟨T,g⟩:=(ok i h).2.2.2
      exact ⟨T,fun _ => g⟩
    exact ⟨∅,fun e => (h e).elim⟩
  choose T hT using haveT
  let G:=S.biUnion T
  let p (a:Q):=(mag a).toNat
  have each (a:Q) (ha:a ∈ G) :
      (Reg (p a) ∧ √(D:ℝ) ≤ p a∧p a≤R)∧mag a=p a∧∃ w,N w=D∧spin a v w:=by
    obtain ⟨i,h,l⟩:=mem_biUnion.mp ha
    have j:=(hT i h).2 a l
    rw [show p a=P i by unfold p;rw [j.1,Int.toNat_natCast]]
    have g:=ok i h
    exact ⟨⟨g.1,g.2.1,g.2.2.1⟩,j⟩
  have haveW (a:Q):∃ w,a∈G → N w=D∧spin a v w:=by
    by_cases h:a∈G
    · obtain ⟨w,l⟩:=(each a h).2.2
      exact ⟨w,fun _ => l⟩
    exact ⟨v,fun e => (h e).elim⟩
  choose w hw using haveW
  have c:(G.image w).card ≤ B:=by
    apply cap
    intro b hb
    obtain ⟨a,h,rfl⟩:=mem_image.mp hb
    exact ⟨(hw _ h).1,odd_spin (hw _ h).2 (by rw [(each a h).2.1];exact (each a h).1.1.2.1)⟩
  have b (x) (_hx:x∈G.image w) :
      ∑ a ∈ G.filter (fun a => w a=x),weight (p a) ≤ rate R D:=by
    apply weigh_target (w:=x) hv hd hs hm (A:=id) (fun _ _ _ _ e => e)
    · intro a ha
      obtain ⟨h,g⟩:=mem_filter.mp ha
      exact ⟨(each a h).1.1,(each a h).2.1,g ▸ (hw a h).2⟩
    · exact fun a h => (each a (mem_filter.mp h).1).1.2.1
    · exact fun a h => (each a (mem_filter.mp h).1).1.2.2
  have u:=Finset.sum_le_sum b
  rw [sum_fiberwise_of_maps_to (fun a (h:a∈G) => mem_image_of_mem w h)
    (fun a => weight (p a)),sum_const,nsmul_eq_mul] at u
  apply le_trans _ (u.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr c) (rate_pos _ _)))
  have dis:(S:Set ι).PairwiseDisjoint T:=by
    intro i hi j hj ne
    rw [Function.onFun,disjoint_left]
    intro a e f
    exact ne (inj hi hj (by exact_mod_cast ((hT i hi).2 a e).1.symm.trans ((hT j hj).2 a f).1))
  unfold G
  rw [sum_biUnion dis]
  refine le_of_eq (sum_congr rfl ?_)
  intro i hi
  rw [← (hT i hi).1,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun a h => by unfold p;rw [((hT i hi).2 a h).1,Int.toNat_natCast]
lemma reg {p:ℕ} (s:Split D p):Reg p :=
  ⟨(Eleven.iPrime s.1).squarefree,odd_large s.1 (by have:=s.2.1;omega)⟩
lemma packed (L:Lift) {v:Vec} (hv:N v=D) (hd:400≤D) (hs:Lane.Clean v)
    (hm:D%3≠1) {B R:ℕ} (cap:Maximal v D B)
    (H A:Finset ℕ)
    (h:∀ p∈H,Split D p ∧ √(D:ℝ) ≤ p∧p≤R)
    (g:∀ q∈A,Split D q∧∀ p∈H,q<p∧p*q≤R) :
    16*(∑ p∈H,weight p)+32*(∑ p∈H,∑ q∈A,weight (p*q)) ≤ B*rate R D:=by
  let S:=H.disjSum (H ×ˢ A)
  let f:ℕ ⊕ ℕ × ℕ → ℕ:=Sum.elim id (fun a => a.1*a.2)
  let k:ℕ ⊕ ℕ × ℕ → ℕ:=Sum.elim (fun _ => 16) (fun _ => 32)
  have ne {p r s:ℕ} (a:p∈H) (b:r∈H) (c:s∈A) (e:p=r*s):False:=by
    have u:=(h p a).1.1
    have t:=(Nat.prime_dvd_prime_iff_eq (h r b).1.1 u).mp (show r∣p by rw [e]; exact dvd_mul_right _ _)
    have l:r<r*s:=lt_mul_of_one_lt_right (h r b).1.1.pos (g s c).1.1.one_lt
    omega
  have ij:Set.InjOn f S:=by
    rintro (p|⟨p,q⟩) hp (r|⟨r,s⟩) hr e <;>
      simp only [S,mem_coe,inl_mem_disjSum,inr_mem_disjSum,mem_product] at hp hr
    · exact congrArg Sum.inl (show p=r from e)
    · exact (ne hp hr.1 hr.2 e).elim
    · exact (ne hr hp.1 hp.2 e.symm).elim
    · change p*q=r*s at e
      have pr:=(h p hp.1).1.1
      have l:s<p:=((g s hr.2).2 p hp.1).1
      have x:=(pr.dvd_mul.mp (show p∣r*s by rw [←e];exact dvd_mul_right _ _)).resolve_right
        (Nat.not_dvd_of_pos_of_lt (g s hr.2).1.1.pos l)
      have y:=(Nat.prime_dvd_prime_iff_eq pr (h r hr.1).1.1).mp x
      subst r
      rw [mul_left_cancel₀ pr.ne_zero e]
  have ok:∀ i∈S,Reg (f i) ∧ √(D:ℝ) ≤ f i∧f i≤R∧Pool v D (f i) (k i):=by
    rintro (p|⟨p,q⟩) hi
    · obtain ⟨a,b,d⟩:=h _ (inl_mem_disjSum.mp hi)
      exact ⟨reg a,b,d,pool (k:=16) (I:=Label) (by decide) (supply L hv a)⟩
    obtain ⟨hp,hq⟩:=mem_product.mp (inr_mem_disjSum.mp hi)
    obtain ⟨a,b,_⟩:=h p hp
    obtain ⟨e,u⟩:=g q hq
    obtain ⟨l,t⟩:=u p hp
    have y:=l.ne'
    have w:Reg (p*q):=by
      unfold Reg; rw [Nat.cast_mul]
      refine ⟨prod_sf a.1 e.1 y,?_,?_⟩
      · rw [Int.mul_emod,(reg a).2.1,(reg e).2.1];decide
      · rw [(show Prime (3:ℤ) by decide).dvd_mul]
        exact not_or.mpr ⟨(reg a).2.2,(reg e).2.2⟩
    exact ⟨w,b.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_right p e.1.pos)),t,
      pool (k:=32) (I:=Bool × Label) (by decide) (supply2 L hv a e y)⟩
  have j:=aggregate hv hd hs hm cap ij ok
  unfold S at j
  rw [sum_disjSum,sum_product] at j
  simpa only [Finset.mul_sum,k,f,Sum.elim_inl,Sum.elim_inr,id_eq,Nat.cast_ofNat] using j
lemma two_log {m n:ℕ} {t:ℝ} (a:0< m) (b:0<n)
    (x:log m≤3*t) (y:2*log n≤t) :
    7/3*weight m*weight n ≤ t*weight (m*n):=by
  unfold weight
  have i:0<(m:ℝ):=by positivity
  have j:0<(n:ℝ):=by positivity
  rw [Nat.cast_mul,log_mul i.ne' j.ne']
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right x (log_natCast_nonneg n),
    mul_le_mul_of_nonneg_right y (log_natCast_nonneg m)]
lemma upper_log {B R D:ℕ} {t M y:ℝ} (h:M ≤ B*rate R D) (ht:29≤t)
    (hd:0<D) (m:log R ≤ y*t)
    (hB:B*loss D*t≤19/5*√D) :
    M*t ≤ 19/5*(91/250*(y*t)^2+90):=by
  have s:0<√(D:ℝ):=by positivity
  have a:0<t:=by linarith
  have b:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_natCast_nonneg R) m 2)
    (show (0:ℝ)≤91/250 by norm_num)
  apply (mul_le_mul_of_nonneg_right h a.le).trans
  unfold rate
  have f:=mul_le_mul_of_nonneg_right hB
    (show 0≤91/250*log (R:ℝ)^2+90 by positivity)
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ s]
  nlinarith only [f,mul_le_mul_of_nonneg_right b s.le]
lemma mix {s x z t:ℝ} (h:29≤t) (m:177/200*t ≤ s+x) (u:x≤t/2)
    (i:7/3*s*x≤t*z) (a:16*s*t≤19/5*(91/250*(3*t)^2+90))
    (b:(16*s+32*z)*t≤19/5*(91/250*(7/2*t)^2+90)):False:=by
  have e:29^2≤t^2:=by nlinarith
  by_cases l:40*x≤3*t
  · nlinarith only [e,a,mul_le_mul_of_nonneg_right (show 81/100*t≤ s by linarith) (by linarith:0≤t)]
  nlinarith only [b,i,e,mul_le_mul_of_nonneg_right m (show 0≤16*t+224/3*x by linarith),
    mul_nonneg (show 0≤40*x-3*t by linarith) (show 0≤t-2*x by linarith)]
open Classical
lemma half_log {L D:ℕ} (hl:16≤L) (hd:(L:ℝ)≤√D) :
    ∑ p∈bank D L,weight p ≤ log (4*D:ℕ)/2:=by
  have h:Disjoint (bank D L) (Nat.primesLE 16):=by
    rw [disjoint_left]
    intro p hp h
    exact (not_le_of_gt (mem_filter.mp hp).2.2.1) ((Nat.mem_primesLE.mp h).1.trans (by decide))
  have g:bank D L ∪ Nat.primesLE 16 ⊆ Nat.primesLE L:=by
    intro p hp
    rcases mem_union.mp hp with b|b
    · exact (mem_filter.mp b).1
    obtain ⟨u,e⟩:=Nat.mem_primesLE.mp b
    exact Nat.mem_primesLE.mpr ⟨u.trans hl,e⟩
  have f:=sum_le_sum_of_subset_of_nonneg (f:=weight) g (fun p _ _ => W p)
  rw [sum_union h] at f
  have b:tp L < log L+3/2:=(A004432Det.Primes.lemmaTwoA L (by omega)).2
  have d:(L:ℝ)^2≤((4*D:ℕ):ℝ):=by
    have j:=pow_le_pow_left₀ (Nat.cast_nonneg L) hd 2
    rw [sq_sqrt (Nat.cast_nonneg _)] at j
    exact j.trans (Nat.cast_le.mpr (by omega))
  have z:=log_le_log (by positivity) d
  rw [log_pow] at z
  push_cast only [Nat.cast_ofNat] at z
  change _+tp 16 ≤ tp L at f
  linarith [small.1]
lemma lower_aux {v:Vec} (hv:N v=D) (hs:Lane.Clean v) (hm:D%3≠1)
    (hd:10^8≤D) (ht:29≤log (4*D:ℕ)) {B:ℕ} (cap:Maximal v D B)
    (R L:ℕ) (u:L≤R) (hl:16≤L) (l:(L:ℝ)≤√(D:ℝ)) (l' : √(D:ℝ)< L+1)
    (y:log R=3*log (4*D:ℕ)) (z:2*log L≤log (4*D:ℕ))
    (hmass:177/200*log (4*D:ℕ) ≤ ∑ p∈bank D R,weight p) :
    19/5*√D < B*loss D*log (4*D:ℕ):=by
  by_contra! c
  let t:=log (4*D:ℕ)
  let A:=bank D L
  let H:=bank D R \ A
  have ds:0<D:=by omega
  have sub:A⊆bank D R:=by
    intro p hp
    obtain ⟨a,g⟩:=mem_filter.mp hp
    obtain ⟨b,f⟩:=Nat.mem_primesLE.mp a
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨b.trans u,f⟩,g⟩
  have a (q) (hq:q∈A):Split D q∧q≤L:=by
    obtain ⟨b,f⟩:=mem_filter.mp hq
    exact ⟨f,(Nat.mem_primesLE.mp b).1⟩
  have h (p) (hp:p∈H):Split D p∧L<p∧p≤R:=by
    obtain ⟨b,j⟩:=mem_sdiff.mp hp
    obtain ⟨m,o⟩:=mem_filter.mp b
    exact ⟨o,lt_of_not_ge (fun e => j (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨e,o.1⟩,o⟩)),
      (Nat.mem_primesLE.mp m).1⟩
  have g (p) (hp:p∈H):Split D p ∧ √(D:ℝ) ≤ p∧p≤R :=
    ⟨(h p hp).1,l'.le.trans (by exact_mod_cast (h p hp).2.1),(h p hp).2.2⟩
  have Lft:Lift:=A004432Congruence.exists_norm_lift
  have f:=packed Lft hv (by omega) hs hm cap H ∅ g (by simp)
  simp only [sum_empty,sum_const_zero,mul_zero,add_zero] at f
  have b:=packed Lft hv (by omega) hs hm cap H A (R:=R*L)
    (fun p hp => ⟨(g p hp).1,(g p hp).2.1,(g p hp).2.2.trans (Nat.le_mul_of_pos_right _ (by omega))⟩)
    (fun q hq => ⟨(a q hq).1,fun p hp => ⟨lt_of_le_of_lt (a q hq).2 (h p hp).2.1,
      Nat.mul_le_mul (h p hp).2.2 (a q hq).2⟩⟩)
  have w:log (↑(R*L):ℝ)≤7/2*t:=by
    have r1:0 < (R:ℝ):=Nat.cast_pos.mpr (by omega)
    have l1:0 < (L:ℝ):=Nat.cast_pos.mpr (by omega)
    rw [Nat.cast_mul,log_mul r1.ne' l1.ne',y]
    unfold t
    linarith only [z]
  have he:=hmass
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
  have i:=(h p hp).1.1.pos
  have j:=(a q hq).1.1.pos
  exact two_log i j ((log_le_log (by positivity) (Nat.cast_le.mpr (h p hp).2.2)).trans y.le)
    (by linarith only [z,log_le_log (by positivity:0<(q:ℝ)) (Nat.cast_le.mpr (a q hq).2)])
theorem lower {v:Vec} (hv:N v=D) (hs:Lane.Clean v) (hm:D%3≠1)
    (hd:10^8≤D) (ht:29≤log (4*D:ℕ)) {B:ℕ} (cap:Maximal v D B) :
    19/5*√D < B*loss D*log (4*D:ℕ):=by
  let L := ⌊√(D:ℝ)⌋₊
  let R:=(4*D)^3
  let t:=log (4*D:ℕ)
  have hl:16≤L:=Nat.le_floor (Real.le_sqrt_of_sq_le (by norm_num;exact_mod_cast (by omega:256≤D)))
  have l:(L:ℝ)≤√(D:ℝ):=Nat.floor_le (by positivity)
  have l2:(L:ℝ)^2≤((4*D:ℕ):ℝ):=by
    have j:=pow_le_pow_left₀ (Nat.cast_nonneg L) l 2
    rw [sq_sqrt (Nat.cast_nonneg _)] at j
    exact j.trans (Nat.cast_le.mpr (by omega))
  have u:L ≤ R:=by
    have l3:L^2 ≤ 4*D:=Nat.cast_le (α:=ℝ) |>.mp (by rw [Nat.cast_pow];exact l2)
    have j:L ≤ L^2:=Nat.le_pow (by decide)
    have e:4*D ≤ (4*D)^3:=Nat.le_pow (by decide)
    exact j.trans (l3.trans e)
  have y:log R=3*t:=by
    unfold R
    rw [Nat.cast_pow,log_pow];norm_num [t]
  have z:2*log L≤t:=by
    have e:=log_le_log (by positivity) l2
    rw [log_pow] at e
    norm_num only [Nat.cast_ofNat] at e
    exact e
  exact lower_aux hv hs hm hd ht cap R L u hl l (Nat.lt_floor_add_one _) y z (mass hd ht)
end Rows
end PowerEight.Fan.Ham
namespace PowerEight.Fan
namespace Beam
open Real Finset
def vc (x y:Vec):Vec :=
  ⟨x.y*y.z-x.z*y.y,x.z*y.x-x.x*y.z,x.x*y.y-x.y*y.x⟩
def ray (a:Nat → Vec) (i:Nat):=vc (a i) (a (i+1))
lemma da (r v w:Vec):dot r (add v w)=dot r v+dot r w:=by
  simp only [add,dot];ring
lemma ds (r v w:Vec):dot r (sub v w)=dot r v-dot r w:=by
  simp only [sub,dot];ring
lemma dn (r v:Vec):dot (neg r) v = -dot r v:=by simp [neg,sm,dot];ring
structure Hull (n:ℕ) (a:ℕ → Vec):Prop where
  pos:0<n
  per:∀ i,a (i+n)=a i
  inside:∀ i<n,0≤dot (a i) (ray a 0)
  right:∀ i<n,0<dot (a i) (ray a (i+1))
lemma period {α:Type} {a:ℕ → α} {n:ℕ} (u:0<n) (e:∀ i,a (i+n)=a i) (i:ℕ) :
    a i=a (i%n):=by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases b:i<n
    · rw [Nat.mod_eq_of_lt b]
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le' (le_of_not_gt b)
    rw [e,Nat.add_mod_right]
    exact ih j (by omega)
variable {n:ℕ} {a:ℕ → Vec} {v:Vec}
lemma Hull.decomp (ha:Hull n a) (hv:∀ i<n,0<dot (a i) v) :
    ∃ (i:ℕ) (b t d e:ℤ),0<b∧0<t∧0≤d∧0≤e ∧
      sm b v=add (sm t (ray a 0)) (add (sm d (ray a i)) (sm e (ray a (i+1)))):=by
  have hp:=ha.pos
  let r:=ray a 0
  have u (i):0<dot (a i) (ray a (i+1)):=by
    have h:∀ j,dot (a (j+n)) (ray a (j+n+1))=dot (a j) (ray a (j+1)):=by
      intro j;unfold ray;rw [ha.per,Nat.add_right_comm j n 1,ha.per,
        Nat.add_right_comm (j+1) n 1,ha.per]
    rw [period (a:=fun j => dot (a j) (ray a (j+1))) hp h i]
    exact ha.right _ (Nat.mod_lt _ hp)
  let S:=(range n).filter (fun j => 0<dot (a j) r)
  have hS:S.Nonempty:=by
    refine ⟨n-1,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩⟩
    have h:=u (n-1)
    rw [Nat.sub_add_cancel hp] at h
    simpa [ray,show a n=a 0 by simpa using ha.per 0,
      show a (n+1)=a 1 by rw [add_comm];exact ha.per 1,r] using h
  obtain ⟨j,hj,hm⟩:=exists_min_image S (fun j => (dot (a j) v:ℚ)/dot (a j) r) hS
  have jp:=(mem_filter.mp hj).2
  have jv:=hv j (mem_range.mp (mem_filter.mp hj).1)
  let w:=sub (sm (dot (a j) r) v) (sm (dot (a j) v) r)
  have hw (i):0≤dot (a i) w:=by
    rw [period hp ha.per i]
    have hi:=Nat.mod_lt i hp
    generalize i%n=k at *
    unfold w;rw [ds,dot_right,dot_right,sub_nonneg]
    rcases (ha.inside k hi).eq_or_lt with e|l
    · unfold r;rw [←e,mul_zero];exact (mul_pos jp (hv k hi)).le
    have h:=(div_le_div_iff₀ (by exact_mod_cast jp:(0:ℚ)<dot (a j) r)
      (by exact_mod_cast l:(0:ℚ)<dot (a k) r)).mp (hm k (mem_filter.mpr ⟨mem_range.mpr hi,l⟩))
    rw [mul_comm (dot (a j) r)]
    exact_mod_cast h
  let i:=j+n-1
  have m:a (i+1)=a j:=by rw [show i+1=j+n by unfold i;omega,ha.per]
  have z:dot (a (i+1)) w=0:=by unfold w;rw [m,ds,dot_right,dot_right,mul_comm];ring
  let B:=dot (a i) (ray a (i+1))
  have hB:0<B:=u i
  have h:sm B w=add (sm (dot (a (i+2)) w) (ray a i)) (sm (dot (a i) w) (ray a (i+1))):=by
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
def mu (p x:Vec):Vec:=⟨p.x*x.x,p.y*x.y,p.z*x.z⟩
def Q (p x:Vec):=dot (mu p x) x
def Pos (p:Vec):=0<p.x∧0<p.y∧0<p.z
def alt (p:Vec):Vec:=⟨p.y*p.z,p.z*p.x,p.x*p.y⟩
def vol (p:Vec):=p.x*p.y*p.z
noncomputable def L (p x:Vec):ℝ := √(Q p x:ℝ)
def locr (x:Nat):Nat :=
  Nat.rec (motive:=fun _ => Nat → Nat) (fun _ => 0)
   (fun i f n =>
     let w:=1 <<< i
     let m:=n >>> w
     if m=0 then f n else w+f m) 9 x
def up (b:Int):Int :=
  let n:=b.toNat
  let t:=Nat.rec (1 <<< ((locr n/2)+1)) (fun _ g => (g+n/g)/2) 8+1
  if n<t^2 then ↑t else ↑n+1
def Y:ℤ:=68719476736
def size (p x:Vec):=up (Q p x*Y^2)
def dual (p x:Vec):=up ((Q (alt p) x*Y^2)/vol p)
lemma y0:0<Y:=by decide
lemma y1:(0:ℝ)<Y:=by exact_mod_cast y0
variable {p:Vec}
lemma qp (h:Pos p) (x):0≤Q p x:=by
  obtain ⟨a,b,c⟩:=h
  simp only [Q,mu,dot,mul_assoc,←sq]
  positivity
lemma lp (p x):0≤L p x:=sqrt_nonneg _
lemma ls (h:Pos p) (x):L p x ^ 2=Q p x:=sq_sqrt (by exact_mod_cast qp h x)
lemma lsm (p x:Vec) {u:ℤ} (hu:0≤u):L p (sm u x)=u*L p x:=by
  have g:Q p (sm u x)=u^2*Q p x:=by simp only [Q,dot,mu,sm];ring
  unfold L;rw [g]
  push_cast
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by exact_mod_cast hu)]
lemma cs (h:Pos p) (q x:Vec) :
    vol p*dot q x ^ 2 ≤ Q (alt p) q*Q p x:=by
  obtain ⟨a,b,c⟩:=h
  have e:Q (alt p) q*Q p x - vol p*dot q x ^ 2 =
      p.z*(p.y*q.x*x.y-p.x*q.y*x.x)^2+
      p.x*(p.z*q.y*x.z-p.y*q.z*x.y)^2+
      p.y*(p.x*q.z*x.x-p.z*q.x*x.z)^2:=by
    simp only [vol,Q,mu,alt,dot];ring
  rw [←sub_nonneg,e]
  positivity
lemma vp (h:Pos p):0<vol p:=mul_pos (mul_pos h.1 h.2.1) h.2.2
lemma tri (h:Pos p) (x y:Vec):L p (add x y) ≤ L p x+L p y:=by
  have e:Q (alt p) (mu p x)=vol p*Q p x:=by simp only [Q,mu,vol,alt,dot];ring
  have u:=cs h (mu p x) y
  rw [e,mul_assoc] at u
  have z:=le_of_mul_le_mul_left u (vp h)
  have j:(dot (mu p x) y:ℝ) ≤ L p x*L p y:=by
    apply le_of_sq_le_sq _ (mul_nonneg (lp _ _) (lp _ _))
    rw [mul_pow,ls h,ls h]
    exact_mod_cast z
  have r:Q p (add x y)=Q p x+Q p y+2*dot (mu p x) y:=by simp only [Q,mu,dot,add];ring
  apply le_of_sq_le_sq _ (add_nonneg (lp _ _) (lp _ _))
  rw [ls h,r,add_sq,ls h,ls h]
  push_cast;linarith
lemma up_sq (b:ℤ):b < up b ^ 2:=by
  unfold up
  dsimp only
  split
  · rename_i h
    have e:=Nat.cast_lt (α:=ℤ) |>.mpr h
    rw [Nat.cast_pow] at e
    exact lt_of_le_of_lt (Int.self_le_toNat b) e
  have e:=Int.self_le_toNat b
  nlinarith [sq_nonneg (b.toNat:ℤ)]
lemma up0 (b:ℤ):0 < up b:=by
  unfold up;dsimp only;split <;> positivity
lemma rootbound (z s:ℤ) (h:0<s) (e:z*Y^2<s^2):(Y:ℝ) * √(z:ℝ) ≤ s:=by
  rw [mul_comm,←le_div_iff₀ y1,Real.sqrt_le_iff]
  refine ⟨(div_pos (Int.cast_pos.mpr h) y1).le,?_⟩
  rw [div_pow,le_div_iff₀ (pow_pos y1 2)]
  exact_mod_cast e.le
lemma lsize (p x:Vec):(Y:ℝ)*L p x ≤ size p x :=
  rootbound (Q p x) _ (up0 _) (up_sq _)
lemma dsize (h:Pos p) (q x:Vec):(Y:ℝ)*dot q x ≤ dual p q*L p x:=by
  have v:=vp h
  have b:Q (alt p) q*Y^2 ≤ dual p q^2*vol p :=
    (Int.ediv_lt_iff_lt_mul v).mp (up_sq _) |>.le
  have f:=mul_le_mul_of_nonneg_right (cs h q x) (sq_nonneg Y)
  have g:=mul_le_mul_of_nonneg_right b (qp h x)
  have t:Y^2*dot q x^2 ≤ dual p q^2*Q p x:=by
    apply le_of_mul_le_mul_left _ v
    linarith only [f,g]
  apply le_of_sq_le_sq _ (mul_nonneg (by exact_mod_cast (up0 _).le) (lp _ _))
  rw [mul_pow,mul_pow,ls h]
  exact_mod_cast t
lemma rr (h:Hull n a) (i):ray a i=ray a (i%n):=by
  apply period h.pos _ i
  intro j;unfold ray;rw [h.per,Nat.add_right_comm,h.per]
lemma extend (h:Hull n a) (w:∀ i<n,0<dot (a i) v) (f:Vec → ℝ)
    (a1:∀ x y,f (add x y) ≤ f x+f y)
    (a2:∀ (t:ℤ),0≤t → ∀ x,f (sm t x)=t*f x)
    (a3:∀ i<n,f (ray a i)≤0) :
    f v≤0∧(f (ray a 0)<0 → f v<0):=by
  obtain ⟨i,b,t,d,e,bp,tp,dp,ep,l⟩:=h.decomp w
  have r (j):f (ray a j)≤0:=by rw [rr h j];exact a3 _ (Nat.mod_lt _ h.pos)
  have g:=(a1 (sm t (ray a 0)) _).trans
    (add_le_add le_rfl (a1 (sm d (ray a i)) (sm e (ray a (i+1)))))
  rw [←l,a2 _ bp.le,a2 _ tp.le,a2 _ dp,a2 _ ep] at g
  have z:=g.trans (add_le_of_nonpos_right (add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast dp) (r i))
    (mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast ep) (r (i+1)))))
  have bp':(0:ℝ)<b:=by exact_mod_cast bp
  have tp':(0:ℝ)<t:=by exact_mod_cast tp
  constructor
  · apply le_of_mul_le_mul_left _ bp'
    rw [mul_zero];exact z.trans (mul_nonpos_of_nonneg_of_nonpos tp'.le (r 0))
  · intro l
    apply lt_of_mul_lt_mul_left _ bp'.le
    rw [mul_zero];exact z.trans_lt (mul_neg_of_pos_of_neg tp' l)
lemma strict (h:Hull n a) (w:∀ i<n,0<dot (a i) v)
    (x:Vec) (g:∀ i<n,0<dot x (ray a i)):0<dot x v:=by
  have z:=extend h w (fun u => -(dot x u:ℝ))
    (by intro a b;rw [da];push_cast;linarith)
    (by intro t _ a;rw [dot_right];push_cast;ring)
    (fun i b => neg_nonpos.mpr (by exact_mod_cast (g i b).le))
  exact_mod_cast neg_neg_iff_pos.mp (z.2 (neg_neg_iff_pos.mpr (by exact_mod_cast g _ h.pos)))
def side (p c q r:Vec):ℤ :=
  if dot q r<0 then - ((-dot q r*Y^2)/size p r)
  else dot q r*dual p c / dot c r+1
def high (p c q:Vec) (n:ℕ) (a:ℕ → Vec):ℤ :=
  let f:=fun i => side p c q (ray a i)
  min (dual p q) (Nat.rec (f 0) (fun i z => max z (f i)) n)
lemma top (f:ℕ → ℤ) (n i) (hi:i<n) :
    f i ≤ Nat.rec (f 0) (fun k z => max z (f k)) n:=by
  induction n with
  | zero => omega
  | succ n ih =>
    change f i ≤ max (Nat.rec (f 0) (fun k z => max z (f k)) n:ℤ) (f n)
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|l
    · rw [e];exact le_max_right _ _
    exact (ih l).trans (le_max_left _ _)
lemma high_ok (hp:Pos p) (h:Hull n a) (w:∀ i<n,0<dot (a i) v)
    (c q:Vec) (hc:∀ i<n,0<dot c (ray a i)) :
    (Y:ℝ)*dot q v ≤ high p c q n a*L p v:=by
  have dc:0<dual p c:=up0 _
  have dc':(0:ℝ)<dual p c:=by exact_mod_cast dc
  let f:=fun i => side p c q (ray a i)
  let b:ℤ:=Nat.rec (f 0) (fun i z => max z (f i)) n
  suffices (Y:ℝ)*dot q v ≤ Int.cast b*L p v by
    change _≤((min (dual p q) b:ℤ):ℝ)*_
    rcases min_choice (dual p q) b with g|g
    · rw [g];exact dsize hp q v
    rwa [g]
  have u (i) (hi:i<n):side p c q (ray a i) ≤ b:=top f n i hi
  rcases lt_or_ge b 0 with hb|hb
  · have e:(Int.cast b:ℝ)<0:=by exact_mod_cast hb
    apply sub_nonpos.mp
    apply (extend h w (fun r => Y*(dot q r:ℝ)-Int.cast b*L p r) ?_ ?_ ?_).1
    · intro x y
      rw [da]
      push_cast
      linarith only [mul_le_mul_of_nonpos_left (tri hp x y) e.le]
    · intro t ht x
      rw [dot_right,lsm p x ht];push_cast;ring
    intro i hi
    have j:=u i hi
    have d:=hc i hi
    let r:=ray a i
    have r1:0<size p r:=up0 _
    unfold side at j
    split at j
    · have l:(-b)*size p r ≤ -dot q r*Y^2 :=
        (Int.le_ediv_iff_mul_le r1).mp (neg_le.mp j)
      have g : -(Int.cast b:ℝ)*size p r ≤ -(dot q r:ℝ)*(Y:ℝ)^2:=by exact_mod_cast l
      apply sub_nonpos.mpr
      apply le_of_mul_le_mul_left _ y1
      nlinarith only [g,mul_le_mul_of_nonneg_left (lsize p r) (neg_nonneg.mpr e.le)]
    · have g:=Int.ediv_nonneg (mul_nonneg (by omega:0≤dot q (ray a i)) dc.le) d.le
      omega
  have e:(0:ℝ)≤Int.cast b:=by exact_mod_cast hb
  have l:(dot q v:ℝ)*dual p c ≤ (Int.cast b:ℝ)*dot c v:=by
    apply sub_nonpos.mp
    apply (extend h w (fun r => (dot q r:ℝ)*dual p c-(Int.cast b:ℝ)*dot c r) ?_ ?_ ?_).1
    · intro x y;rw [da,da];push_cast;linarith
    · intro t _ x;rw [dot_right,dot_right];push_cast;ring
    intro i hi
    apply sub_nonpos.mpr
    have j:=u i hi
    norm_cast
    unfold side at j
    split at j
    · exact (mul_nonpos_of_nonpos_of_nonneg (by omega) dc.le).trans (mul_nonneg hb (hc i hi).le)
    exact ((Int.ediv_lt_iff_lt_mul (hc i hi)).mp (by omega)).le
  apply le_of_mul_le_mul_right _ dc'
  linarith only [mul_le_mul_of_nonneg_left l y1.le,mul_le_mul_of_nonneg_left (dsize hp c v) e]
def spanQ (p c q:Vec) (n:ℕ) (a:ℕ → Vec) :=
  high p c q n a+high p c (neg q) n a
lemma one (hp:Pos p) (h:Hull n a) (x y:Vec)
    (wx:∀ i<n,0<dot (a i) x) (wy:∀ i<n,0<dot (a i) y)
    (c q:Vec) (hc:∀ i<n,0<dot c (ray a i))
    (u:Q p x=Q p y) :
    dot q (sub x y)*Y ≤ (spanQ p c q n a:ℝ)*L p x:=by
  have z:=high_ok hp h wx c q hc
  have b:=high_ok hp h wy c (neg q) hc
  rw [dn,show L p y=L p x by unfold L;rw [u]] at b
  rw [spanQ,ds]
  push_cast at *
  linarith only [z,b]
lemma same (hp:Pos p) (h:Hull n a) (x y:Vec)
    (wx:∀ i<n,0<dot (a i) x) (wy:∀ i<n,0<dot (a i) y)
    (c q:Vec) (hc:∀ i<n,0<dot c (ray a i))
    (u:Q p x=Q p y) (M W:ℤ) (hm:0<M)
    (he:M∣dot q (sub x y))
    (hw:spanQ p c q n a ≤ W)
    (lt:W^2*Q p x < (M*Y)^2):dot q (sub x y)=0:=by
  have b:|(dot q (sub x y):ℝ)| * Y ≤ (W:ℝ)*L p x:=by
    apply le_trans _ (mul_le_mul_of_nonneg_right (by exact_mod_cast hw:(spanQ p c q n a:ℝ)≤W) (lp _ _))
    rcases le_total 0 (dot q (sub x y):ℝ) with g|g
    · rw [abs_of_nonneg g];exact one hp h x y wx wy c q hc u
    rw [abs_of_nonpos g,←Int.cast_neg,show -dot q (sub x y)=dot q (sub y x) by rw [ds,ds];ring]
    rw [show L p x=L p y by unfold L;rw [u]]
    exact one hp h y x wy wx c q hc u.symm
  have e:=pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) y1.le) b 2
  rw [mul_pow,sq_abs,mul_pow,ls hp] at e
  have d:dot q (sub x y)^2*Y^2 ≤ W^2*Q p x:=by exact_mod_cast e
  by_contra g
  have t:M ≤ |dot q (sub x y)| := Int.le_of_dvd (abs_pos.mpr g) (by rcases abs_choice (dot q (sub x y)) with f|f <;> rw [f] <;> simp [he])
  have z:=pow_le_pow_left₀ hm.le t 2
  rw [sq_abs] at z
  rw [mul_pow] at lt
  exact lt.not_ge ((mul_le_mul_of_nonneg_right z (sq_nonneg Y)).trans d)
lemma vector_identity (x y z v:Vec) :
    sm (dot (vc x y) z) v =
    add (sm (dot x v) (vc y z)) (add (sm (dot y v) (vc z x)) (sm (dot z v) (vc x y))):=by
  simp only [sm,vc,dot,add,Vec.mk.injEq]
  exact ⟨by ring,by ring,by ring⟩
lemma eliminate (x y z v:Vec)
    (u:dot x v=0) (w:dot y v=0) (t:dot z v=0)
    (l:dot (vc x y) z≠0):v=⟨0,0,0⟩:=by
  have g:=vector_identity x y z v
  rw [u,w,t] at g
  simp [sm,add,l] at g
  cases v;simp_all
variable {P:ℤ} {k:ℕ}
lemma cancelP (hp:Prime P) {t:ℤ} (ht:¬P ∣ t) {u:ℤ} (e:P^k ∣ t*u) :
    P^k ∣ u:=by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    have g:P ∣ u:=(hp.dvd_or_dvd ((dvd_pow_self P (Nat.succ_ne_zero _)).trans e)).resolve_left ht
    obtain ⟨w,rfl⟩:=g
    rw [pow_succ',mul_left_comm t] at e
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih ((mul_dvd_mul_iff_left hp.ne_zero).mp e))
lemma dplus {x y:Vec} (f:Dvd P x) (g:Dvd P y):Dvd P (add x y) :=
  ⟨dvd_add f.1 g.1,dvd_add f.2.1 g.2.1,dvd_add f.2.2 g.2.2⟩
lemma dscale {t:ℤ} (e:P∣t) (x:Vec):Dvd P (sm t x) :=
  ⟨dvd_mul_of_dvd_left e _,dvd_mul_of_dvd_left e _,dvd_mul_of_dvd_left e _⟩
lemma dc (hp:Prime P) {t:ℤ} (ht:¬P ∣ t) {x:Vec} (e:Dvd (P^k) (sm t x)) :
    Dvd (P^k) x :=
  ⟨cancelP hp ht e.1,cancelP hp ht e.2.1,cancelP hp ht e.2.2⟩
lemma dd {v:Vec} (q:Vec) (g:Dvd P v):P∣dot q v :=
  dvd_add (dvd_add (dvd_mul_of_dvd_right g.1 _) (dvd_mul_of_dvd_right g.2.1 _))
    (dvd_mul_of_dvd_right g.2.2 _)
lemma midpoint (hp:Prime P) (x y a b:Vec) (e:¬P∣Q p (add x y))
    (nz:¬Dvd P (vc a b)) (hk:0<k)
    (ax:P^k∣dot a x) (bx:P^k∣dot b x) (ay:P^k∣dot a y) (by':P^k∣dot b y)
    (u:Q p x=Q p y):Dvd (P^k) (sub x y):=by
  let r:=add x y
  let z:=mu p r
  have px:P∣P^k:=dvd_pow_self _ hk.ne'
  have g:¬P∣dot (vc a b) z:=by
    intro d
    have j:=dscale d r
    rw [vector_identity,show dot z r=Q p r from rfl] at j
    unfold r at j
    rw [da,da] at j
    apply nz
    have s:Dvd P (sm (Q p (add x y)) (vc a b)):=by
      have subd {u w:Vec} (f:Dvd P (add u w)) (g:Dvd P u):Dvd P w:=by
        unfold Dvd add at *
        simp only at *
        exact ⟨by simpa using dvd_sub f.1 g.1,by simpa using dvd_sub f.2.1 g.2.1,
          by simpa using dvd_sub f.2.2 g.2.2⟩
      exact subd (subd j (dscale (px.trans (dvd_add ax ay)) _)) (dscale (px.trans (dvd_add bx by')) _)
    exact ⟨(hp.dvd_or_dvd s.1).resolve_left e,(hp.dvd_or_dvd s.2.1).resolve_left e,
      (hp.dvd_or_dvd s.2.2).resolve_left e⟩
  have j:dot z (sub x y)=0:=by
    have l:dot z (sub x y)=Q p x-Q p y:=by simp only [r,z,Q,mu,add,sub,dot];ring
    rw [l,u,sub_self]
  apply dc hp g
  rw [vector_identity,j,ds,ds]
  exact dplus (dscale (dvd_sub ax ay) _) (dplus (dscale (dvd_sub bx by') _) (dscale (dvd_zero _) _))
lemma zm (p x y:Vec):dot (mu p x) y=dot (mu p y) x:=by
  simp only [dot,mu];ring
lemma liftPole (hp:Prime P) (x y a b:Vec) (e:¬P∣Q p (add x y))
    (ax:P^k∣dot a x) (bx:P^k∣dot b x) (ay:P^k∣dot a y) (by':P^k∣dot b y)
    (u:Q p x=Q p y) {l:ℕ} (d:Dvd (P^l) (sub x y)) {q:Vec}
    (g:Along (P^k) q (mu p (vc a b))) :
    P^l*P^k∣dot q (sub x y):=by
  obtain ⟨i,j⟩:=g
  obtain ⟨w,hw⟩:=Bound.mul_witness d
  have h:dot (mu p w) (add x y)=0:=by
    have h:dot (mu p (add x y)) (sub x y)=Q p x-Q p y:=by
      simp only [Q,mu,dot,add,sub];ring
    rw [hw,dot_right,u,sub_self,zm] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero l hp.ne_zero)
  have v:P^k∣dot (mu p (vc a b)) w:=by
    let c:=mu p (add x y)
    have l:=congrArg (dot (mu p w)) (vector_identity a b c (add x y))
    rw [dot_right,h,mul_zero,show dot c (add x y)=Q p (add x y) from rfl] at l
    simp only [dot_right,da] at l
    apply cancelP hp e
    rw [zm]
    have g:=dvd_add (dvd_mul_of_dvd_left (dvd_add ax ay) (dot (mu p w) (vc b c)))
      (dvd_mul_of_dvd_left (dvd_add bx by') (dot (mu p w) (vc c a)))
    rw [show Q p (add x y)*dot (mu p w) (vc a b) =
      -((dot a x+dot a y)*dot (mu p w) (vc b c)+(dot b x+dot b y)*dot (mu p w) (vc c a)) by
        linarith only [l]]
    exact dvd_neg.mpr g
  rw [hw,dot_right]
  apply mul_dvd_mul_left
  have t:=dd w j
  rw [show dot w (sub q (sm i (mu p (vc a b))))=dot q w-i*dot (mu p (vc a b)) w by
    simp only [sub,sm,dot];ring] at t
  simpa using dvd_add t (dvd_mul_of_dvd_right v i)
def allN (n:ℕ) (f:ℕ → Bool):Bool :=
  Nat.rec true (fun i z => z && f i) n
lemma all_ok {n:ℕ} {f:ℕ → Bool} (s:allN n f=true) (i) (hi:i<n):f i=true:=by
  induction n with
  | zero => omega
  | succ n ih =>
    change (allN n f && f n)=true at s
    obtain ⟨a,b⟩:=Bool.and_eq_true _ _|>.mp s
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|l
    · rwa [e]
    exact ih a l
def clearRay (n:ℕ) (a:ℕ → Vec) (c x:Vec):Bool :=
  allN n (fun i => decide (0<dot c (ray a i)∧0<dot (a i) (ray a (i+1))∧0≤dot (a i) (ray a 0))) &&
  (allN n (fun i => decide (0<dot x (ray a i))) || allN n (fun i => decide (dot x (ray a i)<0)))
lemma meet (hp:Pos p) (a:ℕ → Vec) (n:ℕ) (hn:0<n) (per:∀ i,a (i+n)=a i)
    (x y q r c:Vec) (wx:∀ i<n,0<dot (a i) x) (wy:∀ i<n,0<dot (a i) y)
    (u:Q p x=Q p y) (M:ℤ) (hm:0<M)
    (eq:M∣dot q (sub x y)) (er:M∣dot r (sub x y))
    (g:clearRay n a c (mu p (vc q r))=true)
    (lt:(max (spanQ p c q n a) (spanQ p c r n a))^2*Q p x < (M*Y)^2) :
    x=y:=by
  obtain ⟨l,j⟩:=(Bool.and_eq_true _ _).mp g
  have i (t) (ht:t<n):=of_decide_eq_true (all_ok l _ ht)
  have h:Hull n a:=⟨hn,per,fun t ht => (i t ht).2.2,fun t ht => (i t ht).2.1⟩
  have f:=same hp h x y wx wy c q (fun t ht => (i t ht).1) u M _ hm eq (le_max_left _ _) lt
  have d:=same hp h x y wx wy c r (fun t ht => (i t ht).1) u M _ hm er (le_max_right _ _) lt
  have e:dot (mu p (add x y)) (sub x y)=0:=by
    simp only [dot,mu,sub,add,Q] at u ⊢
    linarith
  have b:dot (vc q r) (mu p (add x y))≠0:=by
    rw [show dot (vc q r) (mu p (add x y))=dot (mu p (vc q r)) (add x y) by simp only [dot,mu];ring]
    have w (i) (hi:i<n):0<dot (a i) (add x y):=by rw [da]; exact add_pos (wx i hi) (wy i hi)
    rcases Bool.or_eq_true_iff.mp j with s|s
    · exact (strict h w _ fun t ht => of_decide_eq_true (all_ok s _ ht)).ne'
    have k:=strict h w (neg (mu p (vc q r))) (fun t ht => by rw [dn];exact neg_pos.mpr (of_decide_eq_true (all_ok s _ ht)))
    rw [dn] at k
    omega
  have z:=eliminate _ _ _ _ f d e b
  cases x;cases y;simp [sub,sub_eq_zero] at z ⊢
  exact z
structure Rule where
  p:ℤ
  wt:Vec
  T:ℕ → Mat
  V:ℕ → Mat
  face:ℕ → ℕ → Vec
  l:Vec
  r:Vec
  off:ℕ
structure Track (α:Type) where
  f:Equiv.Perm α
  s:α → ℕ
  d:α → ℕ
  lt:∀ i,s i<8
  dig:∀ i,d i<3
variable {α:Type} {R:Rule}
namespace Track
variable (t:Track α)
def atN (i:α) (n:ℕ):=t.f^[n] i
lemma atS (i n):t.atN i (n+1)=t.f (t.atN i n):=Function.iterate_succ_apply' _ _ _
lemma atA (i n k):t.atN i (n+k)=t.atN (t.atN i n) k:=by
  unfold atN;rw [add_comm,Function.iterate_add_apply]
lemma atI (n):Function.Injective (fun i => t.atN i n):=t.f.injective.iterate n
def letter (i:α) (n:ℕ) :=
  t.d (t.atN i n)+4*t.s (t.atN i (n+1))
lemma lb (i n):t.letter i n<32:=by unfold letter; have:=t.lt (t.atN i (n+1));have:=t.dig (t.atN i n);omega
lemma letter1 (i n):t.letter i (n+1)=t.letter (t.f i) n:=by
  unfold letter; simp only [atN,Function.iterate_succ_apply]
def word (i:α) (n:ℕ):ℕ:=Nat.rec (4*t.s i) (fun j v => v+32^(j+1)*t.letter i j) n
lemma wordS (i n):t.word i (n+1)=t.word i n+32^(n+1)*t.letter i n:=rfl
lemma small (i n):t.word i n < 32^(n+1):=by
  induction n with
  | zero => change 4*t.s i < 32;have:=t.lt i;omega
  | succ n ih =>
    rw [wordS,pow_succ _ (n+1),add_comm (t.word i n)]
    apply lt_of_lt_of_le (Nat.add_lt_add_left ih _)
    rw [←mul_add_one];exact Nat.mul_le_mul_left _ (t.lb i n)
def col (w j:ℕ):=w/32^j / 4 % 8
def tr (w j:ℕ):=w/32^(j+1)%4
lemma digit (i) {n j} (h:j≤n) :
    t.word i n/32^j %32=t.word i j/32^j:=by
  induction n with
  | zero =>
    obtain rfl:j=0:=by omega
    simp [Nat.mod_eq_of_lt (show t.word i 0<32 from t.small _ _)]
  | succ n ih =>
    rw [t.wordS]
    rcases Nat.eq_or_lt_of_le h with e|l
    · subst j
      rw [t.wordS]
      rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (t.small i n),zero_add,Nat.mod_eq_of_lt (t.lb _ _)]
    rw [show 32^(n+1)=32^j*32^(n+1-j) by rw [←pow_add,Nat.add_sub_of_le l.le],mul_assoc,
        Nat.add_mul_div_left _ _ (by positivity),Nat.add_mod,ih (by omega),
        Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega:n+1-j≠0)) _),
        add_zero,Nat.mod_eq_of_lt (by rw [←ih (by omega)];exact Nat.mod_lt _ (by decide))]
lemma get (i) {n j} (h:j<n):t.word i n/32^(j+1)%32=t.letter i j:=by
  rw [t.digit i h,t.wordS,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (t.small i j),zero_add]
lemma tr_word (i) {n j} (h:j<n):tr (t.word i n) j=t.d (t.atN i j):=by
  unfold tr
  have g:=t.get i h
  unfold letter at g
  have:=t.dig (t.atN i j)
  omega
lemma col_word (i) {n j} (h:j≤n):col (t.word i n) j=t.s (t.atN i j):=by
  unfold col
  cases j with
  | zero =>
    have g:=t.digit i h
    change _=4*t.s i/32^0 at g
    change _=t.s i
    have:=t.lt i
    omega
  | succ j =>
    have g:=t.get i h
    unfold letter at g
    have:=t.dig (t.atN i j)
    omega
end Track
structure Orbit (R:Rule) (t:Track α) (D:ℤ) where
  v:α → Vec
  inj:Function.Injective v
  norm:∀ i,Q R.wt (v i)=D
  fw:∀ i,act (R.T (t.d i)) (v i)=sm R.p (v (t.f i))
  bw:∀ i,act (R.V (t.d i)) (v (t.f i))=sm R.p (v i)
  walls:∀ i j,0<dot (R.face (t.s i) j) (v i)
  left:∀ i,R.p^R.off ∣ dot R.l (v i)
  right:∀ i,R.p ∣ dot R.r (v i)
  prime:Prime R.p
  pos:0<R.p
  metric:Pos R.wt
open Track
variable {D:ℤ} {t:Track α}
namespace Orbit
variable (o:Orbit R t D)
def x (i:α) (n:ℕ):=o.v (t.atN i n)
lemma xN (i n):Q R.wt (o.x i n)=D:=o.norm _
lemma xS (i n):act (R.T (t.d (t.atN i n))) (o.x i n)=sm R.p (o.x i (n+1)):=by
  unfold x;rw [atS,o.fw]
lemma xP (i n):act (R.V (t.d (t.atN i n))) (o.x i (n+1))=sm R.p (o.x i n):=by
  unfold x;rw [atS,o.bw]
end Orbit
def slide (M:ℕ → Mat) (v:Vec) (k:ℕ):Vec :=
  Nat.rec v (fun i a => lin a (M i)) k
def forth (R:Rule) (d:ℕ → ℕ) (j:ℕ) :=
  slide (fun i => R.T (d (j-(i+1))))
def prior (R:Rule) (d:ℕ → ℕ) (j:ℕ) :=
  slide (fun i => R.V (d (j+i)))
namespace Orbit
variable (o:Orbit R t D)
lemma front (i) (d:ℕ → ℕ) (j k:ℕ) (le:k≤j)
    (e:∀ z,j-k≤z → z<j → d z=t.d (t.atN i z)) (a:Vec) :
    dot (forth R d j a k) (o.x i (j-k))=R.p^k*dot a (o.x i j):=by
  induction k with
  | zero => simp [forth,slide]
  | succ k ih =>
    change dot (lin (forth R d j a k) (R.T (d (j-(k+1))))) _=_
    rw [dlin,e _ le_rfl (by omega),o.xS,show j-(k+1)+1=j-k by omega,dot_right,
      ih (by omega) (fun z hz => e z (by omega)),pow_succ',mul_assoc]
lemma rear (i) (d:ℕ → ℕ) (j k:ℕ)
    (e:∀ z,j≤z → z<j+k → d z=t.d (t.atN i z)) (a:Vec) :
    dot (prior R d j a k) (o.x i (j+k))=R.p^k*dot a (o.x i j):=by
  induction k with
  | zero => simp [prior,slide]
  | succ k ih =>
    change dot (lin (prior R d j a k) (R.V (d (j+k)))) (o.x i (j+k+1))=_
    rw [dlin,e _ (by omega) (by omega),o.xP,dot_right,ih (fun z hz l => e z hz (by omega)),pow_succ',mul_assoc]
end Orbit
def pull (R:Rule) (w m j:ℕ) (a:Vec):Vec :=
  if m<j then forth R (tr w) j a (j-m) else prior R (tr w) j a (m-j)
def row (R:Rule) (w m z:ℕ):Vec :=
  pull R w m (z/8) (R.face (col w (z/8)) z)
lemma Orbit.row_pos (o:Orbit R t D) (i n m z) (hm:m≤n) (hz:z/8≤n) :
    0<dot (row R (t.word i n) m z) (o.x i m):=by
  unfold row pull;rw [t.col_word i hz]
  have w:=o.walls (t.atN i (z/8)) z
  split
  · have b:=o.front i (tr (t.word i n)) (z/8) (z/8-m) (by omega)
      (fun k _ h => t.tr_word i (lt_of_lt_of_le h hz)) (R.face (t.s (t.atN i (z/8))) z)
    rw [show z/8-(z/8-m)=m by omega] at b
    rw [b];exact mul_pos (pow_pos o.pos _) w
  · have b:=o.rear i (tr (t.word i n)) (z/8) (m-z/8)
      (fun k _ _ => t.tr_word i (by omega)) (R.face (t.s (t.atN i (z/8))) z)
    rw [show z/8+(m-z/8)=m by omega] at b
    rw [b];exact mul_pos (pow_pos o.pos _) w
def det3 (a b c:Vec):Int :=
  a.x*(b.y*c.z-b.z*c.y)+a.y*(b.z*c.x-b.x*c.z)+a.z*(b.x*c.y-b.y*c.x)
def conflict (a b c d:Vec):Bool :=
  decide (0<det3 a b c) && decide (det3 d b c≤0) &&
  decide (det3 a d c≤0) && decide (det3 a b d≤0)
lemma noConflict (v a b c d:Vec) (ha:0<dot a v) (hb:0<dot b v)
    (hc:0<dot c v) (hd:0<dot d v):conflict a b c d≠true:=by
  simp only [ne_eq,conflict,Bool.and_eq_true,decide_eq_true_eq]
  rintro ⟨⟨⟨l,u⟩,r⟩,s⟩
  have w:det3 a b c*dot d v=det3 d b c*dot a v+det3 a d c*dot b v+det3 a b d*dot c v:=by
    simp only [det3,dot];ring
  have g:=mul_pos l hd
  rw [w] at g
  exact g.not_ge (add_nonpos (add_nonpos (mul_nonpos_of_nonpos_of_nonneg u ha.le)
    (mul_nonpos_of_nonpos_of_nonneg r hb.le)) (mul_nonpos_of_nonpos_of_nonneg s hc.le))
def banned (R:Rule) (ban:ℕ → ℕ) (n w:ℕ):Bool :=
  let x:=ban (32^(n+1)+w)
  let f:=fun i => row R w 0 (i%(8*(n+1)))
  conflict (f (x%8)) (f (x/64%128)) (f (x/8192%128)) (f (n*8+x/8%8))
lemma Orbit.never (o:Orbit R t D) (ban:ℕ → ℕ) (n i):banned R ban n (t.word i n)≠true:=by
  have e (j:ℕ):=o.row_pos i n 0 (j%(8*(n+1))) (Nat.zero_le n)
    (by have:=Nat.mod_lt j (show 0<8*(n+1) by omega);omega)
  exact noConflict _ _ _ _ _ (e _) (e _) (e _) (e _)
structure Machine where
  loc:Nat → Nat
  dest:Nat → Nat
def Machine.parts (g:Machine) (i:Nat):Nat :=
   ((g.loc (i%1997) >>> (15*(i%1997%64)))%32768)
def Machine.val (g:Machine) (i:Nat):Nat :=
  ((g.dest i >>> (17*(i%64)))%131072)
def normval (c:Nat → Nat) (i:Nat):Nat:=Nat.casesOn i (c 0) (fun j => c j.succ)
def Machine.qty (g:Machine) (k:Nat):Nat → Nat :=
  Nat.rec (fun _ => 1) (fun _ c i =>
    let e:=g.parts i
    Nat.rec 0 (fun j z => z+normval c ((g.val (e/8+j))/64)) (e%8)) k
def Machine.test (g:Machine) (n k:Nat):Bool :=
  Nat.rec true (fun i z => z && decide (3*g.qty (k+1) i ≤ 5*g.qty k i)) n
def flipC:Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 7 | 5 => 6 | 6 => 5 | _ => 4
def flipD:Nat → Nat
  | 0 => 0 | 1 => 2 | _ => 1
def root:Nat → Nat
  | 0 => 0 | 1 => 2 | 2 => 42 | 3 => 43 | 4 => 44 | 5 => 46 | 6 => 47 | _ => 45
def Machine.len (g:Machine) (q:Nat):Nat :=
  if q=8193 then 24 else g.parts (q/2)%8
def Machine.arc (g:Machine) (q j:Nat):Nat :=
  if q=8193 then 32*root (j/3)+4*(j/3)+j%3 else
  let x:=g.val (g.parts (q/2)/8+j)
  if q%2=0 then x else
    32*(x/64*2+(if x/32<42 then x/32%2 else 1-x/32%2))+4*flipC (x/4%8)+flipD (x%4)
def Machine.next (g:Machine) (q l:Nat):Nat :=
  Nat.rec 8192 (fun j s =>
    let e:=g.arc q j
    if e%32=l then e/32 else s) (g.len q)
def Machine.audit (g:Machine) (R:Rule) (ban:Nat → Nat) (fuel:Nat):Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (fun _ _ a b => decide (a=b)) (fun _ go n w a b =>
    decide (a=b) || allN (g.len b) fun i =>
      let e:=g.arc b i
      let y:=w+32^(n+1)*(e%32)
      let q:=g.next a (e%32)
      if q=8192 then banned R ban (n+1) y else go (n+1) y q (e/32)) fuel
namespace Machine
variable (g:Machine)
def takeTo (i:α) (t:Track α) (n:ℕ):ℕ :=
  Nat.rec (root (t.s i)) (fun j a => g.next a (t.letter i j)) n
def Reach (q l b:ℕ):=∃ j<g.len q,g.arc q j%32=l∧g.arc q j/32=b
lemma reachable (q l) (h:g.next q l≠8192):g.Reach q l (g.next q l):=by
  unfold next at *
  unfold Reach
  generalize g.len q=n at *
  induction n with
  | zero => exact False.elim (h rfl)
  | succ n ih =>
    simp only [Nat.rec_add_one] at h ⊢
    split at h <;> rename_i w <;> simp only [w,if_true,if_false]
    · exact ⟨n,by omega,w,rfl⟩
    obtain ⟨i,hi,e⟩:=ih h
    exact ⟨i,by omega,e⟩
lemma initiate (i:α) (t:Track α) :
    g.Reach 8193 (t.letter i 0) (root (t.s (t.f i))):=by
  let a:=t.s (t.f i)
  have u:a<8:=t.lt _
  have d:=t.dig i
  refine ⟨3*a+t.d i,by change _<24;omega,?_⟩
  change (32*root ((3*a+t.d i)/3)+4*((3*a+t.d i)/3)+(3*a+t.d i)%3)%32=t.d i+4*a ∧
    (32*root ((3*a+t.d i)/3)+4*((3*a+t.d i)/3)+(3*a+t.d i)%3)/32=root a
  rw [show (3*a+t.d i)/3=a by omega]
  omega
def Suff (i:α) (t:Track α) (n:ℕ):=if n=0 then 8193 else g.takeTo (t.f i) t (n-1)
def Covers (R:Rule) (t:Track α) (g:Machine):Prop :=
  ∃ ban k,∀ i,g.audit R ban k 0 (4*t.s i) (root (t.s i)) 8193=true
lemma root_lt (i):root i<4096:=by
  rcases i with _|_|_|_|_|_|_|i <;> simp [root]
variable {g}
lemma covered (o:Orbit R t D) (c:g.Covers R t) (i n):g.takeTo i t n≠8192:=by
  obtain ⟨ban,k,start⟩:=c
  suffices ∀ n i,g.takeTo i t n≠8192∧∃ j,g.audit R ban j n (t.word i n)
      (g.takeTo i t n) (g.Suff i t n)=true from (this n i).1
  intro n
  induction n with
  | zero =>
    intro i
    exact ⟨by change root _≠8192;have:=root_lt (t.s i);omega,k,start i⟩
  | succ n ih =>
    intro i
    obtain ⟨u,j,h⟩:=ih i
    let a:=g.takeTo i t n
    let b:=g.Suff i t n
    let l:=t.letter i n
    let y:=g.takeTo (t.f i) t n
    have arc:g.Reach b l y∧(a=b → g.next a l=y):=by
      cases n with
      | zero =>
        refine ⟨g.initiate i t,?_⟩
        intro e
        change root (t.s i)=8193 at e
        have:=root_lt (t.s i);omega
      | succ n =>
        dsimp [b,Suff,l]
        rw [letter1]
        exact ⟨g.reachable _ _ (ih (t.f i)).1,fun h => by rw [h];rfl⟩
    change g.next a l≠8192∧∃ r,g.audit R ban r (n+1) (t.word i (n+1)) (g.next a l) y=true
    by_cases e:a=b
    · rw [arc.2 e]
      exact ⟨(ih (t.f i)).1,0,decide_eq_true rfl⟩
    change g.audit R ban j n (t.word i n) a b=true at h
    cases j with
    | zero => exact (e (of_decide_eq_true h)).elim
    | succ j =>
      obtain ⟨z,zl,f,r⟩:=arc.1
      simp only [audit,Nat.rec_add_one,e,decide_false,Bool.false_or] at h
      have v:=all_ok h z zl
      change (if g.next a (g.arc b z%32)=8192 then
        banned R ban (n+1) (t.word i n+32^(n+1)*(g.arc b z%32))
        else g.audit R ban j (n+1) (t.word i n+32^(n+1)*(g.arc b z%32)) (g.next a (g.arc b z%32)) (g.arc b z/32))=true at v
      rw [f,r] at v
      split at v
      · exact (o.never ban (n+1) i v).elim
      exact ⟨by assumption,j,v⟩
end Machine
lemma alloc (S:Finset α) (n:ℕ) (P:α → ℕ → Prop) (f:α → ℕ) (c:ℕ → ℕ)
    (h:∀ i∈S,∃ j<n,P i j)
    (u:∀ j<n,∀ T:Finset α,T⊆S → (∀ i∈T,P i j) → ∑ i ∈ T,f i ≤ c j) :
    ∑ i ∈ S,f i ≤ ∑ j ∈ range n,c j:=by
  classical
  calc
    _ ≤ ∑ i ∈ S,∑ j ∈ range n,if P i j then f i else 0:=by
      apply sum_le_sum;intro i hi
      obtain ⟨j,hj,hp⟩:=h i hi
      exact le_trans (le_of_eq (if_pos hp).symm) (single_le_sum (f:=fun j => if P i j then f i else 0)
        (fun _ _ => Nat.zero_le _) (mem_range.mpr hj))
    _ ≤ _:=by
      rw [sum_comm]
      apply sum_le_sum;intro j hj;rw [←sum_filter]
      exact u _ (mem_range.mp hj) _ (filter_subset _ _) (fun _ i => (mem_filter.mp i).2)
lemma nv (f:ℕ → ℕ) (i):normval f i=f i:=by cases i <;> rfl
lemma rsum (f:ℕ → ℕ) (n:ℕ) :
    Nat.rec 0 (fun j (v:ℕ) => v+f j) n=∑ j∈range n,f j:=by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,←ih]
namespace Machine
variable {g:Machine}
lemma flipSize (j):flipC j<8∧flipD j<4:=by
  rcases j with _|_|_|_|_|_|_|j <;> simp [flipC,flipD]
lemma orient {q:ℕ} (hq:q<4096) (i:ℕ) :
    g.arc q i/32/2=g.val (g.parts (q/2)/8+i)/64:=by
  unfold arc;rw [if_neg (by omega)]
  dsimp only
  split
  · omega
  generalize g.val _=x
  have:=(flipSize (x/4%8)).1
  have:=(flipSize (x%4)).2
  split <;> omega
lemma arcBound {q:ℕ} (hq:q<4096) (i:ℕ):g.arc q i/32<4096:=by
  have l:=orient (g:=g) hq i
  unfold val at l
  omega
lemma qtySucc (g:Machine) (q k):g.qty (k+1) q =
    ∑ i∈range (g.parts q%8),g.qty k (g.val (g.parts q/8+i)/64):=by
  change (Nat.rec 0 (fun j (v:ℕ) => v+normval (g.qty k) (g.val (g.parts q/8+j)/64)) (g.parts q%8):ℕ)=_
  simp_rw [nv]
  exact rsum _ _
lemma qtyArc {q:ℕ} (hq:q<4096) (g:Machine) (k):g.qty (k+1) (q/2) =
    ∑ j∈range (g.len q),g.qty k (g.arc q j/32/2):=by
  simp only [qtySucc,len,if_neg (show q≠8193 by omega),orient hq]
variable (o:Orbit R t D) (c:g.Covers R t)
include o c
lemma boundState (i n):g.takeTo i t n<4096:=by
  induction n with
  | zero => exact root_lt _
  | succ n ih =>
    obtain ⟨j,_,_,u⟩:=g.reachable (g.takeTo i t n) (t.letter i n) (covered o c i (n+1))
    exact lt_of_eq_of_lt u.symm (arcBound ih _)
lemma branch (i n):∃ j<g.len (g.takeTo i t n),
    g.arc (g.takeTo i t n) j%32=t.letter i n ∧
    g.arc (g.takeTo i t n) j/32=g.takeTo i t (n+1) :=
  g.reachable _ _ (covered o c i (n+1))
lemma qtyBound (S:Finset α) (b:α → α) (n w q k M:ℕ)
    (h:∀ i∈S,t.word (b i) n=w∧g.takeTo (b i) t n=q)
    (u:∀ T:Finset α,T⊆S → ∀ y,(∀ i∈T,t.word (b i) (n+k)=y) → T.card ≤ M) :
    S.card ≤ g.qty k (q/2)*M:=by
  induction k generalizing S n w q with
  | zero => exact (u S (Subset.refl _) w (fun i a => (h i a).1)).trans (by change M≤1*M;simp)
  | succ k ih =>
    obtain hs|hs:=S.eq_empty_or_nonempty
    · simp [hs]
    obtain ⟨i,hi⟩:=hs
    have hq:=(h i hi).2 ▸ boundState o c (b i) n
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
  a:ℕ
  b:ℕ
  cut:ℕ
  pos:0<a
  good:0<b
namespace Machine
def steady (g:Machine) (s:Speed):Bool :=
  allN 2048 (fun i => decide (s.b*g.qty (s.cut+1) i ≤ s.a*g.qty s.cut i))
def safe (g:Machine) (s:Speed) (q j:ℕ):ℕ → ℕ :=
  Nat.rec (fun n => 128*g.qty n q)
    (fun _ f n => max (128*g.qty n q) ((s.b*f (n+1)+(s.a-1))/s.a)) j
def quote (g:Machine) (s:Speed) (q n:ℕ) (e:Bool) :=
  g.safe s q (if e then s.cut-n else 0) n
variable {g:Machine} {s:Speed}
lemma stabilizes (st:g.steady s=true) (k:ℕ) (hk:s.cut≤k) (q:ℕ) (hq:q<2048) :
    s.b*g.qty (k+1) q ≤ s.a*g.qty k q:=by
  induction k,hk using Nat.le_induction generalizing q with
  | base => exact of_decide_eq_true (all_ok st q hq)
  | succ n _ ih =>
    rw [qtySucc g q (n+1),qtySucc g q n,mul_sum,mul_sum]
    apply sum_le_sum
    intro i _
    exact ih _ (by unfold val;omega)
lemma ge (g:Machine) (s:Speed) (q n j:ℕ):128*g.qty n q ≤ g.safe s q j n:=by
  cases j with
  | zero => exact le_rfl
  | succ j => exact le_max_left _ _
lemma growing (st:g.steady s=true) (q:ℕ) (hq:q<2048) (n) :
    s.b*g.quote s q (n+1) true ≤ s.a*g.quote s q n true:=by
  by_cases b:n<s.cut
  · simp only [quote,if_true]
    rw [show s.cut-n=s.cut-(n+1)+1 by omega]
    let x:=s.b*g.safe s q (s.cut-(n+1)) (n+1)
    change x ≤ s.a*max _ ((x+(s.a-1))/s.a)
    apply le_trans _ (Nat.mul_le_mul_left _ (le_max_right _ _))
    have h:=Nat.mod_add_div (x+(s.a-1)) s.a
    have l:=Nat.mod_lt (x+(s.a-1)) s.pos
    omega
  simp only [quote,if_true,show s.cut-(n+1)=0 by omega,show s.cut-n=0 by omega]
  change s.b*(128*g.qty (n+1) q) ≤ s.a*(128*g.qty n q)
  rw [mul_left_comm,mul_left_comm s.a]
  exact Nat.mul_le_mul_left _ (stabilizes st n (by omega) q hq)
lemma quote_ok (st:g.steady s=true) (q:ℕ) (hq:q<2048) (n k:ℕ) (e:Bool) (h:k=0∨e=true) :
    s.b^k*(128*g.qty (n+k) q) ≤ s.a^k*g.quote s q n e:=by
  induction k generalizing n with
  | zero => simp only [pow_zero,one_mul,add_zero];exact ge _ _ _ _ _
  | succ k ih =>
    obtain rfl:=h.resolve_left (by omega)
    rw [show n+(k+1)=n+1+k by omega,pow_succ',mul_assoc,pow_succ,mul_assoc]
    apply le_trans (Nat.mul_le_mul_left _ (ih (n+1) (Or.inr rfl)))
    rw [mul_left_comm s.b]
    exact Nat.mul_le_mul_left _ (growing st q hq n)
end Machine
def revC (c:ℕ):=if c<4 then c else c ^^^ 1
structure Scheme where
  both:Bool
  h:ℕ
  pot:ℕ → ℕ
def Scheme.mu (s:Scheme) (d:ℕ):=if s.both then flipD d else d
structure Quad where
  a:ℕ
  b:ℕ
  c:ℕ
  d:ℕ
def start (c:ℕ):Quad:=⟨4*c,4*flipC c,4*revC c,4*revC (flipC c)⟩
def Quad.push (s:Quad) (z:Scheme) (p e:ℕ):Quad :=
  let c:=e/4
  let d:=e%4
  ⟨s.a+p*e,s.b+p*(4*flipC c+z.mu d),4*revC c+32*(s.c+d),
   4*revC (flipC c)+32*(s.d+z.mu d)⟩
namespace Quad
def lead (s:Quad):=min s.a (min s.b (min s.c s.d))
def pair (z:Scheme) (f g:ℕ) := 
  if f=g then 32 else if f<g then z.pot f%64 else 64-z.pot g%64
def rate (s:Quad) (z:Scheme):=pair z (min s.a s.b) (min s.c s.d)
def drop1 (w:ℕ):=w/128*4
def first (s:Quad) (z:Scheme):Quad :=
  ⟨s.a%32^(z.h+1),s.b%32^(z.h+1),drop1 s.c,drop1 s.d⟩
def last (s:Quad) (z:Scheme):Quad :=
  ⟨drop1 s.a,drop1 s.b,s.c%32^(z.h+1),s.d%32^(z.h+1)⟩
def toll (s:Quad) (z:Scheme):=2+(s.last z).rate z-(s.first z).rate z
def mult (s:Quad) :=
  if s.a=s.b∧s.a=s.c∧s.a=s.d then 1 else
  if s.a=s.b∨s.a=s.c∨s.a=s.d then 2 else 4
def pay (s:Quad) (z:Scheme):=if s.a=s.lead then s.toll z*s.mult else 0
def flip (s:Quad):Quad:=⟨s.b,s.a,s.d,s.c⟩
def rev (s:Quad):Quad:=⟨s.c,s.d,s.a,s.b⟩
lemma fRate (s:Quad) (z:Scheme):s.flip.rate z=s.rate z:=by
  simp only [flip,rate,min_comm s.b s.a,min_comm s.d s.c]
lemma rRate (s:Quad) (z:Scheme):s.rev.rate z+s.rate z=64:=by
  have r (a b):pair z a b+pair z b a=64:=by
    unfold pair;split_ifs <;> omega
  exact r _ _
lemma fToll (s:Quad) (z:Scheme):s.flip.toll z=s.toll z:=by
  change 2+(s.last z).flip.rate z-(s.first z).flip.rate z=_
  rw [fRate,fRate];rfl
lemma rToll (s:Quad) (z:Scheme):s.rev.toll z=s.toll z:=by
  change 2+(s.first z).rev.rate z-(s.last z).rev.rate z=_
  unfold toll
  have:=rRate (s.first z) z
  have:=rRate (s.last z) z
  omega
def weight (s:Quad):=if s.a=s.lead then s.mult else 0
lemma wt (s:Quad) (e:s.a=s.lead) :
    4 ≤ s.weight+s.flip.weight+s.rev.weight+s.rev.flip.weight:=by
  have b (v:Quad) (h:v.a=v.lead) (t:¬(v.a=v.b∧v.a=v.c∧v.a=v.d)):2≤v.weight:=by
    unfold weight mult;rw [if_pos h,if_neg t];split <;> decide
  by_cases h:s.a=s.b∧s.a=s.c∧s.a=s.d
  · simp [weight,mult,flip,rev,lead,←h.1,←h.2.1,←h.2.2]
  have f:=b s e h
  by_cases u:s.a=s.b
  · have:=b s.flip (by simp only [flip,lead] at *;omega) (by simp only [flip];omega)
    omega
  by_cases v:s.a=s.c
  · have:=b s.rev (by simp only [rev,lead] at *;omega) (by simp only [rev];omega)
    omega
  by_cases w:s.a=s.d
  · have:=b s.rev.flip (by simp only [rev,flip,lead] at *;omega) (by simp only [rev,flip];omega)
    omega
  have r:s.weight=4:=by unfold weight;rw [if_pos e];simp [mult,u,v,w]
  omega
lemma splitPay (s:Quad) (z:Scheme):s.pay z=s.toll z*s.weight:=by
  unfold pay weight;split <;> simp
lemma wtAll (s:Quad) (z:Scheme) :
    4*s.toll z ≤ s.pay z+s.flip.pay z+s.rev.pay z+s.rev.flip.pay z:=by
  simp only [splitPay,fToll,rToll]
  rw [←mul_add,←mul_add,←mul_add,mul_comm 4]
  apply Nat.mul_le_mul_left
  have u:s.a=s.lead∨s.b=s.flip.lead∨s.c=s.rev.lead∨s.d=s.rev.flip.lead:=by
    simp only [flip,rev,lead];omega
  rcases u with h|h|h|h
  · exact wt s h
  · have v:=wt s.flip h
    change 4 ≤ s.flip.weight+s.weight+s.rev.flip.weight+s.rev.weight at v
    omega
  · have v:=wt s.rev h
    change 4 ≤ s.rev.weight+s.rev.flip.weight+s.weight+s.flip.weight at v
    omega
  · have v:=wt s.rev.flip h
    change 4 ≤ s.rev.flip.weight+s.rev.weight+s.flip.weight+s.weight at v
    omega
end Quad
namespace Track
variable (t:Track α)
lemma wordP (i n) :
    t.word i (n+1)=4*t.s i+32*(t.word (t.f i) n+t.d i):=by
  induction n with
  | zero =>
    change 4*t.s i+32*(t.d i+4*t.s (t.f i))=_+32*(4*t.s (t.f i)+t.d i)
    ring
  | succ n ih =>
    rw [t.wordS i (n+1),ih,letter1,t.wordS (t.f i),pow_succ _ (n+1)]
    ring
lemma word4 (i n):4∣t.word i n:=by
  cases n with
  | zero => exact dvd_mul_right _ _
  | succ n => rw [wordP];exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left (by decide) _)
lemma left (i n):t.word i (n+1)%32^(n+1)=t.word i n:=by
  rw [wordS,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (t.small i n)]
lemma right (i n):Quad.drop1 (t.word i (n+1))=t.word (t.f i) n:=by
  unfold Quad.drop1
  rw [wordP]
  have:=t.dig i
  have:=t.lt i
  have:=t.word4 (t.f i) n
  omega
end Track
structure Sym (t:Track α) (z:Scheme) where
  A:Equiv.Perm α
  B:Equiv.Perm α
  aa:∀ i,A (A i)=i
  bb:∀ i,B (B i)=i
  ba:∀ i,B (A i)=A (B i)
  af:∀ i,A (t.f i)=t.f (A i)
  bf:∀ i,t.f (B (t.f i))=B i
  sa:∀ i,t.s (A i)=flipC (t.s i)
  sb:∀ i,t.s (B i)=revC (t.s i)
  da:∀ i,t.d (A i)=z.mu (t.d i)
  db:∀ i,t.d (B (t.f i))=t.d i
namespace Sym
variable {z:Scheme} (s:Sym t z)
def r (n:ℕ) (i:α):=s.B (t.atN i n)
def pack (n:ℕ) (i:α):Quad:=⟨t.word i n,t.word (s.A i) n,
    t.word (s.r n i) n,t.word (s.A (s.r n i)) n⟩
lemma aaN (i n):t.atN (s.A i) n=s.A (t.atN i n):=by
  induction n with
  | zero => rfl
  | succ n ih => rw [atS,atS,ih,s.af]
lemma ra (i n):s.r n (s.A i)=s.A (s.r n i):=by unfold r;rw [s.aaN,s.ba]
lemma rS (i n):t.f (s.r (n+1) i)=s.r n i:=by unfold r;rw [atS,s.bf]
lemma rP (i n):s.r (n+1) i=s.r n (t.f i):=by unfold r atN;rw [Function.iterate_succ_apply]
lemma rr (i n):s.r n (s.r n i)=i:=by
  induction n with
  | zero => exact s.bb _
  | succ n ih => rw [s.rP (s.r _ _),s.rS,ih]
def rp (n:ℕ):Equiv.Perm α:=⟨s.r n,s.r n,(s.rr · n),(s.rr · n)⟩
lemma pA (i n):s.pack n (s.A i)=(s.pack n i).flip:=by simp [pack,Quad.flip,s.ra,s.aa]
lemma pB (i n):s.pack n (s.r n i)=(s.pack n i).rev:=by simp [pack,Quad.rev,s.rr]
lemma init (i):s.pack 0 i=start (t.s i):=by
  simp only [start,pack,r,show ∀ j,t.atN j 0=j from fun _ => rfl,
    show ∀ j,t.word j 0=4*t.s j from fun _ => rfl,←s.ba,s.sb,s.sa]
lemma append (i n) :
    s.pack (n+1) i=(s.pack n i).push z (32^(n+1)) (t.letter i n):=by
  have a:=t.dig (t.atN i n)
  have u:t.letter i n/4=t.s (t.atN i (n+1)):=by unfold letter;omega
  have v:t.letter i n%4=t.d (t.atN i n):=by unfold letter;omega
  have l:t.letter (s.A i) n=4*flipC (t.s (t.atN i (n+1)))+z.mu (t.d (t.atN i n)):=by
    unfold letter;rw [s.aaN,s.aaN,s.da,s.sa,add_comm]
  have b:t.d (s.r (n+1) i)=t.d (t.atN i n):=by unfold r;rw [atS,s.db]
  have c:t.s (s.A (s.r (n+1) i))=revC (flipC (t.s (t.atN i (n+1)))):=by
    unfold r;rw [←s.ba,s.sb,s.sa]
  have e:t.s (s.r (n+1) i)=revC (t.s (t.atN i (n+1))):=s.sb _
  unfold pack Quad.push;dsimp only
  rw [u,v,t.wordS i,t.wordS (s.A i),l,t.wordP (s.r _ _),t.wordP (s.A _),←s.af,s.rS,s.da,b,e,c]
lemma first (i):(s.pack (z.h+1) i).first z=s.pack z.h i:=by
  simp only [pack,Quad.first,t.left,t.right,←s.af,s.rS]
lemma last (i):(s.pack (z.h+1) i).last z=s.pack z.h (t.f i):=by
  simp only [pack,Quad.last,t.left,t.right,←s.af,s.rP]
end Sym
namespace Sym
variable {z:Scheme} (s:Sym t z)
lemma total [Fintype α]:2*Fintype.card α ≤ ∑ i,(s.pack (z.h+1) i).pay z:=by
  let w:=s.pack (z.h+1)
  let p:=fun i => (w i).pay z
  let a:=fun i => (w i).toll z
  let v:=fun i => (s.pack z.h i).rate z
  have L : ∑ i,a i ≤ ∑ i,p i:=by
    have b (i):4*a i ≤ p i+p (s.A i)+p (s.rp (z.h+1) i)+p ((s.rp (z.h+1)).trans s.A i):=by
      simp only [a,p,w,Equiv.trans_apply,rp,Equiv.coe_fn_mk,s.pA,s.pB]
      exact Quad.wtAll _ _
    have g:=sum_le_sum (s:=univ) (fun i _ => b i)
    rw [←mul_sum,sum_add_distrib,sum_add_distrib,sum_add_distrib,Equiv.sum_comp s.A p,
      Equiv.sum_comp (s.rp _) p,Equiv.sum_comp _ p] at g
    omega
  apply le_trans _ L
  have f (i):2+v (t.f i) ≤ a i+v i:=by
    unfold a w Quad.toll
    rw [s.first,s.last]; unfold v;omega
  have g:=sum_le_sum (s:=univ) (fun i _ => f i)
  rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp t.f v,sum_const,card_univ,smul_eq_mul] at g
  omega
end Sym
namespace Bins
def B:ℕ:=18446744073709551616
lemma large:1<B:=by decide
lemma bp:0<B:=Nat.zero_lt_of_lt large
def Fund (j x d:ℕ):Prop:=B^43≤x∨∃ l h g:ℕ,
  x=l+B^j*d+B^(j+1)*h∧B^42*g≤x∧B*l≤B^j*g∧d≤g
variable {j x d y e:ℕ}
lemma empty (j):Fund j 0 0:=Or.inr ⟨0,0,0,by simp⟩
lemma plus (p:Fund j x d) (q:Fund j y e):Fund j (x+y) (d+e):=by
  rcases p with p|⟨a,b,c,u,v,w,r⟩
  · exact Or.inl (by omega)
  rcases q with q|⟨l,h,g,i,t,m,f⟩
  · exact Or.inl (by omega)
  refine Or.inr ⟨a+l,b+h,c+g,?_,?_,?_,by omega⟩
  · rw [u,i];ring
  · rw [mul_add];omega
  · rw [mul_add,mul_add];omega
lemma times (p:Fund j x d) (k:ℕ):Fund j (k*x) (k*d):=by
  induction k with
  | zero => simp;exact empty j
  | succ k ih => rw [Nat.succ_mul,Nat.succ_mul];exact plus ih p
lemma total {f g:ℕ → ℕ} {n} (h:∀ i<n,Fund j (f i) (g i)) :
    Fund j (∑ i∈range n,f i) (∑ i∈range n,g i):=by
  induction n with
  | zero => simpa using empty j
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ]
    exact plus (ih (fun i l => h _ (by omega))) (h n (by omega))
def readAt (j x:ℕ):=x / B^j % B
lemma read (p:Fund j x d) (h:x<B^43):readAt j x=d:=by
  obtain ⟨l,a,g,u,v,w,r⟩:=p.resolve_left h.not_ge
  have z:g<B:=lt_of_mul_lt_mul_left (v.trans_lt (by rw [pow_succ] at h;exact h)) (Nat.zero_le _)
  have L:l<B^j:=by
    apply lt_of_mul_lt_mul_left (a:=B) _ (Nat.zero_le _)
    rw [mul_comm B (B^j)];exact w.trans_lt (Nat.mul_lt_mul_of_pos_left z (pow_pos bp _))
  unfold readAt
  rw [u,pow_succ,mul_assoc,add_assoc,←mul_add,Nat.add_mul_div_left _ _ (pow_pos bp _),
    Nat.div_eq_of_lt L,zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (r.trans_lt z)]
lemma unit (hj:j<42) (k):Fund j (B^k+B^42) (if k=j then 1 else 0):=by
  right
  have r:∃ h,B^42=B^(j+1)*h:=pow_dvd_pow B hj
  obtain ⟨h,hh⟩:=r
  rcases lt_trichotomy k j with l|l|l
  · refine ⟨B^k,h,1,?_,by simp,?_,by split <;> decide⟩
    · rw [if_neg l.ne,mul_zero,add_zero,hh]
    rw [←pow_succ',mul_one];exact Nat.pow_le_pow_right bp l
  · subst k;exact ⟨0,h,1,by simp [←hh],by simp,by simp,by simp⟩
  obtain ⟨a,ha⟩:=(show B^(j+1)∣B^k from pow_dvd_pow B l)
  exact ⟨0,a+h,1,by rw [if_neg l.ne',mul_zero,add_zero,zero_add,mul_add,←hh,←ha],by simp,by simp,by split <;> decide⟩
def tier (k:ℕ):=1 <<< (64*k)
def units (i k:ℕ):=tier i*((tier k - 1)/18446744073709551615)+k*tier 42
lemma tierB (k):tier k=B^k:=by rw [tier,Nat.shiftLeft_eq,one_mul,pow_mul];rfl
lemma unitsB (i k):units i k = ∑ r∈range k,(B^(i+r)+B^42):=by
  have e:(B^k-1)/18446744073709551615 = ∑ r∈range k,B^r:=by
    have l:(∑ r∈range k,B^r)*18446744073709551615=B^k-1:=by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [sum_range_succ,add_mul,ih,pow_succ]
        have u:0<B^k:=pow_pos bp _
        change B^k-1+B^k*18446744073709551615=B^k*18446744073709551616-1
        omega
    rw [←l,Nat.mul_div_cancel _ (by decide)]
  simp only [units,tierB,e,pow_add,mul_sum,sum_add_distrib,sum_const,card_range,smul_eq_mul]
lemma block (hj:j<42) (i k) :
    Fund j (units i k) (if i≤j∧j < i+k then 1 else 0):=by
  rw [unitsB]
  have b:=total (n:=k) (fun r _ => unit hj (i+r))
  by_cases e:i≤j∧j < i+k
  · have u : ∑ r∈range k,(if i+r=j then 1 else (0:ℕ))=1:=by
      rw [sum_eq_single (j-i)]
      · rw [if_pos (by omega)]
      · intro r _ l;rw [if_neg (by omega)]
      intro v;exact (v (mem_range.mpr (by omega))).elim
    rw [if_pos e];rwa [u] at b
  rw [if_neg e]
  have u : ∑ r∈range k,(if i+r=j then 1 else (0:ℕ))=0:=by
    apply sum_eq_zero;intro r hr; rw [mem_range] at hr;rw [if_neg (by omega)]
  rwa [u] at b
end Bins
namespace Bins
def stage (j u:ℕ):=(j+18-u)/6
def tail (j:ℕ):=decide (36≤j)
def profile (u:ℕ) (f:ℕ → Bool → ℕ):ℕ :=
  let z:=u%6
  Nat.rec 0 (fun i b => b+(f (i+2-u/6) (i==6)*units (6*i) z +
    f (i+3-u/6) (i==6)*units (6*i+z) (6-z))) 7
lemma price {j:ℕ} (hj:j<42) (u:ℕ) (f:ℕ → Bool → ℕ) :
    Fund j (profile u f) (f (stage j u) (tail j)):=by
  let z:=u%6
  let a:=fun i => f (i+2-u/6) (i==6)
  let b:=fun i => f (i+3-u/6) (i==6)
  let h:=fun i => a i*(if 6*i≤j∧j<6*i+z then 1 else 0) +
      b i*(if 6*i+z≤j∧j<6*i+z+(6-z) then 1 else 0)
  have v:Fund j (profile u f) (∑ i∈range 7,h i):=by
    have g:=total (n:=7) (fun i _ => plus (times (block hj (6*i) z) (a i))
      (times (block hj (6*i+z) (6-z)) (b i)))
    rw [←rsum] at g
    exact g
  rw [sum_eq_single (j/6)] at v
  · have e:(j/6==6)=tail j:=by apply Bool.eq_iff_iff.mpr;simp [tail];omega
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
def back (g:Machine) (w n:ℕ):ℕ :=
  Nat.rec (root (col w 0)) (fun i a => g.next a (w/32^(i+1)%32)) n
lemma back_ok (g:Machine) (t:Track α) (i n k) (h:k≤n) :
    g.back (t.word i n) k=g.takeTo i t k:=by
  induction k with
  | zero => change root (col _ 0)=root (t.s i); rw [t.col_word i h];rfl
  | succ k ih =>
    change g.next (g.back _ k) (t.word i n/32^(k+1)%32)=_
    rw [ih (by omega),t.get i h];rfl
def cost (g:Machine) (z:Scheme) (F:Quad → ℕ → ℕ) (k:ℕ):ℕ → Quad → ℕ → ℕ :=
  Nat.rec (fun _ => F)
    (fun _ run p s q => Nat.rec 0 (fun j v =>
      v+normval (fun e => run (p*32) (s.push z p (e%32)) (e/32)) (g.arc q j)) (g.len q)) k
def limit (z:Scheme):=if z.both then 8 else 1
def pool (g:Machine) (z:Scheme) (F:Quad → ℕ → ℕ):ℕ :=
  Nat.rec 0 (fun i v => v+g.cost z F (z.h+1) 32 (start i) (root i)) (limit z)
variable {g:Machine} {z:Scheme} {F H:Quad → ℕ → ℕ}
lemma costS (g:Machine) (z:Scheme) (F:Quad → ℕ → ℕ) (k p s q) :
    g.cost z F (k+1) p s q=∑ i∈range (g.len q),
      g.cost z F k (p*32) (s.push z p (g.arc q i%32)) (g.arc q i/32):=by
  simp only [cost,Nat.rec_add_one,nv]
  exact rsum _ _
lemma poolS (g:Machine) (z:Scheme) (F:Quad → ℕ → ℕ) :
    g.pool z F=∑ i∈range (limit z),g.cost z F (z.h+1) 32 (start i) (root i):=rsum _ _
lemma poolRead {j} (e:∀ s q,Fund j (F s q) (H s q)) (u:g.pool z F<B^43) :
    readAt j (g.pool z F)=g.pool z H:=by
  apply read _ u
  rw [poolS,poolS]
  apply total
  suffices ∀ k p s q,Fund j (g.cost z F k p s q) (g.cost z H k p s q) from fun i _ => this _ _ _ _
  intro k
  induction k with
  | zero => exact fun _ s q => e s q
  | succ n ih =>
    intro p s q;rw [costS,costS];exact total (fun _ _ => ih _ _ _)
end Machine
namespace Machine
lemma collect [Fintype α] (o:Orbit R t D) {g:Machine} {z:Scheme} (s:Sym t z)
    (c:g.Covers R t) (l:∀ i,t.s i<limit z) (F:Quad → ℕ → ℕ) (a b:ℕ)
    (e:∀ (V:Quad) q (S:Finset α),
      (∀ i∈S,s.pack (z.h+1) i=V∧g.takeTo i t (z.h+1)=q) →
      S.card*V.pay z*a ≤ F V q*b) :
    2*Fintype.card α*a ≤ g.pool z F*b:=by
  let U:=fun i => (s.pack (z.h+1) i).pay z*a
  have d (k n:ℕ) (hk:n+k=z.h+1) (V:Quad) (q:ℕ) (S:Finset α)
      (h:∀ i∈S,s.pack n i=V∧g.takeTo i t n=q) :
      ∑ i∈S,U i ≤ g.cost z F k (32^(n+1)) V q*b:=by
    induction k generalizing n V q S with
    | zero =>
      rw [add_zero] at hk;subst n
      rw [sum_congr rfl (g:=fun _ => V.pay z*a) (by intro i hi;unfold U;rw [(h i hi).1]),
        sum_const,smul_eq_mul,←mul_assoc]
      exact e V q S h
    | succ k ih =>
      rw [costS,sum_mul]
      apply alloc S (g.len q) (fun i j => g.arc q j%32=t.letter i n∧g.arc q j/32=g.takeTo i t (n+1))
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
  change _∧root (t.s i)=_
  rw [ht i hi];exact ⟨rfl,rfl⟩
end Machine
variable {z:Scheme}
def mapRow (M:ℕ → Mat) (x:Vec) (w b k:ℕ) :=
  slide (fun j => M (tr w (b+k-(j+1)))) x k
def east (R:Rule) (w m k:ℕ):=mapRow R.T R.r w m (k-1)
def west (R:Rule) (w m k:ℕ):=mapRow R.V R.l w m (k-R.off)
lemma east_ok (o:Orbit R t D) (i n m k) (g:1≤k) (u:m+(k-1)≤n) :
    R.p^k∣dot (east R (t.word i n) m k) (o.x i m):=by
  have a:=o.front i (tr (t.word i n)) (m+(k-1)) (k-1) (by omega)
    (fun j _ l => t.tr_word i (l.trans_le u)) R.r
  rw [Nat.add_sub_cancel] at a
  unfold east mapRow;unfold forth at a
  rw [a]
  have b:=mul_dvd_mul_left (R.p^(k-1)) (o.right (t.atN i (m+(k-1))))
  rwa [←pow_succ,Nat.sub_add_cancel g] at b
lemma west_ok (o:Orbit R t D) (s:Sym t z) (i n N m k) (g:R.off≤k)
    (h:m≤N) (u:N-m+(k-R.off)≤n) :
    R.p^k∣dot (west R (t.word (s.r N i) n) (N-m) k) (o.x i m):=by
  let a:=s.r N i
  let y:=fun j => o.v (s.r j a)
  let b:=N-m
  let M:=b+(k-R.off)
  have ay:y b=o.x i m:=by
    have f:s.r N i=s.r (N-m) (t.atN i m):=by
      unfold Sym.r; rw [←t.atA,Nat.add_sub_of_le h]
    unfold y a b Orbit.x;rw [f,s.rr]
  have step (j):act (R.V (t.d (t.atN a j))) (y j)=sm R.p (y (j+1)):=by
    have w:=o.bw (s.r (j+1) a)
    rw [s.rS,show t.d (s.r (j+1) a)=t.d (t.atN a j) by unfold Sym.r;rw [t.atS,s.db]] at w
    exact w
  let P:=fun j => R.V (tr (t.word a n) (M-(j+1)))
  have f (r) (l:r≤M) :
      dot (slide P R.l r) (y (M-r))=R.p^r*dot R.l (y M):=by
    induction r with
    | zero => simp [slide]
    | succ r ih =>
      change dot (lin (slide P R.l r) (R.V (tr (t.word a n) (M-(r+1))))) _=_
      have:M≤n:=u
      rw [dlin,t.tr_word a (by omega),step,show M-(r+1)+1=M-r by omega,dot_right,
        ih (by omega),pow_succ',mul_assoc]
  have l:=f (k-R.off) (by unfold M;omega)
  rw [show M-(k-R.off)=b from Nat.add_sub_cancel _ _,ay] at l
  change R.p^k∣dot (slide P R.l (k-R.off)) _
  rw [l]
  have v:=mul_dvd_mul_left (R.p^(k-R.off)) (o.left (s.r M a))
  rwa [←pow_add,Nat.sub_add_cancel g] at v
structure Poles (R:Rule):Prop where
  off:R.off≤1
  sep:∀ w v a b k,2≤k → ¬Dvd R.p (vc (west R w a k) (east R v b k))
def low (R:Rule) (N m:ℕ):=min (m+R.off) (N-m+1)
def highK (R:Rule) (N m:ℕ):=max (m+R.off) (N-m+1)
def extL (R:Rule) (N m:ℕ):=highK R N m-(m+R.off)
def extR (R:Rule) (N m:ℕ):=highK R N m-(N-m+1)
def pole (R:Rule) (w v N m:ℕ) :=
  mu R.wt (vc (west R v (N-m) (low R N m)) (east R w m (low R N m)))
lemma distant (o:Orbit R t D) (s:Sym t z) (p:Poles R) (i j:α) (N m e)
    (h:m≤N) (g:2≤N)
    (u:¬R.p∣Q R.wt (add (o.x i m) (o.x j m)))
    (a:t.word (s.r N i) (N+(extL R N m+e))=t.word (s.r N j) (N+(extL R N m+e)))
    (b:t.word i (N+(extR R N m+e))=t.word j (N+(extR R N m+e))) :
    Dvd (R.p^(highK R N m+e)) (sub (o.x i m) (o.x j m)):=by
  have d:=p.off
  let k:=highK R N m+e
  have hk:2≤k:=by unfold k highK;omega
  have l (x):=west_ok o s x (N+(extL R N m+e)) N m k (by omega) h
    (by unfold k extL highK;omega)
  have r (x):=east_ok o x (N+(extR R N m+e)) m k (by omega)
    (by unfold k extR highK;omega)
  have l':=l i
  have r':=r i
  rw [a] at l';rw [b] at r'
  exact midpoint o.prime _ _ _ _ u (p.sep _ _ _ _ _ hk) (by omega) l' r' (l j) (r j)
    ((o.xN i m).trans (o.xN j m).symm)
lemma close (o:Orbit R t D) (s:Sym t z) (p:Poles R) (i j:α) (N m e)
    (f:1 ≤ m) (h:m≤N)
    (u:¬R.p∣Q R.wt (add (o.x i m) (o.x j m)))
    (a:t.word (s.r N i) N=t.word (s.r N j) N)
    (b:t.word i N=t.word j N) (q:Vec)
    (d:Dvd (R.p^e) (sub (o.x i m) (o.x j m)))
    (v:Along (R.p^(low R N m)) q (pole R (t.word j N) (t.word (s.r N j) N) N m)) :
    R.p^e*R.p^(low R N m) ∣ dot q (sub (o.x i m) (o.x j m)):=by
  have g:=p.off
  have l (x):=west_ok o s x N N m (low R N m) (by unfold low;omega) h (by unfold low;omega)
  have r (x):=east_ok o x N m (low R N m) (by unfold low;omega) (by unfold low;omega)
  have l':=l i
  have r':=r i
  rw [a] at l';rw [b] at r'
  exact liftPole o.prime _ _ _ _ u l' r' (l j) (r j) ((o.xN i m).trans (o.xN j m).symm) d v
structure Table where
  cap:ℕ → ℤ
  check:Vec → Bool
  shifts:ℕ
  geo:ℕ → ℕ
  radix:ℕ
def pick (t k r i:ℤ):=(t*r+k/2)%k-k/2+k*(i-16)
def probe (b:Table) (z:Vec) (k:ℤ) (c:ℕ):Vec :=
  let x:ℤ:=↑(c%b.radix)
  let s:=b.shifts >>> (15*(c/b.radix%64))
  ⟨pick z.x k x (s%32),pick z.y k x (s/32%32),pick z.z k x (s/1024%32)⟩
lemma along (b:Table) (z:Vec) (k:ℤ) (c:ℕ):Along k (probe b z k c) z:=by
  have l (t r i):k∣pick t k r i-r*t:=by
    unfold pick;rw [Int.emod_def]
    exact ⟨i-16-(t*r+k/2)/k,by ring⟩
  exact ⟨↑(c%b.radix),l _ _ _,l _ _ _,l _ _ _⟩
def middle (v:Vec):Vec :=
  let r:ℤ:=↑(max v.x.natAbs (max v.y.natAbs v.z.natAbs))
  ⟨(v.x*67108864)/r,(v.y*67108864)/r,(v.z*67108864)/r⟩
def rowset (R:Rule) (w N m b n i:ℕ):Vec :=
  row R w m (((b >>> (2+7*(i%n)))%128)%(8*(N+1)))
def center (A:ℕ → Vec) (n:ℕ):Vec :=
  Nat.rec (⟨0,0,0⟩:Vec) (fun i a => add a (middle (ray A i))) n
def baseL (u:ℕ):=(17-u)/6
def widthTest (R:Rule) (b:Table) (N m u:ℕ) (k W:ℤ) :=
  let l:=baseL u
  decide (W^2*b.cap (u+6*l-12) < (Y*2*R.p^(highK R N m+l)*k)^2)
def passes (R:Rule) (b:Table) (V:Quad) (N m u g:ℕ):Bool :=
  let r:=low R N m
  let z:=pole R V.a V.c N m
  let k:=R.p^r
  let q:=probe b z k g
  let v:=probe b z k (g/(64*b.radix))
  let a:=g/(64*b.radix)^2
  let n:=a%4+3
  let A:=rowset R V.a N m a n
  let c:=center A n
  decide (1 ≤ m∧m≤N) && b.check q && b.check v &&
  clearRay n A c (mu R.wt (vc q v)) &&
  widthTest R b N m u k (max (spanQ R.wt c q n A) (spanQ R.wt c v n A))
structure Level (R:Rule) (b:Table) (D f:ℤ) (j k:ℕ):Prop where
  fd:0<f
  mono:Monotone b.cap
  step:∀ i,b.cap (i+6)=b.cap i*(R.p^1)^2
  room:4*D ≤ f^2*b.cap (j+1)*(R.p^k)^2
  size:j<42
  tail:k=0∨Bins.tail j=true
variable {b:Table} {f:ℤ} {j k:ℕ}
lemma Level.shift (h:Level R b D f j k) (i a) :
    b.cap (i+6*a)=b.cap i*(R.p^a)^2:=by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.mul_succ,←add_assoc,h.step,ih,pow_succ R.p a,pow_one];ring
lemma Level.width (h:Level R b D f j k) (hp:0<R.p) (N m u:ℕ) (c W:ℤ)
    (g:widthTest R b N m u c W=true) :
    W^2*D < (f*(R.p^(highK R N m+(stage j u+k))*c)*Y)^2:=by
  let l:=baseL u
  let t:=u+6*l-12
  have lt:W^2*b.cap t < (Y*2*R.p^(highK R N m+l)*c)^2:=of_decide_eq_true g
  have r:=h.mono (show j+1+6*l≤t+6*stage j u by unfold t l baseL stage;omega)
  rw [h.shift,h.shift] at r
  have a:=mul_le_mul_of_nonneg_right h.room
    (mul_nonneg (sq_nonneg W) (sq_nonneg (R.p^l)))
  have e:=mul_le_mul_of_nonneg_left r (show 0≤W^2*f^2*(R.p^k)^2 by positivity)
  have d:=h.fd
  have z:=mul_lt_mul_of_pos_right lt (show 0<f^2*(R.p^k)^2*(R.p^(stage j u))^2 by positivity)
  apply lt_of_mul_lt_mul_right _ (show 0≤4*(R.p^l)^2 by positivity)
  rw [pow_add] at z
  rw [pow_add,pow_add R.p (stage j u)]
  linarith only [a,e,z]
structure Local {R:Rule} {t:Track α} {D:ℤ} (o:Orbit R t D) (b:Table) (f:ℤ) (M:ℕ) where
  label:α → ℕ
  bound:∀ i,label i<M
  unit:∀ i j,label i=label j → ¬R.p∣Q R.wt (add (o.v i) (o.v j))
  twice:∀ i j q,b.check q=true → ∀ x y:ℕ,
    R.p^x*R.p^y ∣ dot q (sub (o.v i) (o.v j)) → f*(R.p^x*R.p^y) ∣ dot q (sub (o.v i) (o.v j))
variable {M:ℕ}
lemma narrow (o:Orbit R t D) (s:Sym t z) (p:Poles R) (l:Local o b f M)
    (h:Level R b D f j k) (V:Quad) (N m u g:ℕ)
    (hn:2≤N) (ok:passes R b V N m u g=true)
    (i a:α) (i1:s.pack N i=V) (a1:s.pack N a=V)
    (c:l.label (t.atN i m)=l.label (t.atN a m))
    (d:t.word (s.r N i) (N+(extL R N m+(stage j u+k)))=t.word (s.r N a) (N+(extL R N m+(stage j u+k))))
    (e:t.word i (N+(extR R N m+(stage j u+k)))=t.word a (N+(extR R N m+(stage j u+k)))) :
    i=a:=by
  subst V
  let r:=low R N m
  let y:=pole R (t.word a N) (t.word (s.r N a) N) N m
  let q:=probe b y (R.p^r) g
  let v:=probe b y (R.p^r) (g/(64*b.radix))
  let w:=g/(64*b.radix)^2
  let n:=w%4+3
  let A:=rowset R (t.word a N) N m w n
  let Z:=center A n
  rw [←a1] at ok
  change (decide (1 ≤ m∧m≤N) && b.check q && b.check v &&
    clearRay n A Z (mu R.wt (vc q v)) && widthTest R b N m u (R.p^r)
    (max (spanQ R.wt Z q n A) (spanQ R.wt Z v n A)))=true at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨f0,h0⟩,cq⟩,cv⟩,ca⟩,cw⟩:=ok
  have u1:t.word i N=t.word a N:=congrArg Quad.a a1.symm
  have u2:t.word (s.r N i) N=t.word (s.r N a) N:=congrArg Quad.c a1.symm
  have m0:=l.unit _ _ c
  have du:=distant o s p i a N m _ h0 hn m0 d e
  have bq:=l.twice _ _ q cq _ _
    (close o s p i a N m _ f0 h0 m0 u2 u1 q du (along _ _ _ _))
  have bv:=l.twice _ _ v cv _ _
    (close o s p i a N m _ f0 h0 m0 u2 u1 v du (along _ _ _ _))
  have ha (x) (e:t.word x N=t.word a N) (t':ℕ) (_:t'<n):0<dot (A t') (o.x x m):=by
    unfold A rowset
    rw [←e]
    apply o.row_pos _ _ _ _ h0
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by decide)).mpr
      (by rw [mul_comm (N+1)];exact Nat.mod_lt _ (by omega)))
  have hn':0<n:=by unfold n;omega
  have hp:=o.pos
  have hf:=h.fd
  apply t.atI m
  apply o.inj
  refine meet o.metric A n hn' (by intro x;simp [A,rowset,Nat.add_mod_right]) (o.x i m) (o.x a m)
    q v Z (ha i u1) (ha a rfl) ((o.xN i m).trans (o.xN a m).symm) _ (by positivity) bq bv ca ?_
  rw [o.xN]
  exact h.width hp N m u _ _ cw
namespace Machine
variable {g:Machine}
lemma capacity (o:Orbit R t D) (s:Sym t z) (p:Poles R) (l:Local o b f M)
    (h:Level R b D f j k) (c:g.Covers R t)
    (V:Quad) (N m u x q:ℕ) (hn:2≤N) (ok:passes R b V N m u x=true)
    (S:Finset α) (hs:∀ i∈S,s.pack N i=V∧g.takeTo i t N=q) :
    S.card ≤ g.qty (extL R N m+(stage j u+k)) (g.back V.c N/2) *
      (g.qty (extR R N m+(stage j u+k)) (q/2)*M):=by
  apply qtyBound o c S (s.r N) N V.c
  · intro i hi
    have e:t.word (s.r N i) N=V.c:=congrArg Quad.c (hs i hi).1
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
def fee (g:Machine) (R:Rule) (s:Speed) (N r t m i:ℕ) (e:Bool) :=
  g.quote s r (extL R N m+i) e*g.quote s t (extR R N m+i) e
def charge (g:Machine) (R:Rule) (z:Scheme) (s:Speed) (b:Table) (V:Quad) (q:ℕ):ℕ :=
  if V.a=V.lead then
    let d:=V.toll z
    if d=0 then 0 else
    let y:=b.geo V.a
    let m:=y%16
    let u:=y/16%64
    if passes R b V (z.h+1) m u (y/1024) then
      d*V.mult*normval (fun r => normval (fun t =>
        profile u (g.fee R s (z.h+1) r t m)) (q/2)) (g.back V.c (z.h+1)/2)
    else tier 43
  else 0
def priceAt (g:Machine) (R:Rule) (z:Scheme) (s:Speed) (b:Table) (j U:ℕ) (V:Quad) (q:ℕ) :=
  let y:=b.geo V.a
  let m:=y%16
  let u:=y/16%64
  V.pay z*(if passes R b V (z.h+1) m u (y/1024) then
    g.fee R s (z.h+1) (g.back V.c (z.h+1)/2) (q/2) m (stage j u) (tail j)
    else U)
lemma price_read (g:Machine) (R:Rule) (z:Scheme) (s:Speed) (b:Table) (j U:ℕ) (hj:j<42)
    (V:Quad) (q:ℕ):Fund j (g.charge R z s b V q) (g.priceAt R z s b j U V q):=by
  by_cases e:V.a=V.lead
  · by_cases v:V.toll z=0
    · simp only [charge,e,if_true,v,priceAt,Quad.pay,zero_mul];exact empty _
    simp only [charge,priceAt,Quad.pay,e,if_true,if_neg v,nv]
    split
    · exact times (price hj _ _) _
    left;rw [tierB]
  simp only [charge,priceAt,Quad.pay,if_neg e,zero_mul];exact empty _
end Machine
namespace Machine
variable {g:Machine} {r:Speed}
lemma billing [Fintype α] (o:Orbit R t D) (s:Sym t z) (p:Poles R) (l:Local o b f M)
    (h:Level R b D f j k) (c:g.Covers R t) (st:g.steady r=true)
    (z1:1 ≤ z.h) (V:Quad) (q:ℕ) (S:Finset α)
    (hs:∀ i∈S,s.pack (z.h+1) i=V∧g.takeTo i t (z.h+1)=q) :
    S.card*V.pay z*(128^2*(r.b^k)^2) ≤
      g.priceAt R z r b j (Fintype.card α*(128^2*(r.b^k)^2)) V q*((r.a^k)^2*M):=by
  obtain u|u:=S.eq_empty_or_nonempty
  · simp [u]
  obtain ⟨i,hi⟩:=u
  let N:=z.h+1
  let m:=b.geo V.a%16
  let u:=b.geo V.a/16%64
  let x:=g.back V.c N/2
  have hx:x<2048:=by
    have e:t.word (s.r N i) N=V.c:=congrArg Quad.c (hs i hi).1
    unfold x
    rw [←e,back_ok _ _ _ _ _ le_rfl]
    have:=boundState o c (s.r N i) N
    omega
  have hy:q/2<2048:=by
    rw [←(hs i hi).2];have:=boundState o c i (z.h+1);omega
  have hm:0<M:=lt_of_le_of_lt (Nat.zero_le _) (l.bound i)
  unfold priceAt
  dsimp only
  split
  next e =>
    have v:=capacity o s p l h c V N m u _ q (by unfold N;omega) e S hs
    have w:=Nat.mul_le_mul (quote_ok st x hx (extL R N m+stage j u) k (tail j) h.tail)
      (quote_ok st (q/2) hy (extR R N m+stage j u) k (tail j) h.tail)
    rw [add_assoc (extL R N m),add_assoc (extR R N m)] at w
    apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ v))
    unfold fee
    change _ ≤ V.pay z*(g.quote r x (extL R N m+stage j u) (tail j) *
      g.quote r (q/2) (extR R N m+stage j u) (tail j))*_
    convert Nat.mul_le_mul_left (V.pay z*M) w using 1 <;> ring
  next =>
    have w:1≤(r.a^k)^2*M:=Nat.mul_pos (pow_pos (pow_pos r.pos _) _) hm
    apply le_trans _ (Nat.le_mul_of_pos_right _ w)
    rw [mul_comm S.card,mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (card_le_univ S))
theorem bound [Fintype α] (o:Orbit R t D) (s:Sym t z) (p:Poles R) (l:Local o b f M)
    (h:Level R b D f j k) (c:g.Covers R t) (st:g.steady r=true)
    (z1:1 ≤ z.h) (lt:∀ i,t.s i<limit z) {X}
    (check:g.pool z (g.charge R z r b)=X)
    (hx:X<B^43) :
    2*Fintype.card α*(128^2*(r.b^k)^2) ≤ readAt j X*((r.a^k)^2*M):=by
  subst X
  rw [poolRead (price_read g R z r b j (Fintype.card α*(128^2*(r.b^k)^2)) h.size) hx]
  exact collect o s c lt _ _ _ (billing o s p l h c st z1)
end Machine
open Machine
namespace EvenNet
def trit:Nat → Mat
| 0 => ⟨⟨1,2,-2⟩,⟨2,1,2⟩,⟨2,-2,-1⟩⟩
| 1 => ⟨⟨-2,2,1⟩,⟨-1,-2,2⟩,⟨2,1,2⟩⟩
| _ => ⟨⟨-2,-1,-2⟩,⟨2,-2,-1⟩,⟨-1,-2,2⟩⟩
def unitA:Vec:=⟨1,0,0⟩
def patch:Nat → List Vec
  | 0 => [⟨-1,0,1⟩,⟨-1,0,-1⟩,⟨0,-1,1⟩,⟨0,-1,-1⟩]
  | 1 => [⟨1,0,2⟩,⟨1,0,-2⟩,⟨0,1,2⟩,⟨0,1,-2⟩,⟨2,-1,0⟩,⟨-1,2,0⟩]
  | 2 => [⟨2,-1,0⟩,⟨-1,2,0⟩,⟨-1,0,1⟩,⟨0,-1,1⟩]
  | 3 => [⟨2,-1,0⟩,⟨-1,2,0⟩,⟨-1,0,-1⟩,⟨0,-1,-1⟩]
  | 4 => [⟨1,0,1⟩,⟨-2,0,-1⟩,⟨2,-1,0⟩,⟨0,1,2⟩]
  | 5 => [⟨0,1,1⟩,⟨0,-2,-1⟩,⟨-1,2,0⟩,⟨1,0,2⟩]
  | 6 => [⟨1,0,-1⟩,⟨-2,0,1⟩,⟨2,-1,0⟩,⟨0,1,-2⟩]
  | _ => [⟨0,1,-1⟩,⟨0,-2,1⟩,⟨-1,2,0⟩,⟨1,0,-2⟩]
def face (c i:Nat):Vec:=(patch c).getD (i%8) ((patch c).getD 0 unitA)
def turn (R:Mat):Mat :=
  ⟨⟨R.a.x,R.b.x,R.c.x⟩,⟨R.a.y,R.b.y,R.c.y⟩,⟨R.a.z,R.b.z,R.c.z⟩⟩
def sys:Rule:=⟨3,⟨1,1,1⟩,trit,fun i => turn (trit i),face,⟨0,0,1⟩,⟨0,0,1⟩,1⟩
def roof (t:ℕ):ℤ:=450000000000*3^(t/3)*(if t%3=0 then 20 else if t%3=1 then 28 else 41)
def sp:Speed:=⟨5,3,18,by decide,by decide⟩
def Pass (d s:ℤ):=0 < d∧(d ≤ s∨d ≤ -s)
def Angle (a b e:ℤ):Prop :=
  Pass (a+e) (a-b-e)∨Pass (a-e) (a-b+e) ∨
  Pass (b+e) (b-a-e)∨Pass (b-e) (b-a+e) ∨
  Pass (-a-b) (b-a+e)∨Pass (-a-b) (b-a-e)
def H (v:Vec):=Angle v.x v.y v.z
def J (v:Vec):Vec:=⟨v.y,v.x,v.z⟩
def K (v:Vec):Vec:=⟨v.y,v.x,-v.z⟩
def shade (v:Vec):ℕ :=
  if 0<v.x then if v.x<v.z then 2 else if v.x< -v.z then 3 else 1
  else if -v.x<v.z then 4 else if -v.y<v.z then 5 else if v.z<v.x then 6 else if v.z<v.y then 7 else 0
set_option maxHeartbeats 2400000 in
lemma basic {a b e:ℤ} (x:a%3≠0) (y:b%3≠0) (z:e%3=0) (g:¬Angle a b e) :
    let v:Vec:=⟨a,b,e⟩
    shade v<8∧shade (K v)=flipC (shade v)∧shade (J v)=revC (shade v) ∧
    ∀ i,0<dot (face (shade v) i) v:=by
  unfold Angle Pass at g
  dsimp only [shade,J,K]
  split_ifs <;> try omega
  all_goals
    refine ⟨by decide,by decide,by decide,?_⟩
    intro i
    unfold face
    have hi:=Nat.mod_lt i (show 0<8 by decide)
    interval_cases i%8 <;> norm_num [dot,patch,List.getD] <;> omega
variable {m u:ℤ}
abbrev Frm (m u:ℤ):={ v:Vec // Q sys.wt v=m∧v.x%3=u%3∧v.y%3=u%3∧v.z%3=0 }
def A (i:Frm m u):Frm m u :=
  ⟨K i,by simp [K,sys,Q,dot,mu] at *;have h:=i.prop;simp [sys,Q,dot,mu] at h; exact ⟨by linarith,h.2.2.1,h.2.1,by omega⟩⟩
def Bk (i:Frm m u):Frm m u :=
  ⟨J i,by have h:=i.prop;simp [J,sys,Q,dot,mu] at h ⊢;exact ⟨by linarith,h.2.2.1,h.2.1,h.2.2.2⟩⟩
def edge (i:Frm m u) (d:ℕ) (j:Frm m u) :=
  d<3∧act (trit d) i=sm 3 j
lemma move (r:u%3≠0) (i:Frm m u):∃ d j,edge i d j:=by
  obtain ⟨⟨a,b,e⟩,f,x,y,z⟩:=i
  simp [sys,Q,dot,mu] at f x y z
  let s:=2*((a-b+e)/3)
  have hs:3*s=2*(a-b+e):=by unfold s;omega
  have n:(a-s)^2+(b+s)^2+(s-e)^2=m:=by
    linear_combination f+s*hs
  have q:s%3=0∨s%3=(-b)%3∨s%3=a%3:=by omega
  rcases q with q|q|q
  · refine ⟨0,⟨⟨a-s,b+s,s-e⟩,?_,?_,?_,?_⟩,by decide,?_⟩
    all_goals simp [sys,Q,dot,mu,trit,act,sm,Vec.mk.injEq] <;> first | omega | linarith only [n]
  · refine ⟨1,⟨⟨e-s,s-a,b+s⟩,?_,?_,?_,?_⟩,by decide,?_⟩
    all_goals simp [sys,Q,dot,mu,trit,act,sm,Vec.mk.injEq] <;> first | omega | linarith only [n]
  · refine ⟨2,⟨⟨-b-s,s-e,s-a⟩,?_,?_,?_,?_⟩,by decide,?_⟩
    all_goals simp [sys,Q,dot,mu,trit,act,sm,Vec.mk.injEq] <;> first | omega | linarith only [n]
variable {i j k:Frm m u} {d e:ℕ}
lemma vext {v w:Vec} (a:v.x=w.x) (b:v.y=w.y) (c:v.z=w.z):v=w:=by cases v;cases w;simp_all
set_option maxHeartbeats 1000000 in
lemma unique (r:u%3≠0) (h:edge i d j) (g:edge i e k):d=e∧j=k:=by
  obtain ⟨a,b⟩:=h
  obtain ⟨c,l⟩:=g
  have x:=i.prop.2
  have y:=j.prop.2
  have z:=k.prop.2
  suffices eq:d=e by
    subst e
    have s:=b.symm.trans l
    simp [sm] at s
    exact ⟨rfl,Subtype.ext (by apply vext <;> omega)⟩
  interval_cases d <;> interval_cases e <;> first | rfl | simp [trit,act,sm,dot] at b l;omega
lemma reflect (h:edge i d j):edge (A i) (flipD d) (A j)∧edge (Bk j) d (Bk i) ∧
    act (sys.V d) j=sm 3 i:=by
  obtain ⟨a,b⟩:=h
  interval_cases d <;> simp [edge,A,Bk,J,K,sys,turn,flipD,trit,act,sm,dot] at b ⊢ <;> omega
lemma walks (s:Scheme) (sb:s.both=true) (r:u%3≠0) (h:∀ i:Frm m u,¬H i) :
    ∃ (t:Track (Frm m u)) (o:Orbit sys t m),(∀ i,o.v i=i)∧Nonempty (Sym t s):=by
  choose d f e using move (m:=m) r
  have g (i:Frm m u):=reflect (e i)
  have ur (i:Frm m u):=unique r (e _) (g i).2.1
  have ul (i:Frm m u):=unique r (e _) (g i).1
  have j (i:Frm m u):=basic (a:=i.val.x) (b:=i.val.y) (e:=i.val.z)
    (by rw [i.prop.2.1];exact r) (by rw [i.prop.2.2.1];exact r) i.prop.2.2.2 (h i)
  let p:Equiv.Perm (Frm m u):=⟨f,fun i => Bk (f (Bk i)),
    fun i => by dsimp only;rw [(ur i).2];rfl,fun i => (ur (Bk i)).2⟩
  let t:Track (Frm m u):=⟨p,fun i => shade i,d,fun i => (j i).1,fun i => (e i).1⟩
  have u0 (i:Frm m u):(3:ℤ)∣dot sys.r i:=by
    simp [sys,dot,Int.dvd_iff_emod_eq_zero,i.prop.2.2.2]
  refine ⟨t,⟨Subtype.val,Subtype.val_injective,fun i => i.prop.1,fun i => (e i).2,fun i => (g i).2.2,
    fun i => (j i).2.2.2,u0,u0,by norm_num [sys],by decide,by unfold Pos;decide⟩,fun _ => rfl,⟨?_⟩⟩
  exact ⟨⟨A,A,fun i => Subtype.ext (by simp [A,K]),fun i => Subtype.ext (by simp [A,K])⟩,
    ⟨Bk,Bk,fun _ => rfl,fun _ => rfl⟩,fun i => Subtype.ext (by simp [A,K]),fun _ => rfl,fun _ => rfl,
    fun i => (ul i).2.symm,fun i => (ur i).2,fun i => (j i).2.1,fun i => (j i).2.2.1,
    fun i => by rw [Scheme.mu,sb];exact (ul i).1,fun i => (ur i).1⟩
def pattern (b:Bool) (w:Vec) :=
  w.x%3=(if b then 2 else 1)∧w.y%3=(if b then 1 else 2)∧w.z%3=2
lemma period3 (b:Bool) (M:ℕ → Mat) (e:∀ i,∃ d<3,M i=(if b then trit d else turn (trit d))) (k) :
    pattern b (slide M ⟨0,0,1⟩ (k+1)):=by
  induction k with
  | zero =>
    obtain ⟨d,h,r⟩:=e 0
    change pattern b (lin ⟨0,0,1⟩ (M 0))
    rw [r]
    cases b <;> interval_cases d <;> unfold pattern <;> decide
  | succ k ih =>
    obtain ⟨d,h,r⟩:=e (k+1)
    change pattern b (lin (slide M ⟨0,0,1⟩ (k+1)) (M (k+1)))
    rw [r]
    generalize slide M _ (k+1)=v at ih ⊢
    cases b <;> interval_cases d <;> norm_num [pattern,lin,trit,turn,add,sm] at ih ⊢ <;> omega
lemma poles:Poles sys:=by
  refine ⟨by decide,?_⟩
  rintro w v a b (_|_|k) l u
  · omega
  · omega
  have h (x:ℕ):∃ d<3,trit x=trit d:=by
    refine ⟨min 2 x,by omega,?_⟩
    cases x with
    | zero => rfl
    | succ m => cases m <;> rfl
  have ww:pattern false (west sys w a (k+2)):=by
    refine period3 false (fun i => turn (trit (tr w (a+(k+1)-(i+1))))) ?_ k
    intro i
    obtain ⟨d,h,u⟩:=h (tr w (a+(k+1)-(i+1)))
    exact ⟨d,h,congrArg turn u⟩
  have vv:pattern true (east sys v b (k+2)):=by
    exact period3 true (fun i => trit (tr v (b+(k+1)-(i+1)))) (fun i => h _) k
  have c:=Int.emod_eq_zero_of_dvd u.1
  dsimp only [vc] at c
  rw [show sys.p=(3:ℤ) from rfl,Int.sub_emod,Int.mul_emod,Int.mul_emod (west sys w a (k+2)).z,ww.2.1,ww.2.2,vv.2.1,vv.2.2] at c
  contradiction
def fct (D:ℤ):ℤ:=if D%4=3 then 2 else 1
lemma idn (v:Vec):Q sys.wt v=N v:=by simp [sys,Q,mu,N,dot]
lemma par4 (a:ℤ):a^2%4=a%2:=by
  rw [sq,Int.mul_emod]
  have l:a%4=0∨a%4=1∨a%4=2∨a%4=3:=by omega
  rcases l with l|l|l|l <;> rw [l] <;> norm_num <;> omega
lemma par3 (a:ℤ):a%3=0∧a^2%3=0∨a%3≠0∧a^2%3=1:=by
  rw [sq,Int.mul_emod]
  have l:a%3=0∨a%3=1∨a%3=2:=by omega
  rcases l with l|l|l <;> rw [l] <;> decide
lemma par (v:Vec):(N v)%4=v.x%2+v.y%2+v.z%2:=by
  simp only [N,dot,← sq]
  have:=par4 v.x
  have:=par4 v.y
  have:=par4 v.z
  omega
lemma local3 (r:u%3≠0) {t:Track (Frm m u)} (o:Orbit sys t m) (k:∀ i,o.v i=i)
    (b:Table):Nonempty (Local o b (fct m) 1):=by
  refine ⟨⟨fun _ => 0,fun _ => by decide,?_,?_⟩⟩
  · intro i j _
    rw [k,k,idn]
    have x:=i.prop.2
    have y:=j.prop.2
    simp only [N,add,dot,← sq]
    have a:=par3 (i.val.x+j.val.x)
    have b:=par3 (i.val.y+j.val.y)
    have c:=par3 (i.val.z+j.val.z)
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
    have a:=par (o.v i)
    have c:=par (o.v j)
    rw [← idn,o.norm] at a c
    unfold dot sub;dsimp
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right (by omega) _) (dvd_mul_of_dvd_right (by omega) _))
      (dvd_mul_of_dvd_right (by omega) _)
  simpa using div
end EvenNet
open Ham (cyc cyc_mag)
open Ham.Rows (total congruent Maximal)
namespace EvenNet
lemma finiteNorm {β:Type} {p:Vec} (pos:Pos p) (v:β → Vec) (inj:Function.Injective v)
    (n:ℤ) (e:∀ i,Q p (v i)=n):Finite β:=by
  let P:=Set.Icc (-n) n
  have one (a b:ℤ) (h:0<b) (l:b*a*a≤n):a∈P:=by
    have t:a*a ≤ b*a*a:=by nlinarith [mul_nonneg (show 0≤b-1 by omega) (sq_nonneg a)]
    have s:=t.trans l
    change -n≤a∧a≤n
    constructor <;> by_contra r <;> nlinarith
  have val (i:β):(v i).x∈P∧(v i).y∈P∧(v i).z∈P:=by
    have h:=e i
    obtain ⟨x,y,z⟩:=pos
    simp only [Q,dot,mu] at h
    refine ⟨one _ _ x ?_,one _ _ y ?_,one _ _ z ?_⟩
    all_goals nlinarith [mul_nonneg x.le (sq_nonneg (v i).x),mul_nonneg y.le (sq_nonneg (v i).y),
        mul_nonneg z.le (sq_nonneg (v i).z)]
  haveI:Finite P:=Set.finite_Icc _ _
  let f:β → P × P × P:=fun i => (⟨_,(val i).1⟩,⟨_,(val i).2.1⟩,⟨_,(val i).2.2⟩)
  apply Finite.of_injective f
  intro i j h
  simp [f] at h
  exact inj (vext h.1 h.2.1 h.2.2)
variable {m u:ℤ}
instance:Finite (Frm m u) :=
  finiteNorm (p:=sys.wt) (by unfold Pos;decide) Subtype.val Subtype.val_injective m fun i => i.prop.1
def sg (b:Bool) (x:ℤ):=if b then -x else x
def varied (v:Vec) (i j:Bool):=(⟨sg i v.x,sg j v.y,v.z⟩:Vec)
def rot (v:Vec) (k:Fin 3):=if k=0 then v else if k=1 then cyc v else cyc (cyc v)
abbrev Tag:=Bool × Bool × Fin 3
def variant (a:Frm m u × Tag):=rot (varied a.1 a.2.1 a.2.2.1) a.2.2.2
lemma orient (r:u%3≠0) (h:m%3=2) (v:Vec) (n:N v=m) :
    ∃ a:Frm m u × Tag,variant a=v:=by
  have aux (x y z:ℤ) (e:x^2+y^2+z^2=m) (f:z%3=0) :
      ∃ a:Frm m u,∃ i j,varied a i j=⟨x,y,z⟩:=by
    have:=par3 x
    have:=par3 y
    have:=par3 z
    have sign (b:ℤ) (t:b%3≠0):∃ i,(sg i b)%3=u%3:=by
      by_cases s:b%3=u%3
      · exact ⟨false,s⟩
      exact ⟨true,show (-b)%3=u%3 by omega⟩
    obtain ⟨i,hi⟩:=sign x (by omega)
    obtain ⟨j,hj⟩:=sign y (by omega)
    refine ⟨⟨⟨sg i x,sg j y,z⟩,?_,hi,hj,f⟩,i,j,?_⟩
    · rw [idn]
      cases i <;> cases j <;> simp [sg,N,dot] <;> linarith only [e]
    cases i <;> cases j <;> simp [varied,sg]
  obtain ⟨x,y,z⟩:=v
  simp only [N,dot,← sq] at n
  have:=par3 x
  have:=par3 y
  have:=par3 z
  rcases (by omega:z%3=0∨x%3=0∨y%3=0) with e|e|e
  · obtain ⟨a,i,j,q⟩:=aux x y z n e
    exact ⟨(a,i,j,0),q⟩
  · obtain ⟨a,i,j,q⟩:=aux y z x (by linarith) e
    exact ⟨(a,i,j,2),congrArg (fun w => cyc (cyc w)) q⟩
  obtain ⟨a,i,j,q⟩:=aux z x y (by linarith) e
  exact ⟨(a,i,j,1),congrArg cyc q⟩
lemma sphere [Fintype (Frm m u)] (r:u%3≠0) (h:m%3=2) (W:Finset Vec) (hw:∀ w∈W,N w=m) :
    W.card≤12*Fintype.card (Frm m u):=by
  have s:W ⊆ univ.image (@variant m u):=fun w hw' =>
    let ⟨a,g⟩:=orient r h w (hw w hw')
    mem_image.mpr ⟨a,mem_univ _,g⟩
  apply (card_le_card s).trans
  apply card_image_le.trans
  simp [Tag,mul_comm]
variable {D:ℕ} {v:Vec}
def multD (D:ℕ):=if D%4=3 then 6 else 4
lemma quota [Fintype (Frm D u)] (d:D%4=3∨D%4=2)
    (r:u%3≠0) (h:(D:ℤ)%3=2) (n:N v=D) :
    Maximal v D (multD D*Fintype.card (Frm D u)):=by
  intro W g
  have p:=par v
  rw [n] at p
  have l (w) (a:w∈W):=(g w a).1
  unfold multD
  split
  · rename_i h3
    have dist:Disjoint W (W.image neg):=by
      rw [disjoint_left]
      intro w hw hz
      obtain ⟨z,j,rfl⟩:=mem_image.mp hz
      have f (w) (b:w∈W):=(g w b).2.2.2.2 (by omega) (by omega) (by omega)
      have e:=f z j
      have a:=f _ hw
      simp only [Ham.Rows.total,neg,sm] at e a
      omega
    have j:=sphere r h (W ∪ W.image neg) (by
      intro w hw
      rcases mem_union.mp hw with m|m
      · exact l _ m
      obtain ⟨z,b,rfl⟩:=mem_image.mp m
      rw [← l z b];simp [N,dot,neg,sm])
    rw [card_union_of_disjoint dist,card_image_of_injective _ (by intro a b e;cases a;cases b;simp [neg,sm] at e ⊢;exact e)] at j
    omega
  have fi:Function.Injective cyc:=by
    rintro ⟨a,b,c⟩ ⟨x,y,z⟩
    simp [cyc,and_comm,and_left_comm]
  have far (w) (a:w∈W) (b:cyc w∈W):False:=by
    obtain ⟨x,y,z,_⟩:=(g _ a).2
    obtain ⟨i,j,k,_⟩:=(g _ b).2
    dsimp [cyc] at i j k
    omega
  let F:=W.image cyc
  let G:=F.image cyc
  have d1:Disjoint W F:=by
    rw [disjoint_left]
    intro w a b
    obtain ⟨z,f,rfl⟩:=mem_image.mp b
    exact far z f a
  have d2:Disjoint (W ∪ F) G:=by
    rw [disjoint_left]
    intro w a b
    obtain ⟨z,i,rfl⟩:=mem_image.mp b
    obtain ⟨y,j,rfl⟩:=mem_image.mp i
    rcases mem_union.mp a with a|a
    · exact far _ a j
    obtain ⟨b,k,e⟩:=mem_image.mp a
    exact far _ j (fi e ▸ k)
  have j:=sphere r h ((W ∪ F) ∪ G) (by
    intro w hw
    simp only [G,F,mem_union,mem_image] at hw
    rcases hw with (a|⟨y,a,rfl⟩)|⟨_,⟨y,a,rfl⟩,rfl⟩ <;> simpa only [cyc_mag] using l _ a)
  rw [card_union_of_disjoint d2,card_union_of_disjoint d1] at j
  simp only [G,F,card_image_of_injective _ fi] at j
  omega
end EvenNet
namespace Levels
def lo:ℕ:=9000000000000
lemma logLo {x:ℝ} (h:lo≤x):29≤log x:=by
  have e:=log_le_log (by norm_num:(0:ℝ)<2^42) (show (2:ℝ)^42≤x by exact le_trans (by norm_num [lo]) h)
  rw [log_pow] at e
  norm_num at e
  linarith [Real.log_two_gt_d9]
structure Grid (A:ℕ → ℕ) (p d:ℕ) (s:Speed):Prop where
  start:A 0=lo
  mono:Monotone A
  step:∀ j,A (j+6)=A j*p^2
  big:1 < p
  gain:s.a^2*(290+2*d) ≤ s.b^2*(p*290)
  lg:Real.log (p:ℝ) ≤ (d:ℝ)/10
variable {A:ℕ → ℕ} {p d E j k:ℕ} {s:Speed}
lemma shift (g:Grid A p d s) (i k:ℕ):A (i+6*k)=A i*(p^k)^2:=by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,←add_assoc,g.step,ih,pow_succ];ring
lemma cover (g:Grid A p d s) (h:lo≤E) :
    ∃ j k:ℕ,j<42∧(k=0∨Bins.tail j=true)∧A j*(p^k)^2≤E∧E<A (j+1)*(p^k)^2:=by
  have e:∃ n,A n>E:=by
    obtain ⟨n,_,hn⟩:=exists_nat_pow_near ((by decide:1≤lo).trans h) g.big
    refine ⟨0+6*(n+1),?_⟩
    rw [shift g,g.start]
    exact hn.trans_le ((Nat.le_pow (by decide:0<2)).trans (Nat.le_mul_of_pos_left _ (by decide:0<lo)))
  have i:=Nat.find_spec e
  have u:Nat.find e≠0:=by intro a;rw [a,g.start] at i;omega
  obtain ⟨n,eq⟩:=Nat.exists_eq_succ_of_ne_zero u
  rw [eq] at i
  have b:=le_of_not_gt (Nat.find_min e (show n<Nat.find e by omega))
  by_cases j:n<36
  · exact ⟨n,0,by omega,.inl rfl,by simpa using b,by simpa using i⟩
  let k:=(n-36)/6
  let r:=36+(n-36)%6
  have q:n=r+6*k:=by unfold k r;omega
  refine ⟨r,k,by unfold r;omega,.inr (by unfold Bins.tail;dsimp [r];simp),?_,?_⟩
  · rwa [←shift g,←q]
  rwa [← shift g,show r+1+6*k=n+1 by omega]
def bits (A:ℕ → ℕ) (j:ℕ):=(A (j+1)).log2+1
def rate (A:ℕ → ℕ) (j:ℕ):ℕ:=7*bits A j
def check (A:ℕ → ℕ) (x M a b:ℕ) :=
  allN 42 fun j => decide (A (j+1)≤2^bits A j∧290≤rate A j ∧
    (rate A j*b*readAt j x*M)^2 ≤ A j*(10*a*32768)^2)
lemma decay (g:Grid A p d s) (r k:ℕ) (h:290≤r) :
    (s.a^k)^2*(r+2*d*k) ≤ (s.b^k)^2*p^k*r:=by
  induction k with
  | zero => simp
  | succ k ih =>
    let y:=r+2*d*k
    have w:290≤y:=h.trans (Nat.le_add_right _ _)
    have f:s.a^2*(y+2*d) ≤ s.b^2*p*y:=by
      have a:=Nat.mul_le_mul_right y g.gain
      nlinarith only [a,Nat.mul_le_mul_left (s.a^2*(2*d)) w]
    calc
      _=(s.a^k)^2*(s.a^2*(y+2*d)):=by unfold y;rw [pow_succ];ring
      _ ≤ (s.a^k)^2*(s.b^2*p*y):=Nat.mul_le_mul_left _ f
      _=(s.a^k)^2*y*(s.b^2*p):=by ring
      _ ≤ ((s.b^k)^2*p^k*r)*(s.b^2*p):=Nat.mul_le_mul_right _ ih
      _=_:=by rw [pow_succ,pow_succ];ring
lemma logcap (g:Grid A p d s) (h:lo≤E) (u:E<A (j+1)*(p^k)^2)
    (v:A (j+1)≤2^bits A j):10*log E ≤ (↑(rate A j+2*d*k):ℝ):=by
  have q:=u.trans_le (Nat.mul_le_mul_right _ v)
  have e:0<E:=lt_of_lt_of_le (by decide:0<lo) h
  have p0:(0:ℝ)<p:=Nat.cast_pos.mpr (by have:=g.big;omega)
  have f:=log_le_log (Nat.cast_pos.mpr e:(0:ℝ)<E) (show (E:ℝ) ≤ 2^bits A j*((p:ℝ)^k)^2 by exact_mod_cast q.le)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at f
  unfold rate
  push_cast at *
  nlinarith only [f,mul_le_mul_of_nonneg_left g.lg (Nat.cast_nonneg k:(0:ℝ)≤k),
    mul_le_mul_of_nonneg_left (show log 2≤7/10 by linarith [Real.log_two_lt_d9]) (Nat.cast_nonneg (bits A j):(0:ℝ)≤_)]
lemma upper {x M a b F:ℕ} (g:Grid A p d s) (h:lo≤E) (t:check A x M a b=true)
    (l:∀ j k:ℕ,j<42 → (k=0∨Bins.tail j=true) → E<A (j+1)*(p^k)^2 →
      2*F*(128^2*(s.b^k)^2) ≤ readAt j x*((s.a^k)^2*M)) :
    (b:ℝ)*F*log E≤(a:ℝ)*√E:=by
  obtain ⟨j,k,hj,z,le,lt⟩:=cover g h
  obtain ⟨v,w,r⟩:=of_decide_eq_true (all_ok t j hj)
  have gt:=decay g _ k w
  have q:=l j k hj z lt
  let c:=rate A j+2*d*k
  have f:32768*F*(b*c) ≤ rate A j*b*readAt j x*M*p^k:=by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos (pow_pos s.good k) 2)
    calc
      _=2*F*(128^2*(s.b^k)^2)*(b*c):=by ring
      _ ≤ readAt j x*((s.a^k)^2*M)*(b*c):=Nat.mul_le_mul_right _ q
      _=(s.a^k)^2*c*(b*readAt j x*M):=by ring
      _ ≤ ((s.b^k)^2*p^k*rate A j)*(b*readAt j x*M):=Nat.mul_le_mul_right _ gt
      _=_:=by ring
  have r2:(32768*F*(b*c))^2 ≤ E*(10*a*32768)^2:=calc
    _ ≤ (rate A j*b*readAt j x*M*p^k)^2:=Nat.pow_le_pow_left f _
    _=(rate A j*b*readAt j x*M)^2*(p^k)^2:=mul_pow _ _ _
    _ ≤ A j*(10*a*32768)^2*(p^k)^2:=Nat.mul_le_mul_right _ r
    _=A j*(p^k)^2*(10*a*32768)^2:=by ring
    _ ≤ _:=Nat.mul_le_mul_right _ le
  have r3:32768*(F:ℝ)*(b*c)≤√E*(10*a*32768):=by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow (√E),sq_sqrt (by positivity)]
    exact_mod_cast r2
  have ll:10*log E ≤ c:=logcap g h lt v
  nlinarith only [r3,mul_le_mul_of_nonneg_left ll (show 0≤(b:ℝ)*F by positivity)]
structure Verified (R:Rule) (g:Machine) (z:Scheme) (s:Speed) (b:Table) (A:ℕ → ℕ) (M a c:ℕ):Prop where
  large:1≤z.h
  covers:∃ ban k,∀ i<limit z,g.audit R ban k 0 (4*i) (root i) 8193=true
  steady:g.steady s=true
  total:∃ x,g.pool z (g.charge R z s b)=x∧x<B^43∧check A x M a c=true
lemma conclusion [Fintype α] {C:ℤ} {M a c} {mach:Machine} (o:Orbit R t D)
    (q:Sym t z) (pl:Poles R) (l:Local o b f M)
    (u:Verified R mach z s b A M a c) (lt:∀ i,t.s i<limit z)
    (g:Grid A p d s) (rp:R.p=p) (h:lo≤E)
    (hf:0<f) (hc:0<C) (rel:C*D=f^2*E)
    (eq:∀ i,C*b.cap i=4*A i) :
    (c:ℝ)*Fintype.card α*log E≤(a:ℝ)*√E:=by
  obtain ⟨z1,⟨ban,n,hb⟩,st,x,x1,x2,x3⟩:=u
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
  have y:(E:ℤ)≤(A (j+1):ℤ)*((p:ℤ)^k)^2:=by exact_mod_cast t2.le
  linear_combination 4*rel+(f^2*((p:ℤ)^k)^2)*(eq (j+1)).symm+4*f^2*y
def boxes (p r w i:ℕ):ℕ :=
  450000000000*p^(i/3)*(if i%3=0 then 20 else if i%3=1 then r else w)
lemma table {r w} (pr:1<p) (hr:20≤r) (hw:r≤w) (hp:w≤20*p)
    (hc:s.a^2*(290+2*d) ≤ s.b^2*(p*290)) (hl:log p≤(d:ℝ)/10):Grid (boxes p r w) p d s:=by
  refine ⟨by simp [boxes,lo],?_,?_,pr,hc,hl⟩
  · apply monotone_nat_of_le_succ
    intro i
    unfold boxes
    by_cases a:i%3=2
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
lemma grid:Grid (boxes 3 28 41) 3 11 sp :=
  table (by decide) (by decide) (by decide) (by decide) (by decide)
    (by norm_num;linarith [Real.log_three_lt_d9])
def energy (D:ℕ):=if D%4=3 then D else 4*D
lemma key {D:ℕ} {u:ℤ} (hd:D%4=3∨D%4=2) (hl:lo≤energy D)
    (h3:D%3=2) (hu:u%3≠0)
    {g z b} (v:Verified sys g z sp b (boxes 3 28 41) 1 19 40)
    (bz:z.both=true) (bc:b.cap=roof)
    (lower:∀ c,(∀ w:Vec,N w=D → Maximal w D c) →
      19/5*√D < c*log (4*D:ℕ)) :
    ∃ i:Frm D u,H i:=by
  classical
  by_contra! no
  letI:=Fintype.ofFinite (Frm D u)
  obtain ⟨t,o,k,⟨s⟩⟩:=walks z bz hu no
  obtain ⟨l⟩:=local3 hu o k b
  have w:4*(D:ℤ)=fct D^2*energy D:=by
    unfold fct energy;split_ifs <;> push_cast <;> first | omega | ring
  have e (i):4*b.cap i=4*boxes 3 28 41 i:=by
    rw [bc];unfold roof boxes
    split_ifs <;> norm_cast
  have a:=conclusion o s poles l v (by intro i;unfold limit;rw [bz];exact t.lt _) grid rfl hl
    (by unfold fct;split <;> decide) (show (0:ℤ)<4 by decide) w e
  have j:=lower (multD D*Fintype.card (Frm D u)) (fun _ => quota hd hu (by omega))
  have q:0<D:=by omega
  have m:=Real.sqrt_nonneg (D:ℝ)
  unfold energy at hl a
  unfold multD at j
  split at hl
  next f =>
    rw [if_pos f] at a j
    have r:=logLo (show (lo:ℝ) ≤ D by exact_mod_cast hl)
    rw [Nat.cast_mul 4 D,log_mul (by norm_num) (by positivity)] at j
    have b4:=Real.log_two_lt_d9
    have g4:log 4≤2:=by rw [show (4:ℝ)=2^2 by norm_num,log_pow];norm_num;linarith
    push_cast at a j
    nlinarith only [a,j,m,mul_le_mul_of_nonneg_left (show log 4≤log D/3 by linarith)
      (Nat.cast_nonneg (Fintype.card (Frm D u)):(0:ℝ)≤_)]
  next f =>
    rw [if_neg f] at a j
    rw [Nat.cast_mul,Real.sqrt_mul (by positivity),show √(↑(4:ℕ):ℝ)=2 by norm_num] at a
    push_cast at a j
    linarith
end EvenNet
namespace Machine
def piece (g:Machine) (z:Scheme) (F:Quad → ℕ → ℕ)
    (k n:ℕ) (part:ℕ → ℕ) (i:ℕ):ℕ :=
  Nat.rec 0 (fun b u => u+
    g.cost z (fun w q => if part w.a%n=i then
      g.cost z F (z.h+1-k) (32^(k+1)) w q else 0) k 32 (start b) (root b)) (limit z)
def collectN (n:ℕ) (S:ℕ → ℕ):ℕ:=Nat.rec 0 (fun i a => a+S i) n
lemma splitSum {g:Machine} {z:Scheme} (F:Quad → ℕ → ℕ) {k n:ℕ} (part:ℕ → ℕ) (S:ℕ → ℕ)
    (hk:k≤z.h+1) (hn:0<n)
    (h:∀ i:ℕ,i<n → g.piece z F k n part i=S i) :
    g.pool z F=collectN n S:=by
  let f (i):=fun w:Quad => fun q =>
    if part w.a%n=i then g.cost z F (z.h+1-k) (32^(k+1)) w q else 0
  have e (l:ℕ) (hl:l≤k) (w q) :
      ∑ i∈range n,g.cost z (f i) l (32^(k+1-l)) w q =
        g.cost z F (z.h+1-k+l) (32^(k+1-l)) w q:=by
    induction l generalizing w q with
    | zero =>
      change ∑ i∈range n,f i w q=_
      simp [f,Nat.mod_lt _ hn]
    | succ l ih =>
      rw [← Nat.add_assoc]
      simp only [costS]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      have u:=ih (by omega) (w.push z (32^(k+1-(l+1))) (g.arc q i%32)) (g.arc q i/32)
      rw [show k+1-l=k+1-(l+1)+1 by omega,pow_succ] at u
      exact u
  rw [poolS,collectN,rsum,←sum_congr rfl (fun i hi => h i (mem_range.mp hi))]
  unfold piece
  simp only [rsum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simpa only [show k+1-k=1 by omega,pow_one,Nat.sub_add_cancel hk] using (e k le_rfl (start i) (root i)).symm
end Machine
namespace EvenNet
def G:Machine:=⟨fun k => if k<1024 then if k<512 then if k<256 then if k<128 then if k<64 then 0x8621088209040908020fac1ed03c307640e881c5837a06d40d841a9034906820cc8191031906140bcc17102d905860ae41518299051409cc134826104a408ec115021303f607a80e981c2036406880c5818102f205c40b4816102b205440a48141027204c408d810301d60314055808500d601140158005 else 0xfd41f843ec87ca0f741ec43cd87830ee41d883a9073b0e541c8438906fb0de21ba436d06ca0d741a8c34906890cf419c432d864a0c66188830906090c0217e42f505e10ba417082d585a10b3216282bd05710ac415642a5053a0a46142c27d04e309a412ec25504a109321228239846208b21144224843a else if k<192 then 0x16d42d845a90b4216722ca858d0b1115f62bc45748ae115962ae85518a92151229e85388a6214b229285208a391454288450c8a11140427c84f109d2137626a84cd0991130425c84b1094b128224ac49089191222242447988db1194230445908a91134220c435885a109420e841888291034202840087f9 else 0x1df43ba87698ec21d643a8874c8e911d0439e47350e5a1ca2392471d0e311c3638287008df21bc437486dd8daa1b3436446c48d7a1ad435686a50d411a6434886890d0919f433a86708cd919a233086590ca2193232446410c7218c431486210c391854308460c8c0a17f42f8c5e90bbb17462e485c10b79 else if k<384 then if k<320 then 0x25744aa894d128a24f449c492d924a246648a490d120a240247e48f511da239446e88d1918b22f445c48b11152229244cc88d910a21f443a887090d2219242e8855109a210641c882d904a207440c4811101920143fe87f50fe11fb23f447e10fb91f463e487c48f731ec43d647a88f421e643c6c7888f09 else 0x2c565884b0c960a2bf457a8aed15ca2b7456c4ad4959a2b1455e8ab515612a9654e8a9515212a245424a8094f929c65348a5d94a329325244a44948128f251c4a311452288450c8a11141228044fc89f113d227924ecc9d1139227044dc89b1135926a24d0899c933126524c6898512fa25d44b8496c92ca else if k<448 then 0x330265e4cb5195a329464e8c95192132326428c7998e231b26344c6118b93154624cc41187930d46168c289842307260c4c11181930226024c0097f22fd25f4cbe117b92f545e4cbc4977a2ee25d88ba917422e645c6cb8516fa2de25ba4b6d16d12d845ae4b5896a22d245a08b3c966a2cc25964b289642 else 0x39547268e489c89390271c8e349c5a388670e4e189c2238247008df59bda37946f04ddc9baa37426e48dbd9b7136d26d84dac9b5136926d04d9c9b2a36426c48d811af235d26b84d659aba35546a84d4c9a8334f269c4d311a5234926904d1c9a2a34426848d0499fa33e26788ce599c1336466a4cc99989 else if k<768 then if k<640 then if k<576 then 0x3ff47fa8fed1fc33f647e88fcc9f8a3ef47da8fad1f513e927d04f991f293e347c28f7d1ef13dd27b68f651ec13d647a88f491e823cf279c4f311e523c8478c8f149e213c247808ef91ddb3b947704ed91da93b427664ec51d7a3ad47568ea89d493a7474c4e949d1a3a227408e791ce939b47344e649cba else 0x46b28d2919d232a46428c6518522fa45e28b6d16522ba45628a8914ca291451289e9135225a44a289091192229443488290fd21ea43b487290e0a1b2434486490c1217942d485850a5a141427284a908d2111420483e5078a0e241b28345064a0ba41628289049208940f4818d0292042407280a900d200a else if k<704 then 0x4d629a8934926894d0299e5335265a4ca2990931ca6314c44984930125f94be297a52ed25ca4b74968d2c925824af295c52b125524a7694a9290a5124a0493c927124d94994930525924a249329245241246b48c2914922124394854906920523fa47e28f6d1e1a3b947548e691c8a38947028dc91b4a361 else 0x5392a6e94d1a9925304a5c94ada94a5274a4c5494a91a5222a425480a8f251d2a38546ca8ca5182a2c9454a8a15132a245441287950d4a185429283b5062a0a540d280a50029fc93f127d94fa29f253e0a7b94f629e893c927824ee49da53ad274a4e829cc939127194e149c0537ca6ea4db49b45364a6ba else if k<896 then if k<832 then 0x5a04b3c96712cd959a2b32565d2cb15952b28564cac915904b1c96312c525884b0e56152c215832b0295fd2bf157c4af655e8abc25756ae695c8ab8256e4ada55ad2b4a5674acc55912b195614ac055792ae255a4ab25559aaa25516a9cd534aa5a5494a9055192a295442a865508aa0953f4a7c54f129d2 else 0x6094c10581cb02a6042c049804affa5fd4bf4d7e12fb95f62bea57cd2f8a5ef4bdc57b4af615eb2bd297a0af325e44bc497812ef95dd4bb697652ec15d72bac57512e995d14b9e9738ae625ca4b925720ae325c44b8657052dfa5bd4b7856e92dc95b82b6ad6d0ad925b12b5cd6b12d4b5a74b4a968d2d11 else if k<960 then 0x6744ce659c8b38266f2cda99b0b3526692cd0599933226616cc0597932e265a4cb25960b2b96562ca6d945327364d2c98592932496474c8a990d32116404c7c98f131d26384c6ad8d0b1996322c6098bcb16362a4c52589d312a6234c40d87930e961c2c34986130b26152c28584cb0916104c1c98313059 else 0x6dd4db85b6936c26d64daa5b4d368a6d02d9c9b3136596ca2d925b1d36316c52d869b08b6026bf2d7a9af0b5d96b94d6e9ad535936af6d5a9aad35516a84d4e5a95351a6a22d409a7934e269a4d325a60b4b26944d249a44b48168e4d1a5a2d34516884d0e5a1534216824d0099f933e267a4cf259dd33b1 else if k<1536 then if k<1280 then if k<1152 then if k<1088 then 0x7436e829cfd39ea73c2e749ce139b97354e669cc8b98272f2e5a9cad39517292e4e9c95391a7214e405c7938e971b4e345c64b8ba7146e265c48b88270f2e1a9c30b8527076e08dc0938096ff4dfc5bf137d26f92dee9bd8b7a26f32de45bc137796ee2dda5bad374a6e74dcc5b94b7216e24dc25b80b6f9 else 0x7ac4f549ea13d327a52f469e853cfa79e2f389e693cc97982f2e5e553c9a7922f209e393c6278b2f129e1d3c317844f065e08bc0277f2ef8ddecbbd17784eee5dd53ba17724ee09db93b6976b4ed29da0bb327652ec85d893b0975f4ebc5d713ad975a2eb25d5d3aaa7542ea49d413a7274b6e945d213a32 else if k<1216 then 0x8143024a041407980c7014a02140328045002e000bff27fc4ff65fe8bfbb7f54fe4dfc4bf7a7ed4fd85facbf517e84fcc9f94bf1a7e22fc25f80bef97dd4fb85f693ec27d72fac5f513e997d22fa25f40be727cb6f945f213e397c54f869f053e017bf2f7c5ef4bdd37b92f705ed93da97b34f645ec13d72 else 0x87130e061bcc36a86b50d461a4c34186730caa190c31286050be6178c2e285b30b46164c2c185730aaa149c289850309e6135425a84a3092611d42318453086a10541fa83d5076a0e8c1c9837506c60d4c19a832306260bd416a82b5052a0a0c13282530486089410981f503c6074c0e181a5030a05cc0aa else if k<1408 then if k<1344 then 0x8d0519ca33146528c9318ea318c6298c431866308c6028bf317c62f145d28b9317062d945a28b3316462c4c5818af315aa2b0c5598aa315262a0c5328a531486289450289e5138a26cc4ca898312e625544a18925122623d446a88b5112a220c4328853106a20543fa87d50f6a1e543c187730eaa1d0c392 else 0x93a5270a4d949a29325260a4b9495b929524ea49549219225242647d48ea91a7230a45948a99135222a43d487190c5214a41dc8319053206a40547fa8fe31fa63f0c7d28f931f063dcc7b18f531e863ccc78a8ef51dc63b4c7538e851cca391470b8e031be6378c6e98dc31b4a36146b98d631aa634d4691 else if k<1472 then 0x99f733aa66d4cca998332ca6514c999915320663ccc6a98c3314a624cc3a9863308a60ccc0a98032fca5f14bd997a32f265e0cbb297452e2e5c0cb7296d32d6a5a54b3a96552c865894b0295e52ba6570cad995a32b2655d4aaa95432a66541ca7294d3298652cca4a948328ca5114a199423280a4f949e2 else 0xa10541e6835505aa0a3412681d502aa04340668054ff39fc53f4a7e14fb29f533e6a7c54f7a9ec73d2e79d4f319e453c66788cf029de53ba6770ced29d853aca754ce9a9d1539ea7354e619ca53926719ce229c3338467014df29bc5372e6dd4daa9b43364a6c4cd7a9ad5356a6a54d419a7334c66914d12 else if k<1792 then if k<1664 then if k<1600 then 0xa825500a9fcd3eaa7b54f2a9dd53aaa7354e2a9bd5371a6c54d669a8d342a6734cc6991530ba6034bca97152d2a5934b0695952a2a5334a469415279a4d5496a928d242a47348aa90d520aa3f547aa8e9d1c2a36546a68cd518aa2f545aa8b0d159a2a344ee895511aa21543ea87550d3a18542ca8515092 else 0xaec55d4aba4d73aae555c6ab8556faade35ba6b70d6d9ada35b26b5d56aaad355a46b44d67aacd5596ab25563aac555886b095602abe5578aaecd5caab7556aaacd5591ab1355eaab55561aab3552aaa0d532aa45544aa8154f9a9d5536aa6554baa963528aa4cd48aa8f551aaa2d544aa87550c6a14d421 else if k<1728 then 0xb5256a26d3d5a71b4b7692ad1d5a2ab4356846d04d9f3b3d36786ce959c2b37366aacd0d992b30565cacb15959b2a36526c9d5931b2536486c895909b20363e6c7558dab1a3630ac5958a9b143624ac44d87ab0d5616ac28d842b065608ac0cd80aaff55faabf0d7d2af855ecabd15799af235e0abbcd771 else 0xbbf377c6ef4dddabba3770aed95da9bb437666ec55d7abae3758aea95d42ba65748ae895d09b9f573aae6d5ccab97572aae4d5c91b90571aee2d5c4ab87570aae0d5c0ab8036fe6df55bdab7956f06dd95ba2b7256e26dbd5b6ab6b56d2ada0db32b6456c66d855afab5e36ba6d70dad2b5936aead58daa2 else if k<1920 then if k<1856 then 0xc18582cb0516092c113820703ce071c0c5814b0216039c063808b00ce011c0138006ffcdfeabfc37f66fe8dfc2bf737ec6fd4dfa1bf257e26fbd5f71bed37d86facdf4abe837ce6f955f1abe237c0af795ee2bdb37b2af5d5eb1bd537a86f4cde91bd0579e6f38de62bcb3792af1d5e31bc53786af08de02 else 0xc7938f071d963a9c7358e471c16379c6e38d8b1a96349c6758cc7194e31ac6238c0b17ce2f1c5c58b4b164e2c1c5658a8b14ce28ac50389e7138e269c4c3894b1216239c463888b10ce211c41388070f961e2c3a5870b0dce1b1c345864b0c16172c2d385870a9613bc255846b08560fac1e383a706d60d1 else if k<1984 then 0xcd539a6b3456681ccf399c7334e661ccb39947324e641cc7398c7314e621cc33982b2fd65eacbc3974b2e4e5bacb6396a72cd658acb0395e72b8e562cab3952b29d652aca35940f27ce4eac9b59347264e4c1c96592a7250e499c91591eb235645ac89591072196429c843906720563fac7e38fa71f0e3d2 else 0x6721ce339c47384e701cdf39bc7374e6e1cda59b2735d66b1,
fun k => if k<1664 then if k<832 then if k<384 then if k<192 then if k<64 then 0x561029281400099904e70250411b8090503ee020140f14074002eb01b240e04024402020141009880484022200f1007080344018200b10867c43110122041f820a20244083f04144040816380b0a059342cd40180083f0414403880878042a0223411540180035f01a4402880878042a0223411540100035f01a4401880638030a019340cd40080 else if k<128 then 0xc0c86138194217ca05f005d502f1417000b6685a000d2215c40aac856381942150a05f005370100a14800a04851082782138009a704c0425a00926094004934240011d608a484608222c10c90846817e4201c0fc107c802dd01e940f00076203a341c80099904e7038041bb80d8406a68340019ac0c4906410303417800b5805c682c000bac0a89 else 0x130109770120a2580128c895384994248004cc89138480223dc11c2050b8468222d0118308a08449a220010e00863442802116106488150411420000fca07f283e801ed90f8702dd01e941e800f250398010a81e0a0ee0076383a821d000e6e04934390011d60e048710837381bc50da106c0435941a8e0d2086800339419800c848650831801891 else if k<256 then 0x19c00cc24668432dc19400c938640231d004130c600306c31490641026d86192310218468c1005fb2300e17aa0be285da82f0a17400b9345c002dc016c68b5005a2c2cc90e210b210589a2c0d15e00ae2856802b161564847e4551c2a4109350a8005380299614a48a434513028cd0f500a1585012087813e689e004e9427000a1709b044d202642 else if k<320 then 0x968101187fb8400519348fe0813323f4e1f808c2a87d803e961f248f8347b943d801ea50f40079303ccd144c0f13478003bcd043c0ee3476803b011d680ea08748039d91d0703f042ea8398a1ca00e434718038841c250e0006f88378a1110081e06e9a37001b4c8db381942364a05f00d8286b801d8e1ac08d5006a3834891a610d024688433dc else 0x2700136609b9a4d400a049340899304ccd0b901315898120fe225e712e04969a4b00256092940950c4a0224ee0241492924982248e1233491004819242711f285da8478a23a011c048d80469c168b11924388446110142116648b9c0ca122a71140489804449224111000873843c521a110b388502424021001073483004145208110304325c4081 else if k<576 then if k<448 then 0x2da516c00b5945a801e4c16934b4301fed0fb01673834825990041316508b20058992c6716128b00057d12bc215c24ae8456c02b4f05790acac56092ae715604aa80142e2a8088b40a98c54822a21150002ea82f8a29e514e00a69a5300296014a24a49a520028eb14624a29a0e40288694300a11a5040280493f349f004f40278713b289d004e4a else if k<512 then 0x34601a258d092680033e219e34ce9a6700336519964cd1c660116d519700cb002ef832a699400c99c6481322019010c79a638031a518c00516862ca314018910c40861cd271018634c28060d9308703f04c1146040300517f00beb85f852f8117b04bc925e822f0017758bb12366d2ea017404b9a0192e2e4097100b832316e065096f387e025b80 else 0x3a681d170e90a1aa93a011ce64e79c175439a502664e61c72c10b0a1ca28e480720a38e01c610e294710038669c200e09a4c9838069bf0098ac6f4937c11bc342d004bce376092d34dd006e4136e81b818db04494936a112334da006c9436650bb50d8946c0035e68b8005a2c6b890e211ad28d600142e35609aa40d4326a4e34e51a628d280690d else if k<704 then if k<640 then 0x293520100a25480003fe50e000ff0820781ba69fd00fdb07f0d3f469f900fb927e0224669f6005372484e3ea51f400f99277e23e409f100f83832693de11ed64f71c09993d870c2a8f5807a813d201e724f40479593cc71e428f180788a3c201e038ef821da93bc11dd00ee2c15a906411db34ed0009993b271d804eba030aa3ac01d5347b407501 else 0x468005de1199a73b64644a313518008bdc2a72a2e0916808b0a4560145a915008a4a45002272913008950446ca24391102600a442017925100487c043cb21d250e1a86c14348047e50c9c2a414305034810b3085cd1e00214610a9a84c04240a1141080483c041c520d102ef0830d416b20a24a7da82404106a0701033854e54084a0509013280ce else if k<768 then 0x4c651eb013122985922e703285301c45014be025e5855922d394ba725c052da02daa4b40259012c1a95c024b72560491d495404a6ca54389968948a4a20250292780939149a224c3925809249494124801239240a248c024579222215c4484ca4339209c77a1480006a391f828f9047a123c00136c8ec90b1c23a351c808e0446e6a3634ce008d4a else 0x5261291000d7c9364520b28f241904768051c728d054600a2d918b7032854502a2405100286254384251950a7283514214a08a5020280293f809f844fa527c353d809e9838069bf00969a9e404f01277713a929d824e8012065399c2d1635c4a7208222c3e494e26a702937809b8a4da026c0494a09ac64d4126924919a9a004ce0a660132b89902 else if k<1216 then if k<1024 then if k<896 then 0x26da2c9296400b1cd27102c6356280b10158682c2396082b00057ca2bf295e28af4a57602ba015c92ae0156e82b6095a80ad0256602b2395882ac0055cc2af35569aab00556e08c955502aa40306caa8381f82a9ca54c02a5295200a8c02f508a2d15114a840540529f114f1a0d0053a6a9c014d82a6865321298394b82a58052a4890894a00a489 else if k<960 then 0x5fa72fc042aec36e90641064b97d82be905f272f8057ba0bd805ea02f4297980bc585e46af0343ec0bbd65dc4aed117602badc2552aea097480b9d95d072e6286f5ab9403ff6ae4017192324e5c40ae1417000b7cd5bc02dd24ae84b71e5b622da016c82b6105ae71cb056b00b54d5a802d35969126f825a202d0096794b3805984acd096528b2ca else 0x539032a299480b2b86506821e1939a3b4064a4b2609921c2401646032244050845996427320388a02c7c9224131e018e82c70263671f8858d00c64d6300317358b00c54a0fa031409898017ed6240310258884c3c004db30e24611ac340618526d01859cc281612830801839ac180608c30535819a8c00604e153958084c00145852ff017f144fa0 else if k<1088 then 0x27102c635a9004be96a2135028d600d3d069acb4e38d314d300696e10f15a51c9ca1692034829a380d180579c34534d840d10168601c0a8dfc0d08a4f3034105a02074a667e133e019e9272e26780208a99d88ce596747338019b9acd8066ab334250040ccd61404936609b9acc80662689c81981481e011a0b2f40460ccb5965c72ada99600caca else if k<1152 then 0x7060382405168e04a5420021507754e0006fe029d35bf00df566f84b7b05bd04de456ee4b7809bb00dd496e8024ef82bc8dcd66e44b7139b802dbc06dc828229b680db0d6d6036a353d30700d6d2036859b3924b4d6cc0365045b1ad9006c60b6209b080d8166be4b5e34ba80d74a6b8035b11ad1ad6406b049be09ab80d5546ac5136d1aa14d4cd else 0x76a03b404124cecce7640923a9d880ec0d75e03ae506ed4eb40756a3ac29d51c8fc175213a801d3ac79a91276ba6002c70e94d74803a225d184e840740b39f25cf2215c473aca4339ce1ce6c1734039929cc00e5c472c6b9501ca1ce4c1724039101c82ce3c90b1c38e35c680abcd17fb38c25c59ae280712e05025c404287970e738629c280e10a else if k<1408 then if k<1280 then 0x28953ea01f494fa007ce53e639f280f9017c601d171f112a1c27c253e001ef9a63207ba4bde09ee002d8d7b603b7d9ed12f6427b0e10195eb9276227ac03d465ea9cf4c17a403d129e800f3ca79c03cd39e600f2cd79403c909e438406578c4bc709e2b8f10078603c125e1045b4a78003bf29deb0ef8d7786bbb35dd1aee4076ecbb8385b54ed80 else if k<1344 then 0x82c0c15360a1b04c01bb51fd8209007976822499964cd1d040116d540f0207148a0081a5039820632890e4440c0b2a050016ea8120408020381019680a4c0436018300901997401060038ffc27fc23fd28e140ff0d7f66bfa01fc80fe017ee33f6086c94c4a07ea03f325fa04fc807e253f001f7b0b26d591012e05f700fb564144bec350380fac4 else 0x2ea044406219c3f018840441262032e3ee0b0a43f2a1f010f4a35801ab061e326a4e876b1a1261d010e4a385043835fd00b4f986e7436021a330d4e86652ddba19030c401984c300a17310bcd85a6ac882160028988566c2a0214ad0a0926cc4273613010956848483f8a118108968424c2038548307c083c541d020e0106c18340419060c0d05ce else if k<1536 then if k<1472 then 0x8994c6e2a36811b018d6826b1934011a8d169cc693a340319c08ccb273a6329a2ef88c86c63013add18814f5a4612a300117ca8bc0026d8e653174a8b8045b2a2d1aa8608b26b80822b9316028ac0455122a02baf08a63452022883140089ee44e0a26b840055bf51d60225b3130e5cfb44a25d85512408900c4740950cec6088c14455921d2152d else 0x9406c9f5a4f12163893a6c9c019cec8289936049a724c84809993074972a4b01254a40004942a49812481922028b66481d23c091ce1d21646132342916548a0244949fc091000ae291a01219890e6c8536420120dc9041481064012a4c28fe047e7926c91f4e8f80c7b023c931e828f05477023b051d5c8e64c740a3932f54e8e2047060e6db1bd6 else if k<1600 then 0x99852078103602306994cccb385ea921ea176a4c92a640131c998c04c579471d31019860047e6611c2a41982529c826000851897e6cbe70100b2f0997a1026665d9d2e8197254b8025b852d8e24754b5025a1b2cc09646cb1007f432c0295e04ae24611b2b40958526d01d1132ac295404a92a540129c094ce4a42652845b009466ca20250881778 else 0x3786cfc00c05b3ec09f454f9027c013dc933114f6027aacdc899e80cf342791d3c419e00cef3a77033b409d874eb0675213a409d06ce700e1d539809c8cce538df4338ca9c454e1027032562e9be502f826f3937409b814db7023f3368e1520cd8626c9a08789ae68ed026b39354064874ba066a008a6d9a604d2585013344d9a004cf7266933382 else if k<2496 then if k<2048 then if k<1856 then if k<1728 then 0xa5225283693813122a4c03a05a9293490ea460d2236908147d4a40551e0010a935ea700037d5a8e92ddc9a38151b01b89d4681a326d185a8b9338ada2c0515028a133ae2a266d12003cda8aa0307b51126880143c1a1c808c195769434aa18550b0285054240a10b176246cdb41ce1520d0602829d4101a060502368081400d9fe6cfe0111ed3f49 else if k<1792 then 0xab072d5aaab3355ce5bb755506aa0154cd5910552085b555440aa0031108306d53c9a9c854d0aa60024eda96054a36a480c0cda90054716a3055141a88554300a2d55080a826d4034ce014fc451d4d3e0a9e9c0ca1a787293869d814e8da7205382a9b814d84a6a68ad829a148260a6605322698814c16a5e4d2e3696a14b0aa56012a969532ba0e else 0x1f24c4741358d5d5cae851eb01475324a2ae675723943c35c4da72020586b82151e6ade12aed106555b8a413014102b6835b1020233d7bab5821f940fe53a2bab5035a40ad0e10016b384764e3b00cad82b339594947f105851d2d5590045ee5630ab11d2961ac205605921d2152dabe6d5e002ea9282aaba005852ae1556c0947555a02ac88b4f9 else if k<1920 then 0xb36027ad2cd14da60b32159802cb9272e2b2c039ca6ca856500b26b592263e9d6441b20758f06c7016349727158c2ac58057847f7558a02c4896200b0ea3562ac315614d7e1058400c39b60c0b04097e9ac08537ed62401c829fd40714ab00c48736bfb82325afc54d38111b35f4e4440d7c02bd922a62af4802098136d5e09af214b9b6bb815d96 else if k<1984 then 0x6f015bf02df122ed4b7a51b002de036ed0b7475b906dc016dcd2d502e40040a96d8a65bb38c25c59b6d40b686828826972e1ceb66538502d9016c4d6fc037d5ad812ddc9b5e15ae02d69b4480a006dac02d5816a89a1c85a92ad40169d004935a616d2acd7c96bc6ba602d2156280b465117381943688e4e50da102d01b67c03712d9e06ce9d6701 else 0xbcccc3539af5579402bb0de402f13178cdbc2013662f01a60f6bbe483f8aef010896bba4ddc36698176c0bb415d90264957600bae68b802eb01754933115d43ae9817491ba20dd070100b73c2b9c74ba06e6957300b9605ca36e49b04c05c40dc80ae3807b29740b5c6242c71274db8a05c42ae19509a026908eea9c000a78db8405c135bf017009 else if k<2240 then if k<2112 then 0xc18013f370581828e2140e0907042181cec0c0e05358a95810ac0606020226b80999c0272dfa986c1800d8db03d1b47b417fc95cfb5fe26fe8314c6bf84a56892ac17ed6bf44df902fc1b7dcabec55f502fa1cbf01be615f23483017c414316df000249b7bc0bdc4ded64741c0fc11cc50e502f612de02bd655ea00e45ad720bd0cde938df4379c0 else if k<2176 then 0x2a72e373b1b038d4dc68063267199d8c40c600310bb17838b800c0cc903b16838b0061510932af28122caa93062b0b15018a40c504e27351800c09cc4c52ff0312948a80c48760c8311958880c427620030f81878ec3a0348285c402ef8c386e1b030d038640c3006173943c385903a536150b0a1384cdc240611430804514dc1e060e350041834d else 0xcc8066327311b42e0cc2e08c97300597c1cbc52a4032e934122cb8065b18affd9681cb20658372b813382cac765502d7c39500ca44e530b28b99400c9e4ca50a3831280dc9c6e4d024b94cda0c980e4b70e90b9282c9206482b0dc191c9c8c76450722019089c8616412b20018fca1c0063e2b1e818f02c764bb28b1d00ab984666e393518018e1c else if k<2368 then if k<2304 then 0x1192e88074381a180af04d790b4281a100d06f2878741035c1041956812904c0f5eed000bc0833f80af38cfc69b0833e924d02cf8541d021730ca0d043c67b3476819e80cf20e78033b819d84cea6e74006ed59cc0ce416710338009859cde711407373c040470d6e6d03361d9ac1cd4cb8cb9c5419a4ea390e680333939980231f111b8fb939942 else 0x1606d37834f200926d3a6bce818813a702d36730a071ad441a0d344afc8b4c957c20d3068e5834bac3a2907f169636f540d2dc7ef2b5336c180d442d2acb8cba8edda50ea390e932972c020781ba6e7380fb9305a2d245512803c94a9cad22018b28c501a40a665068f37471ba340d186b298023ada2c9153168a018b00668e3300cc9b66441a25c else if k<2432 then 0xd864b0a8b6112eca2d8206c02b5f89af9cd7a4a9309482daf09169cebb393943ae80d727276875c009f2a31806b6675b9dad4a6d3034229b341ad02d666aa183591ae020d624a978b580121cdd5e0206735705038a9a70224391103ab40d5800475b55922a62d544cba8b5481aa00035f6a72b5301a95cd464ea40b51334beed4201dbab5015a7c0 else 0xdc46df003709b7bc0bdacee0381f837b09dbe15eb2b6f01b740b27cedc3aaa83b6d85976d86b564413349db415cd2b6c81b602dae4ed629ce1db541da84ca5082c71b4cdda404cad905129d49da216d028e141b3ca5a7cece3b6694b520d9806cb661a9c55a296a06ca6421ddb2425be6cad036403b1c994a14a037631b9340c8a085f2b6281b100 else if k<2880 then if k<2688 then if k<2560 then 0xe0076ff077f302fad3267688060595bf400a85312837e01be89df616f940104dbe16dee4826db7a93bd820b1c6f437798185cede40e16423c5b8480aff86f1037814826074576ef077721bb40dd876a48775928fe274b53a4837505ba4e6230b07aaa4c04c984a56ee83527c1b9c08cdc9213b73002d16dca4a5c8b7232e1cebea06e3290bd43c20 else if k<2624 then 0xe327718281a41c5d87036d1e838b12a5e26ef76df878a81a76a5cb0081e38a1a17cabca002667899dc481e2201e428ccb2668ee200f0f2a69c1402ae1c022366be9c608ae1a04f5e50edc09b6af04ef60a5cdbc30084f542683859c0fc1e14cc21bb849234c2e10170729fd404c5637a4f0673828448eae0807036421ddc08261c48c23780806659 else 0x9bf6ed0b673413936e7c4ce2b79e8105ce3f10f3c358c006659e7670b6ab9d0064cee720f38025e5dcdc1af48736039a9bcd00e665426836de8ca2a042a7322b9881c76de606f2f0397146c00e5a4f228a0b9dcb023dbb72b27951c7a21e52172803939dc981e4a0641b79201c8cee440f2103901dc7c1e3c027ad38e95c70ae36071a35c1c0df79 else if k<2752 then 0xeac4f570baa9cec81c7d6f54347040376a31803a75a08938cb6ea64f5203a889d41439a574f2a9581804ee03074e3b7dc3d340e98574b03a51b34c09a4b74926801a0e409a005d5278845d20e9740dcd2b9a40e04aa3c0718b62edadf80e8e0746276885d149e45174465c39d0bb4e865427aba100caed83f074127a005cfc02b84c328a706d0d69 else if k<2816 then 0x21517663701c1a74d4a4525103b29493c042a6a13034b1bb7a0707009db65954b9203ee4e91005df1190d4eb7764044193d8d64874e07387e025a340fe54a0aaae81570aab60762016e62b76eec2076002179bd7cd59102bce15edb9f6e3560f5e37ae802139eb874b2abad804a508a6375a664f5d93aaeb20695d8d4d269605aa6e9183ac14b380 else 0x7036aa18255c3640eef24f7a0bbc15b4a0e0804b2347041ddc0abf510683bb13bec2bdbb6f727ba9bb7a0b6a0669a7ba01dccd45502a68288939870ee4550b019053dc40ee05159e61a9c2898e676c2038ccedc0290abb76f27b703be7c04ccf6d3894a1be3993d759358ac1391a9ed8176b00136dda89ed2ca4339209ca4e1ed005e665219dd9c9 else if k<3072 then if k<2944 then 0x1ed078e2b6f0178cdbc20183daef93e34255da487abc6126622f1674ba076c80700d6d2028ea7c5045c3618a4d723bbe03e242f106d3903c3a054c60df35e263c31bbfb490f578527c21de0c09af50ed83c1137a36e7c4f3d0062920c82f02880a12db9afb567184b88085a73e00ee440f7f34d840da39efc777d2b8d81232eef80c8ec3bd85c5d8 else if k<3008 then 0xaa20127c3ce80656a329040f83ce130422f36503480100a1a621cb00e8a41fc4244e1200f9a03cc94dfa00ff687d83cc127e02e86518a03b9d40e60f2e533281541c11d69b54f96358b01e559851779438e583cc0d4f20345a8d801e4c94e410ffc3c92c3e49f22c8db3819421d8ef200f8f383482ab989406ef4377981a9eda720204ba4142f630 else 0x8d34fb362179bec82f62740eb6fb5bec0043270a803d79beb80f5a727285b2416f6d36106b739b4c0d9a0f5817ab24e5c522a0f5477a93a52c364d6487484b43d412e4e293b55c583d39c55815820fa6515f94af4a576025a034e0417edf4a05ea83d21ddea1f4687a227d09a2bc05244fa034e241e7cd38f02798037610acd854079e012e9c9701 else if k<3200 then if k<3136 then 0x9c8cd5838ae5d55419784fc80a9155cd20f03f09773e3934122f8c76ff07e29b3220f884ef60b7981f0c11934fc20b4bf3b80e07e0ed3376901adb66ce4fc1253905f010201310288eb41ef89f7e10e6b7de9bef00f764a870bdd1584a0aaccc35392e03ee404a4524f03dc157be0428c21536f65d6be1dbd056a8bdb13edc2f6a01cc39b681ed02 else 0x7e087fb7df126b4a35d72728768c3236139949cb89bf4028987036a9c0261522a629751327378053bfe2deb76f687acc0181918b7755a5a640a2f618a4954890b6885ea07e0f43b410f135cd551483f8997a0cb00333b19aa413335e2e67a4d9a29b4c02325a72020981f540f5eef98c8abb89b69f2ca1a70fca03e4a00826e6803de09ed80f689 else if k<3264 then 0xf007381b550c0a629bbf703f06eadc11d69854a033880cac9cd1da068bb85482c66a3e64915394872a3ee5270ba5aab2019ecd1da00b4592ed215761b74858502cd4018073712d359691209b63b34c3204804d15ee168b469a4beb822d017c5047e50c9c09b6dea48dd346e002d16dca4ded67701ce1ada3fc520b68e42378adde0ee5252e45b80e else 0xd2f0d4816f0b771557bc0ea64a5d392b023a29145a42ba8c2802d1635c4987a8cbc066a9e211578bb7b43c320e334edf09a29a1d62303057da510c166adad883d081e0dcc3605f00859a803002d39⟩
def badCode (x:Nat):Nat :=
  let j:=x%845
  let i:=(x+((fun k => if k<448 then if k<192 then if k<64 then 0x30401006000040800020040a0100800100700028001a0280800020300824000000004000180400000000006630180008060201400000d0c81001000001808028041a00040000200 else if k<128 then 0x100002130b9040605058002c030000802010381c1c000000c0200030040408000000000030280e013d81c30000e004141203800020202008082901824961003008000f018200c02 else 0x4020400800000c0600c22070009800080000000060083870000580c0002000003010008480201000000e030901400010001016080d0240c00018042c010402c04000000c0201 else if k<320 then if k<256 then 0x681400000000002010202418040000800000000000040282c0405038040015038044a020100000000000800001c8104027010040000280041801178003c2c130080201030101200 else 0x781c0008020080001000002c001681816000000002000104c0217118000401018000400090840c07030081c05000001c000300004370280002040d02c18070008c000f078480601 else if k<384 then 0xb000000a000080000060240600020180c0b0100c044b0280412260a97008160080c0a0601000a800008281801008ec120002084020200000000016808040703048102f000006000 else 0xf4360506008000211804001a0000412000280010070002c0024148000801130000400038180000018041c00008200800040001c000002c3212030008a130000834241f8000000 else if k<640 then if k<512 then 0x12010025501168000006874080f011180616040080c07108801c030500082050500014000000000000000c24160f0401200008740008008040a06098082200498040a010c01c1614 else if k<576 then 0x1a8008c001a800180003820000a4312c0a0a0005c1a00010000214128181001009380034028000401370a01c850003c06011f8240201000201401001c03e0109800100b0104c0e00 else 0x484c161a008c4184c1282008000602854010004400000082534001981008000103800081c0541c09020000e000681c0a020300c3a171a00006070505c1e11000142274208000200 else if k<768 then if k<704 then 0x600c000c00a6c02082d80000050000006202380c16000a095d20500014008304804000029808000e1682c18090c8f802820081002031c84036180003c000013028000a0a80c0e04 else 0x25800500000828a6000b0002c00000040552149dc840006864000672800020001000040401000006b1f000aa480180000000307406170002004050c03c000a00188743b0a8500a0c else if k<832 then 0x240240007768180c06060100a54018c090000780caa000881c2c0e3104518380b8204a1a06058160200008d8000002800090b0200a9f1a80c0030008b80a0a018081a000682c0000 else 0x604e1a014905a350000002) j >>> (9*(j%64)))%512)%2513
  ((fun k => if k<1280 then if k<640 then if k<320 then if k<128 then if k<64 then 0x341807a9804058100580461002200020d85209803a101004800000520500000054050020d8160d84005800000e205006040624d8d0098b4cd802458000000405802090d409804058000008008802898022d804a180415890048816580405804ec000000660880000007c18020c8a4658000000000002818100480465806c8003258846d8c0088020c826080020d803258028500605802818b00c802ec0d4098 else 0x4c58060400349810058000000000002e50000000341802418b005812058000000000000000020d80000020048028d0b409804058020d817418b005812080020d002a5802458c005807c58020d002090160580405004a00000008405806050840d8c0098b204006818020984205004058236580501026080022d805018120980585880098200480000000000020980208000000c60d800000744d80405862098 else if k<192 then 0x200580405806048418e8066580405804418a4298b205812088860800415800000000002609800000a40580605802098020980000000000048c0022c83008800000000000464802118000005004800000044080000000000000000405810098022d81205000000024180210823ae80640022050e00984005016058020d804a180000005a083421802098960d00405806600020d00405800000020d80000036040 else if k<256 then 0x2458e005802088038580404010088034d00641892098024c80405804810060900405802418038980241804418460800405802098000000405806048900a8048d805c088409800000046085321800000040580000003c080000000000020900580804c5860098020d84604841c58040580209807a28060500211862050542981008810098020c870040060980405804058300980209803c1072040c0ed840048 else 0x4400036c012040d0098020d87005820050000000208800000000001604803ce8740580245802698120400405890098a009803858e2058064005004830098c409804408c2050044d8100c000000e40981009006c9803c582005803c58b4058028c004c18c60a8c0098028d8e2050020d80265803458020d807a18060500605003658c00580605803058026d04765803a18060500284006058e6068020d806040 else if k<448 then if k<384 then 0x20c8176181008832050d40d806cd87009804140034080441804058022d8e00d8e005802cc802458a60c01004802100260d8760580325805258050d8028d80405807228c00a010040500580368847c1811a58020c0340980405800000060407605804140100580211807410020d81608003a5810098e00580561807a98260404009802090054184769804c58c00a803ce804218020d806618840d800000020d8 else 0x3858040580725806a28022d8c00605008012088c608017698d00987604007a1806040d205810098c0058066581205804418c44d806098022182009803218020d804140020d80209807a1802e981205810058100d0020d80211804800d20d802098b00580605804c1003c101005812090500803608080050d2098020d8034580404802090d40d806c004009804458300980405804c08b009803898920c012040 else if k<512 then 0x5208807a18020d88005807218420980341002e1804050024d860098020d8020c00405834088e00d8a004812058e04d8076080405802098d0098120980325802ad804058d209006cc8c608002458076180721804c18026c8d00a0064d8020d8e209004058160d8c205004058900580305894058040580484803858028c0e409805c58072e80405802458020d8020d812050044c0046400605803408160d810058 else if k<576 then 0x46181204804ad804058420880000005a1805040020d806050100980000050050052180209803c28000001204004058000000605805c5804058020986409804058c1ce83025807818d00d80405804cd803c5841618064d802098040581604007c102004004058024d8044085009853c181204064088100c00465005c58020d804c581204007c1006048030c02609803040020c840088d66e8040580605840040 else 0x20980000004e0000000032587205000000000000000000000d00980000000000e0098000000405804a80000000000000000340980000000000000009005807c2812048000000549803898020d0020d802e5806040040580000010080020d803c9840058b005812040000009004800000000000249800000020d81209800000000000605002400b005803818a2090020d00248026040d008860048046d804058 else if k<960 then if k<768 then if k<704 then 0x840d8040d802440900580405805a58032d80000006058a00800488012050020d000000020c0e0098200d804058066400500812098160d80661802ad05005807a98020d0800980208002c18068c80000002e5804058034580000023a980000072058700580000004858044d002080040580000000000100980000000000020c8020c8000000000005208e6e280405804498c00c80000000000000000604004ed8 else 0x208003810520880000007c5800000068d800000e0098d2098020d862058040581205003c9802088030581209046040000000345803418040580208822828a409807a98200800209862080052d00605000000020d8e0098040c0020d00781804210040d806658a205006058044180405804058024c804058040d8020d8044d804cc007c9812040e209802450020d0022d82004816098044d80209806618e0058 else if k<832 then 0x4605800000020d8040d806058920d802098020981604802118060581208004818d209802ad80000006e180000070098020d804e00c209804410a6040d40d8000000605803608040580405854098500c002ad80421800000020c8046580709842058c0058e60680405823c9802a58020d804058020d804a182004000000e00a0000000000000000020980404086040000000285000000066401204804158 else if k<896 then 0x1209800000060482005810098b00d8936280541004640120480000026058900400000002458c60a81705800000d0060c205802a580241806058068c003ae8a405850058030585004026088a2058d20d072058044c002c80c1c58a405800000040581204002a18500c802400068c002818b2050200801208802c800605822050040584609803a9805c9803c180000000000044d802098020d8040581205807c98 else 0x26400700802a58060487008006098020886604002118020d8000000000012080000000000000000c409806058860808405840080120580000002880000000000000000048100000050098022d800000000000000002400a0058040400000000000020d8020d80415804ec01705824ae802c5004058040d80000000000d4098040580209000000000000000005210072580000016098c00980000005c9800000 else if k<1088 then if k<1024 then 0xd409800000000005005800000026800000026058020d084058020986008800000040580481800000040d0020d020040044000000000000000000000012050041402609807c28e00980000000000020d00000026080000000000012058000000000004218024080361807c10a425804058020d000000c441800000040580340800000000000000000000042c00000062050000000000006040000008405840098 else 0x200482005802090040500605806050c0060060400405804c180404002e180605860048b004812080020d8020d81005007c9810048060580414804058d00880605805410640980464010058020c8060580365802648046580209806c082605826098200581205802898020d802450c008807858c0098021180661800000044981005804058b0058040581004002118e26d803c100000006418600800000046058 else if k<1152 then 0x10098022c0040581608852098d0098160d802ec8020d80245005410a4418020d80209800000034182008010048020d8000000325807000020c012058500d80000000000022d85582812050022180405804058706d81209812050042d8024d804218026c804e58720582008006058044d807298068c00415810058a0040d409804c00020d803898160580405006048040584608806058020c086080e2050100d8 else if k<1216 then 0x10080100a810068d0098a0048840c8400d802458e60a802818050d8060583009810058040600460880098020a8062680405810098a0058022680280812040960500a068100e002a48e46d882050020d8520980785807c9804068020a806060920c00209007a18020d8460900604002ee8d2050d006004060a20d802098040d80406092050030c03605810080120580701804058e4058021081009884218e00a0 else 0x329800000c40580721004058020d8020d8040585208004c0004058020d804058040580265802a58066181204800000d40d802880048888609005a10260980488006080120400000010060020d802c480209812058020d80406822c1802e5002a88100d005c580208084098020a8700600221802098180e807c18b429802098040582609003c58e04d80406016058032080606802268300c802608020c0c0098 else if k<1920 then if k<1600 then if k<1408 then if k<1344 then 0x405802098060480405804458040581605807c1807a9854058400480605805c98076280209803458d2098038e8040580208806048e24d806058022180a05805a9807858048c057418020900405806400028d8d0258120980661827ce8b608002080520881004004058020c0040581604004058600d007a98022680000046c181205804c0011018046c8026c0022d80000004c500220806058500d04009010258 else 0x55c18160800209802098c4098020c8e006002cc006600020c854048620480349802e48c00580209804058020d89005802098020d804058120980405802088060401204006058038101205816080500d806048a005806c18022585404007a9802098060587209805058026c0020d807a18100d8040580604803418e20d8036080441053c1802218040580405800000500880489804058026d00a048800d816080 else if k<1472 then 0x405842040040580325802108b44d810048026d806058070d81765805c98030c0040581209802690020d8760988025804058a20980605812040a00580605805098520800405862058042580245804418020c0d00980605804810b205870098040581205004058e06d86609006040020980209804818020d8040580760802218020d80211810088020c84609804200a0858160d8b425806058d12d805c5872058 else if k<1536 then 0xd4098416180405803a5802080060582005852050050d8300a80461003258120580405804cc0040584204003210500d8d40d802418040580821840048060582109804058120589209886040028d0d209880098e02580329802a58040c050058060480209803608e405802098040d83204004898100980225807c18520980240012058020d81205810098e36d802090d0298e0c987009806058060581205804040 else 0x160581205841418a4058b441830098021180549802e18b00d8060400661810040040504205000000040580209802600040d806058040580000040088000000629802298020d802c98052580241807c1804058040d81205804058000000441003c9812050c00980405802258020988608000000076e04609807600a009804040044006205807a980405036058800d8042083204862098460400640002a5002298 else if k<1728 then if k<1664 then 0xa6098040580265826098020d806e18020c00721811a18040580405820058044c8820980605810098040580605804e1004058c4e18040d8260900000026080120900405837ce804450600581604812080120d80781812090920c8020c80a05812058320501205005a0806040024000605854058026d803a5802090b009802ad8c00d8026400209802298024580209002840060580641803c58030d01209802258 else 0x80098022d8024d00405820058020d8020980605873618d00d8d0098120d002ad0048180421804058120582005803a1005c0853a58a40587204004058234588209802e180a05010050900480605803858200987209810048040580605866080020d80605002098044406605854058d2098030d8120981209810098900d08009806058b205810658036581205844098040585405802098036580000007c9804058 else if k<1792 then 0x20d0026d8260580405804058020d805898020d84609804c40160d81604012058100807605002e5821a98e0098100800325807618320981009804258440580405804058140980405003a1006c180440004e98600c803c1006048e00580225084098120580489802118020900209002090d40980225004a1806e080604006058020980665807a1802ec00209802458060587005826058340d802250020d802e18 else if k<1856 then 0x20d812058d009802250020d80000004058420801008002ad0140980425826058048880405804410041580245003c9804a9814258c00d803258028d0068d8022d8040587205004808022180244040080020d81004002458d60e8542581005812050020980605002a8003ae00405804c18036181204004058140d8020d84005802218d2058040c004818e2058062580385803618042c01205003ae83004017c98 else 0x1209840080064d803458040d0460900405810098032584409004058076582005004258022d847a186005807c581604016088020c0020d8022103605806058020d87609841c5807a2804058b4c18040580464804cc01209802218b0058020d0120d0a205004058060480605002098040580829804e58120980405810050064c0056100564802090070181009803c98976187005002098040581008007c1002080 else if k<2240 then if k<2048 then if k<1984 then 0xe20985702803a981209002e1007c180405804058960681205872058020d8e205802a5804818120980405802298020d814058720580381802e580405816618c00d8044d802a182005886080100981204012098020c002098d00981204806c000405820058026c00381007a0805c180565806c00044c0a20d8022580429804ec00604006050b20804409812098b60e8e606802c0804058b0098020d8140d8028c0 else 0x660804e10a00c806048044c003208120800605802c581009841a9804058a605836058a06d805a180605016040026980241803c58200407441864058020d8c209886058044180405802098040581204812050022c0038180405020058020d8120500605003a98060584408003c104729804258620400405804058020d8b0058860c010098d12280604804058800580209807c9802e1812298d008802cc014058 else if k<2112 then 0x620d820040800580405800000c0098a5ae86009805c58026c8026181204000000028e80209804058040581204000000100d8020d8040580000005c08e006807a1812058a6080d0098100980785807a980241807c2804058060480385804050260800000000000c005807a58120585741800000820d020058b2040000000405800000020d8100908604803c98a06e840c580209804058e0ce8c20580448010080 else if k<2176 then 0xa0098044180000000000064000405802c580000002a58020d8026c8a60800605006e58044c04404004400d4c1804a1017a1800000058586204066040028d8036580209830058c00580000000000020d800000100580641817a5800000000000000090058100980000012058d205000000d20d806098026c0026580405804a08000000609804058020d802e184205826058520d8c0c5802098000000000000000 else 0x440400000012080000000000000000a6080020d80405800000000000440011818540585004010098020d804400020d8020d003218020c080090c06d8a0098041400741817a1800000b2050d409800000064c00000004050a60c00208007210022d800000020d8900d80289072048030400264807018044c0a5ae81009060098026000000000000020980405007c18170980000000000340980000000000c6068 else if k<2368 then if k<2304 then 0x26d800000064c80405800000000000000000000000000000006048020d80661826058034585605807608e40580000007098100987005810058520c80589802e5800000540480000004058020d80209892050d409800000000001204004058920506405806cd826058946d804a9805a5806640a20d804058040589609804618500c8000000208000000020d8120581204082050020c80209800000 else 0x1009805298160585208804158500d802098c0048020d802a58036180221804490026d80000084098c60980405804058760a804c1802440040580000004058020d8022d00605802098c4ed800000020d8020d8a0098060580000096058c40980000004a1870058b2058a44d844058020d8000000000000000840c80000003608066580329864098000000000040080160980365802098000000000016048b2098 else if k<2432 then 0x700580000000000020d8120408208004c180000000000a4058660807004007a18900d804058500c07025804a88028580405820050e00589004880058036580000027ae803858020c804418021183009886050e00c80000004a10a44d8000000741807048050c00608002a880604006058a209802418000000000000000040c0072d81204004058100400605806058040c004ac806058100400000010098 else if k<2496 then 0x6c180000017a981204846058c7c180244802488e0ed804418060504604010058026d8200801204004140020d8b20980325002458d008840098032580260884098038180345866088040d0040d8e10d8020d8a209804058020d804658050580000012058020d800000000000000000000000000609800000060400000002098022080000056058040580000003858c20400000004218d2050058e00481042058 else 0xd60e80608004c00c00e04129804cd80000000000026d000000000006608000000020980000003618a4618) i >>> (20*(i%64)))%1048576
def shifts:Nat:=0x35ad7b4f19e52f7c9ada3df37c1ef831ca942317b99394a31839ef9c9ee5c1cd7b5f1a45f194a10739d1949cc1b9a683dd09c5d18c6307c611845f07c60f83a107c211845f07c22f8c60f7c232841d083def7c6108bdf084a318c23178990841f084211
def bankP (k:Nat):Nat:=((fun k => if k<2368 then if k<1152 then if k<576 then if k<256 then if k<128 then if k<64 then 0x1502c02d458c0002f5c00170001f602c000c5e54f080000e800804450102ea01a0006ff000fcf00016bab4b4000001a else 0x3513a40199801c400008003300e03e00bfff0000aa01b03403edc00210070000347c0029006767cc802e0129e203a1c0 else if k<192 then 0x7c00008660362d8001033000516940e23005ab20001ec74001102f1c0000d8000001e34009c300a0d400034080029 else 0x5a81801d1c80016fa202bb04017020000242bf72810651a502b2534b3e3c280001038f9f00e027d00014092fc003c else if k<384 then if k<320 then 0x9d80000332f003920074c00337593c019cbcb08000db4003201e6c0240000000780000e4000004c3c0e9300048e000 else 0xe1118234018201f5200067cf03293974000003edccf5702c8d704103ee0b62600e18016290802500602b40800a0002c0 else if k<448 then 0xc7c03d007b9c8c0009618d40015030000aef29d03e480b7500e0140060018a4000ab8035151b000393c098001a02a else if k<512 then 0x70a028edf5c70000000156c003c00e00401b11b000112b68b8094d02c00e14000002400070035fce900000000f003f80 else 0xec001c6c00210494c02b103503ae006bd500ec0340f3213f000e00c0096e03099400000003e653013000ef5b99d7c600 else if k<832 then if k<704 then if k<640 then 0x3197e00000243fb00087be1d95f012a45a9ba4002a000040cd65154c000e77000b000c8bd330164403c008200002b else 0x172c66c0400031cc00c3fc00000277a8000780000feb9070e902cc80c8b4fb098ec701a03a0002672e90007c0e40215 else if k<768 then 0x2d70003801f73c084049902f80098020a03f5a9fc20003ee14088a4c9a4037b94073149b1bbc780008b9780356037037 else 0x3d87f000659000c48b2200f03b5f70004c0ef2e3f140000309b660001cb0a046b964c840395c000031c6aaf0040059e else if k<960 then if k<896 then 0xf8568f9176a78402c02400bb3db6fe1520000063ce000028da6e0d000000171cb6bbb127c37c93c8b0004c0847493cc0 else 0x3f000c7e02f6f17626dab002609b7fc0038b480006349a3cb3b9800bacb017370034e22000000d806d3648014000340 else if k<1024 then 0x2078c03a5c08f00a6bc0d9940e020131022309b37bd5000640531037023000792c9cf82564074d406d9840013c74443 else if k<1088 then 0x3f77cb6c0408c003b02201ba9301b740b3d92e0021617214f7087f91eb0434900000ec0003140d6dd1a19b00b64003d else 0x31500125ed814003302a0c0000e21c38600dddd401eabacc80fee2d002100a59cab902f2a27eb6d90000fa7b966ee1e else if k<1728 then if k<1408 then if k<1280 then if k<1216 then 0xe006f6069927e16c0013dcdf9486c03575bd0c0000bf9436d95003600d70e940006d5aa23808094510003400006921a3 else 0xf64640959b7c7c0d40a4e7d7415000ae8bc3cac1e403f63dd0c077242793000f08ee8583086e002c003b309000a40000 else if k<1344 then 0xd644c000d000f0001f140f13e7a91f00059c9c0e4003bd801031788757586200000bed5e0045e1176000880374028015 else 0xe8b1402f6006fd49c00343077427930100139808c0c0072b4d719ac610ec1c018002b01b4ee35af405ed48b52d02d1e0 else if k<1536 then if k<1472 then 0xb290000111003514c0a3e499340011020112844a874400325ee500000930680fb5d400324c0623000039a0025400801a else 0x6f00002d016bfc50729aec0e7c5dc03a03a03fb02812bc04402116c0000ec6c635ac152000efcf40029e1107503e023 else if k<1600 then 0xbc23990001d50000000204804d22b600000201b03b1510309150000009dd890828dd3038602dc036e132572568300ec0 else if k<1664 then 0x9b103902200046322a0254fdf00cb880eb0100048d002028377744a13e7a28694022068c3b201642d900a62ac0241518 else 0x251c003da58e164e4f8003fe8302f000b73ef8c000c0000142c7f01947b72b7b7c83cff1347000407de015740c7a017 else if k<2048 then if k<1856 then if k<1792 then 0x3e1c0800bc0decaf6000ce900d00fe35da0f53169f1528a160a5dc6141cbdf02f4df4c01801aa2c0f80c801b800a310 else 0xb15000b24c2802af80d467e90015a3afa72f8fed1103539c4d908bfc07807401ed0357b7880c651bdd091c05cd933ac0 else if k<1920 then 0xc00d51eca56fea903a8c3000663572e8d41201aa4a35c680cfdf8095900014c02d04d275e09e029c003e04000a8c0d5e else if k<1984 then 0xec04d1066be201743c3b24a5489017e84774f1b5bdc310399ca612f12b376620c0eaa1c7838000f8002df957377e5009 else 0xd401d25a6b8fed5bdbcd05c003ad6ed0fe40020000915e02080abbc00d97d5de5d740b7f13d64b231980005c435eb180 else if k<2176 then if k<2112 then 0x41e02f4ddb6bc9993f9b216101f2d8000d2f4c05ff00f0320000006f74bf001ac0fc0efe5009624495cc16e000d80bb6 else 0x3d20482300ca2b00e45b915017a04000587011e00d3e240577cee4db1c002080638070df8a009c80240c00001eb0a93 else if k<2240 then 0xe6035b30880f01d576480afc400e61afa980faeb8603c4968be000008ac05ede4ecc3db22f60130000037d6d80eac13b else if k<2304 then 0x3a30fd5c001374b188ef1d1414d0a3d68bd44f372110f00316d02703db82143d576106c0838c380c03a3e12022945e63 else 0x6463f2a35f8119ffc602401ce5d9403400084cf02cef180bd973a9919435db295ef4bad103fb61301d4049a9003d8d0a else if k<3584 then if k<2944 then if k<2624 then if k<2496 then if k<2432 then 0xb9403ac02eeb43dde50115aac0088000d1049318ad040480017280cae37445824ed5822a848f24783300024000000001 else 0x171c6c7eb0cb4a40b87d10013cdfb1b00d930a48b2a03f000f39df25d6dc0000c737e701be8a03f5c094016c493810 else if k<2560 then 0xa008bdac09f0c76446b006a531d0229003777c00077c845b5b5bf01077db973e80cfdf135440510c002520567f3b2085 else 0x6ebd5a22ec2a3fe11229600aea3d496515fefa4688009f22f333f411d84bf11cc002f6da2845402cb0236c02c000dfc0 else if k<2752 then if k<2688 then 0xd63ab5ca76c0abd0271a8d42027df7580a834408e1e0098ad0c14a094e3ddfc02294dab302b2b76003c04b6071f65bd3 else 0xa42c40000b61a0e00057b4d851d01defe8e82003847646b938094fa7cc2d172100c6f430000ab55816a8ffddb9f20ada else if k<2816 then 0x6a263a017ffd308e002f4fd69d1d0001cb15fbcda0000987456680034974e21da400f1bea8894644a89fbdb75df009da else if k<2880 then 0xcb505f0345d41c813586ac406804e61c00317a397f0005341c0212b0fd0d8e4b28014f1f435c5330b6004b487a04031c else 0xd89652ffe0805f98a7000028231ebf1c06e65800409aed256478c08ded009503f6a182802e175d440da708b0000abc00 else if k<3264 then if k<3072 then if k<3008 then 0x2fe0fd50088c2cd6b185122ab611ed97fa99454ae2b3c000ac14750a9711eaa9d547b267bc0fc4b6e25069501ffc58c5 else 0x3e11d5019f4f00ea603ca00acbd00428f2dc0006ac019429f40ce9e2448f6942539c0c4064072f011f0d74e891b00824 else if k<3136 then 0x5a10129a1005185ad86d7012f402c37acfda1800207c4e66953928e11da4105600080f6418c5319f301f43ce761fcb83 else if k<3200 then 0xb097e5bc307a77c924d8b343732d2d7c823c340cc02d166783b703b4c794120f1be151989c080077e6c0035f08a77dc6 else 0x82876ac96203488139c536690383c92b0985c0df460015486c085b2ba368bede27d72acbaac79dcafe547522320acd43 else if k<3392 then if k<3328 then 0x74b99b5f824a986f700297d03c99f25638401c0119ebd52c782db85f0194a001b1c00a3bd4effd2a768619ea4f279c8 else 0x309ab0a29425980c817c97a500c4e47c097779353b02cb84f42aec032a1c7c8820d0ea802f101ab0a7dd661b515265e9 else if k<3456 then 0xd0d6cc47df0156266e9c05583570344c0002e42d2a81610046fe7c35810009694000f3c03d1005f5e6e6025010a69d09 else if k<3520 then 0xe02ac0c439db03ae5900a057a8c270c5f72202a8cca8d4c03fcb2dbdd8841c4f676db90f00c510510826e0003bb27067 else 0x204140968a5fc1facf706d7700a8f210040002588900151d8de612ffbf86bbde6dfef1e2d6c6c80324ed891b404d3bdf else if k<4160 then if k<3840 then if k<3712 then if k<3648 then 0x9e2a42000b62f6b533616b8f5ba43521eb3c80f688d27534e80a3db6702caaf6e82491daf81cd8ba912f08155980f671 else 0xf000a07dbf807351dcdd186102287abc0eb031110ba64b6c8752644296b10008b5022a5c85dcce09c172761c511013c4 else if k<3776 then 0x8d71a30283406889e4738ac90337df7ca039770cade2144d02a08d45492d54bb00a64bc2386164a7290099a34d74f840 else 0xe290a7555ac97bc8a4575c404bf3a66508868a7ccd03e9284b00c001cb1e5007be6fc00016540dc14bc6cc932c2c54c8 else if k<3968 then if k<3904 then 0x8e500a010c07010563d675ec45b460c1f03c2e29e9a803cf86c6a834002d6b3e98a4f8da804fc2acd8277007c04aacdc else 0x29600e7589c8306b1eb283600d2daab988590e8aa70a8ca50097ce51c0bb6d7dbdd68b40710f2155ad7c27f12c84639e else if k<4032 then 0x4f6e39ab6c3ac9f219975c406cb8cc2e39abde27004541dbe91004963bc0c8873c18df50de7d1a160640d43d5d006695 else if k<4096 then 0x4a50fabb2a58d1f0318e17c05eb0bebcf0265a715dc57f40ecffa331dea68a50075456e3fee42f685f03275a12280d00 else 0xe585034dbff04001c067b4c54050583778696009d647fa13c435c90a745400fd9b4e4f790d0010b607cd4a659a6417c0 else if k<4480 then if k<4288 then if k<4224 then 0x79f0a24057fd0f69407663bf06e008b06600028f7eab50cd65b840352018422400022534fb86125fb939d2d9569287be else 0x960a5f02b4908e51b748029fa22e587c001c91b4806bd36a8dd9d65bd400ac0ba25b589b011f61000ddd3a2cc0864408 else if k<4352 then 0xe8493ff800826b1d4519195e140f80329d04d6037c01dbbed1e1fe6069e0a6f082ff3e05bc794664d69961cf96ce5219 else if k<4416 then 0x330fc0748940f79fe732543f03d4cc28c4d7e9d0001f47d6ad601601ef8dd4b7f3e294008d6b9e8347c0a49ad7dd62e5 else 0x3dd70d03135d94c5e81e56fbb40940340d4d14089f8002647ed9765d77f997bb181c5345d066b602286157a01b4fd6c0 else if k<4608 then if k<4544 then 0x5f35dd604f9a2b0122666a0637a3b6a93840b4fc5cfeb5d45c01c5ce9507502421a670d000878380b6599258ae2b50a else 0x2ac7bd483c755f2b26bef0a2fdcffe339d2de919c034631cd08fa55c74ca4a01bc58a007f983c369b76ee6466785a9e else if k<4672 then 0x754ed3a1445df16dd401b928ae494a95db879ea183d4a93a1166b1825e8703d0e5e17015ba2f138804e500f023189933 else if k<4736 then 0xf9912403e700dea97c158c31ec08a1a3ace1730fb5337109854cf175f52bf1dadf660085d5b3f301303c67a35191dd3c else 0x47ec14b99737abbc9758f43d1485fd152) k >>> (6*(k%64)))%64
def potCode (w:Nat):=(bankP (w%1601)+bankP (1601+w%1581)+bankP (3182+w%1577))%64
def geoCodeA (k:Nat):Nat:=((fun k => if k<192 then if k<64 then 0x70004f00004000210000400006000000001c0000d0005c00005000020004e00011000060000b000480000e000000001100017000b300005000470004700000000120009b00025001140000100004 else if k<128 then 0x150000d000d50000600007000460000d0004e00000000a6000a500018000000002f0004500104000ba0000100033000330005d0002e0004600001000960000f00000000070007c000020001a00022 else 0x1800288000e80004200003000000001a0008f0020c0000900036000250000200020000000000000104000270003900033000070000500153000370001700011000220000e0001200030000560005c else if k<256 then 0x100059000780001900042000000003200000000000001d000220007000009000140002500001000b10002c00015000b2000060004e000d0000bc000030000f0000000054000780001a0002200013 else if k<320 then 0x400006001350000e0000100097000060003f000000004e0000f0000b0001d0005b000320000e00000000ad0003700047000340000a000000005d0000700000000070001f0008e000030018d0000c else 0xe0000d000470005c000090010b000110000a000100028d000e10000000039000e40002200089000030000200002000d9000ca0000f00065000000000300013000390009300001001d400001) k >>> (10*(k%64)))%1024
def geoCodeB (k:Nat):Nat:=((fun k => if k<576 then if k<256 then if k<128 then if k<64 then 0x91b04c10a5dc271f4dc0001341580425720935d8700000700404081d1269f45c000b74017042033081490400000000000000000000000000568048242c9a0afbda700000000000000000000000000000000000000000000000000000000000000000000000a24e5604e5f55d38997000145300410ad2029d831c00000604020211f0821d350000000000000000000000000001604020278908f59670000001272c0a69423a65dc069a20d0818235f092f8e70000c2881ad0b0ec24fa31c00067ad498566b955995e7000b56ba16a08bbc240f3dc00036200b1420780a495970000068b28409dcc21957dc000b02091b4227108cd4d6000000227400a3b8259c41c00001409980285d0a3fd87000002811c8090e422215e000001c0481023ac0a35107000005302608d70a23b5c9c000000083302b2209dbd37000000020c8087f422da59c000b6a205a428f8096ed37000006306a02a28dba40d1c08937401a1c236f08f111600000000000000000000000000012f9ca0e34309fe1f70001c4831610acec22415dc00000cd4820208509c44b70000030008009af02c144dc000010c12b02bf209df527000000000000000000000000000000000000000000000000003aa104285e8fa2d6dc00001c7033028ac094ad27000003890242185c249c4dc000004c1c0103300a14e0700000cb816d41ed02bac45c000a0ad08942527091b127000005330ac08bfc64479dc00001c6ca9024780950167000005820200840820d746400000000000000000000000000000000000000000000000000a21b9022130a845b70000001064c098b820c871f1d0e723058c800200005410000001a28009ff4213f41c00000000000000000000000000041066c085cc0086698000000083302b22091cd470000053920008eb42bc141c0006060140410000000d1100000580608c6a6c161fadc00001644190229308511370002c49170949291334b71c000e1081334283c0945947 else 0x15a46c1083d4200746400000e2d00012d40a2d95700a21db10ce08c4c22114dc000016608011bed0a324c700000233204088e4241449c0000184881020a208bb166000050b04450a33826da35c000876695342b1f0a389170002183a6ed084342a3659c0000000000000000000000000d55380ee09bd82ae561c000e6c2c104241008ca9a800000a3e0e148e7824675dc00000cc0910a80a0ab69270000068106409e5c274b49c0000080482026f7097f91700000a0b0a1080d8200141000001a2c81005340801d670000020052c20a4c22e365c0008140088423d808165980000001502408a382393398000114d58142a9909169470000011462d09b702be129c00046405834283f099f1870126c8304c208c6c2a513dc000038f430423a6444fd36000384300c5098b029d355c00056844824226908da987018241a048e0878020ca25c000c34348b42c740acac9700019cb14850892c2cba55c00001640b30428f0a119270001882b1c506a64297349c0000004db0023c10a144f70000070c00c094a42a8c59c000018ec4b005ab08511c70000000000000000000000000000000000000000000000001453c02d09e14273c59c000b6609d242c520a8198700000339608086242456b9c0000000000000000000000000000000000000000000000000000000000000000000000005810e008288213056400000000000000000000000000000000000000000000000000000000000000000000002dc8862d08c4023fc6580000000000000000000000000245801a10a7d825b355c00060082894104d08cc936000003032040893828b751c000c40a9694294d20ab9470000001600c0811425ea45c00001210f3028a809b1d4700000000000000000000000000c66dcda42c7308958e701c4913060a0a11424c445c000010ed82097b90ad05a70000000000000000000000000000000000000000000000000000000000000000000000000acc92122580a90d97 else if k<192 then 0x4b120409dbc20c235c000e74318851b3e08498c700014919615067ac231a49c000006f0000293a0a9c5a70001c502605088942ab235c00000061b1025490974db70000030e00409788268d69c000010116b0246509219a7000004a968014e5c95df95c00001c818102ca808d3557000218134c509ea825165dc000008c8810209408989870000db005610a3e025bb25c00076c4181428c10a5d5270000013c6140891427195dc0000000000000000000000000000b012408f20214759c000000000000000000000000011901689085dc209049c00000478e00faf70b319770000113500d08d48237b5dc0008782801426590916cd70001150c60144098280555c000000f8c3029ce091f5b70000d8802c50adcc86d365c000e6600834201f01d29270003463a40d0a3dc2bcc4dc0000123189028950804197000080b068d61ec024bf4dc000006c8030a0930854db7000003b500c09d58251165c00000049e008a28091c577000298126ed08d0c286e51c000658cd834000a08019320000001064c2229014946dc000a32b90142176087c5380000008d3440b328285f49c000000608302c4e08c39c700c0028b00608908269c29c000858c18251c98092fd3700000000000000000000000000b0a082042492096c4b7000003b126428bb422ad620000128c0b842b350a0d527000005302c40a5742abe61c0000000000000000000000000000000000000000000000000000000000000000000004010354ae082f4255339c000d748982524b80944157000001227800967028ee59c000b7c0c3342639083713700000030304290c8240371c000448c80b42aff08fcd170001848c58d0b2342b9451c0735068d83824d60a57d07000358b00e10b150216565c000008c09a0258209f94a70000000000000000000000000000008c00195909bade70000ca9d0ed09a802acb4dc000006748b02bde0851137000007304a0088192381758028876c4338225f0a1b127 else 0x1303c00a2e4276f5dc0000b204e34182108b60d7000003003000b1cc20a351c000008cc810133220c015600000211364089d8281565c000d1c811942abe0918107000002110cc28b6021c865c0000000000000000000000000003910000aea0217a49c00001a41810248e0ab09270000063532c0873821e666000000000000000000000000000830060508ab4233c660000860c131424420a3d4c7000005b20080965422ae41c000010116b021710ab89a700a3998014a09590242721c00071204d848b4e0a5f98700000001364210a0821a65c000e2494a24237d08e7d4700001c8b0ed0ac7c22907dc0000222050425b7096ccd7000000273a4b2ea9597569c00087669214277f08c9d37000004802000a53028a645c000170283342b1209d79b7000006954e808a6181bc51c000464058342238088552701a10d896ce0a9d4217a31c00000a5dd302ad90a4810700019a9c22d01fb42ad945c000b1242834219608091b70000000000000000000000000085219934f3c408c95780000053e20009b94235c55c00007c4d8242b4209d28d70000840116d097382bc44dc000400084a4254608121c7000146be0cd026a029c46dc0000000000000000000000000786bb56e08200270841c000a42c038424c80a5098700024c230cd0803c2b5d45c000000000000000000000000000000000000000000000000010c1bb024bf081d517000002922ec099fc216271c00056844824829f215699700000000000000000000000000a2891b8425fd09f25070000068b2044841425a871c00000428830235b083c50700028e180090838828f685c0004224159420a10af8da700028a246e10a858208545c000002cc820279c0b2bcd70000001d7c05086c8bba7dc00091cf43b428d5096a4b700024c2d62108b80214841c000a62414142a4e0a621170002463042d080a0206c494000a6489bb420310965d2700048a3914a08e5421c42dc00000ed899023d70a4e917 else if k<384 then if k<320 then 0xdba0c50964826a545c00000240c0020520924d07000006b8064007f4229659800000000000000000000000000000614c09b48249255c0000084d33055ae0b20d870001c0b02610940c284345c00000a01030a32c6d6be67000290825210a1e422b941c000a56c190421ed08cb4e8000254b040d093ec206e5dc000034c138426f208525270002c706609086082269560072b56e5e88294808a0cf700039e8a6a1092fc207539c000d782402424cf08eedb70000070c200081882034718000000419302a35095e5b7000240936cd08fb0280b55c00097a51234263308f2547000000112e4ae35d6bb279c00001485f31042040b4dc8000000000000000000000000000000000000000000000000005006040a1d4296861c000b58d4b94212d04121290000d6954cd0a394264a49c00001a0182027a1086559700cc41b72860838020e63a01224620903c250e09ad4f700021db00c509f8c212449c0000084d3302a9c0b2e9e7000100904ad227c8278865c000324b082425910a5b927000380302cd9f03828374dc0000060482022c349855b70000d914225087e424a829c0000160da0026cb082899700000000000000000000000000006e980029ab0b0a947000000000000000000000000000124889023ac0a8cd570000041a20009a5c202f4dc000e7a118142768095a917000288013050898c225c66002b718f800820d7083b9590000049220012ac8237b69c00000000000000000000000000073a02048f1027985dc00001c4db9025d409f11970000070b64c281f8206f860000466408342ab309df1a7000001b05a0bd210285465c00017a6882428500843907000002110cc0b2c8269475c0008608cab42cb30a90d17000182801850ae4c205435c0000000000000000000000000000207cc0a280202661c00001244810824a0846d86000005300e008db827ac65c000b56f86b429da095cd07000005195804217c25ae71c0000000000000000000000 else 0x126d82d0222b294011131c000600a02042bb805521870142d231602090d8237b498000060a9c8424960b0e50700000024180072a484d859c0000661440421cb084ad28000005195800915107e571c00001200800a24a0a61d17000000400ec0a9fc20f379c000b00882042c13095990700000519580393e8289161c000014e1980293f09bad970000050864008fbc215b4dc000b6609d2415f608905870000020252806aa42c165dc000732c0a3427440b0fd470000028040c2a530a53191c00006091814276509b54e700031eb1605090f8285251c07153400988214404040f70001488900108798203525c000000b45802cb5082411700a44d002620abb827e93dc00000809b00227b0acd477000058036cd0b32828b241c050d2081a082c320a9d137000002097a004f5c23ba39c00000cf4d8163660811d77000082007cd088f02a7049c03266601b98219e0904528000007086600adfc2aca3dc52b6668d80c209e093c5170000000000000000000000000032a413b4a78e094a9370000003c2600ac682cc355c0000084482025220aa5d37000006010cc2b248024555c000000000000000000000000028230245080e02a8845c000222a98142735081dcf70000051c2c80995428504dc000332f18042b7309458f7000280304e144ae125456dc00052ec848426ec0ae94b700000000000000000000000000004c44002a400a380f700000000000000000000000000018088000c7109d1de7000005210480a2ec28a22dc0000004193022f20800df7000006384080808425ce5dc00001c30430280709754d70000063d6049417a41c5adc000014c0380294008785870000030a408081c423d941800000e409b020390b065e70001c4813610800884e569c000000c14002510088753700064e005c60a79c2c7d41c00001008850a315085ed570000d9054ad0abe82bed49c000860e9f1421810927517000319040e10a65425e635c000012428902b0c08a9157 else if k<448 then 0x45244093b824be49c0000000000000000000000000280116c10b2f42c0e45c0000000000000000000000014b4e2040e084e42102614000850c8ab421b008d7d170000021b00827310296351c0000000000000000000000000346316050aaa82cb45dc00000438d90279608ca9270000050860846729281b65c000000000000000000000000000b0052d013642a094dc000010ec0511605088418700000230608c1ef0248985c000b000820421f80846cb70000048362c0a858a40881c0004206df34291709d1d17000000897642006821af55c000542b5f0424280afed07000005897a008df020f24a0000016e8c00a5fc0ad413700000b1e02d098a8205b6dc00002c4c0b422c1085199700000000000000000000000000e140209429930984d0700000000000000000000000000016c1b0025b90ae0da70000063208408528272e85c012060b16391042084e1d9000214b062108f142ca411c000a54d0384233b0a70d370000069c40809e2027f665c01815405a3822a70906dc60000060052c096f4221c65c000050a183426a50a285d700030232321082f4202e35c000840e953425ce0a66d270000142860d084282cc575c00001a012802ab70a455470000061e30c085bc25a85dc0000000000000000000000000005302c4350444407920000900f8584219f08a21180000060222802f00256179c00001a2cb2024cf0a4b5170000060a00408a54251a49c0139023880822e70a1a1370000000000000000000000000070078ea42b7b0a2fd37000000000000000000000000000507481428d90a81d0701a10d896ce0a7e0261e31c000332f182520ac0b245270000012276408fac297a45c000610085041ba009bdd57000002026c00948c26fc35c000018f583267a69a8bad7000000940ec0a194236f4dc000a72318142bfe0b231370002d93110d010c0240c51c000566c802423d50af7547000006306a0ccecb20bac5c000620add0420470827568 else if k<512 then 0x58036cd094682a8f55c000000a083028320814527000002b016008c24264f39c000850d82b422fa080c158000001004e80b2a0284b75c000e365481420c6087fd380000000000000000000000000000000000000000000000000071020838ef4e1f28dc000006f0530e06e0816d5a0024ceb860209f90290c21c00000ac02a02ae6099f25700034d1736500024200c50800006cc918420f40a945370000c2806e10a56820ec5dc03ba32a5b3825270b1f4b70084d1b062e0872c288f31c000004c08302cc00a8a1c70000030d2040a74c264245c00001640f102a0d08840d700035dba0c509a94223659c00002c014b40cb12a2a51700029935505088902a184dc000002015b01219213b17701878883202089c4216849800000028980034151755470000048c648085cc155e51c00000ae0010279d08e0d37000004b32a408cc8241e6a000005c103842a10095dce70000182472108d3c232f29c00001019e00203508a3d180000000c26008fe427da45c07120030b98231508644f80003448b0a10acac20795dc000346c4034285c0a77d5700002405245094a8230a49c00000000000000000000000001d3bc68d0aca0231949c00000000000000000000000000000000000000000000000000c0120024ff09c95370000000000000000000000000000000000000000000000000000000000000000000000001c0181020680b019f70000000000000000000000000000000000000000000000001491e6ed0a014253c35c000a720880427b4085a4f70000dd9d20d09958226c61c05b76048808213208ac50600039a2732d099ac24c041c000e1615a0421d008bc0f80000000000000000000000000012e65814201a080093300000301640089f022b929c0000000000000000000000000248936c10ae6c26c949c000008f071126a809bc9370001410a0e108440246921c00000ae0020ac2f015b1b7000007012040849821454600003640103440f33a2a0b7 else 0x40025e04129909c4937000004806600afbc28dd39c000008004b021a0092f547000218134c509a94235645c000e2081d3513130852cf8000219b20ad08afc2bd045c00001619b8020a10833ce80000038906809c40280361c00000279a80230f08dd16800000000000000000000000000904c403425c70aed517000004852000884024025dc0000160833027750a96cc70000019e1800827c258849c000000f86b0283a659ded70000038e2600ad7ae18895c0000026093024c90ac4d0700031d306a1005c827c365c0000042418023b90904068000140302410a350243845c072070e5e88297908988a700800d826ae09fa422e251c00000a743b02b9b09349570001443b6cd088ec26a841c000a38cc92425990845d170000028062008498202345400001c5081026950acad3700029f013810832c20353d4000000000000000000000000095a025620a2d420b759c00000000000000000000000002823320508c302a1c5dc000b7c35da422870865568000004396080b1f4252441c0001600db3425d009a5927000001b05c00b22c294755c0000b409824221d08efd860000000a06021a72047e7dc00000000000000000000000000000000000000000000000000e2d010231508601f700001ab80ed095d42a8f51c000b2041f14229209fd4e7000006b850c2e3202c4d95c02302c65898244208bd49700031f040e109a40273335c000008f00b024340a104d70000050042c096cc224125c0006607472425f00aa91970000070b7a80aea823193dc000000000000000000000000000381120095802a7e51c00000090b1025b30911547010b183a6e20ab3c245a45c01b200a403823da088ad07000002b73c8594b4270a61c00000ee98102b810b259970000021b00c0b30458e57dc00000000000000000000000000018176c08134275d71c0006680db242a040a39527000002b040c6867024e195c00052ee9c8429210b11537 else if k<896 then if k<704 then if k<640 then 0xc0506e1095a4293551c04b834488082271085a12600ead8b26c20802c21e725801226081aa8254608bf4e70001828000d080c4217561c000c327820423d3447f9d700000710024089cc17aca1c00000000000000000000000001018902d0a57c206219c0004582050424420a7e19700031eb048909b18298149c000024d5c0422f50800d470000039654008b6021d649c000a7c45835206a08c311700000000000000000000000000a385901513a34029177000219b2005080d421af55c000d2e4188428480b0f0c70002de830c10a1b42a9a35c000d76e8314891b09be53700035e09309452b5254765c05be1ae40b82523086c5270000000000000000000000002003609ab82ac20863147000000110a809d782c5d4dc0007283493967c95aa293700e0803c0a2090c820ce3a0000018d190174230979d670000000000000000000000000000000000000000000000000043028436000265d55c06336e485a8213d082c10800019e385210889820786580e2c722973c275d0a22107012e0d1000e08eb020d441801ba045089828fa085e8b70000000000000000000000000070285a342c680aca5970002c50106508e1423e751c000010c103028640aca8e7000305b420508a84252f45c000010016b0233608c2d570001c88b40109c4427d749c000e0602834281f08249570001d02d0c109a542a6a49c00001200f3023d108b3d38000002b040c0e71c2b546dc00000000000000000000000000000000000000000000000000489d8029140af4917000000000000000000000000000042841027f90a595c7000009357010a854847145c00000000000000000000000001870066d08eec2c9a55c070244c182823ec082896601028330026085dc22d12a0000e1851da42b6709d95a70001199020d0a71827e871c000002edd1427e809a71070000011706408a3823933a0000c4a119242a0f293ece7000004846a00b1e42b8129c000000cc58021630a42527 else 0x181440b2bc281359c000006c4821b2c2005297700008201121087502217358000000000000000000000000000538660441a52a975dc00000c20100220f06a15670000000000000000000000000001ccd89023be08cf93600000000000000000000000000000cc580191f05ae1f7000002314680a60825c345c000000c801085c209d1db700000018140231a01ccc45c000016f81a025d00b2514700000105600089202b7141c00000675c0024ba0a041470000002074005e4084c75dc00093c412b4259808850c7006493a040e098282a1941c000024c120420680b01917000386020ed0806c20eb46000000000000000000000000001848c58d089a4279051c000e06c00942067090fd46012e0d122e608218211745800025851704298e0b2b53700005ca30a10a34421cc55c000d24c182428b708e88d7000002306cc089bc266469c000954dd1a424a655aad470002430402108bd8205821c000004284102117088e9b700000700404084982145460000010c028023d00aef56700001122601083902b353dc00000800800208708a50e600005a0720509f6c271249c00000adc8102bf90a0d947000000346ec090bc2cca75c00000a498002be008a5557000003aa10485274e19d61c002452dc3382407089c987000385042ed08888281b55c000000000000000000000000000000000000000000000000004c46310bbf0a0e9a7000888a67260807823854e0000060b16352080084c1d90000071b22c0928118595dc00067ad49142c830866d27000301b08010ad3026d56dc000000cc05021b40894d1700039a112090aa202c5369c000008088a0540b1313da700000830481092f02a3539c000d1210814216d0a23cb700039b0b04109040232a6a001226081ca828ff0b2a1570000039026c55c5426b889c000c3cccab4216c08ac916000004126c422bb811cb51c00087ce95842226081e198000001874200b268228359c0000000000000000000000 else if k<768 then 0xb1302d0848c22e765c0000006db00264f09e760700000000000000000000000000a7231834228308531270000119a1690988020e031c00000ae1821148e09a05b7000006990042b1f4269a65c00001674bb027f40980d670000c812609086a82a4b25c0539364c81826530928cd7000000000000000000000000000122c93020180a11d670000001e14c21d642ae551c000a00d198420f7088f18600028b01705049b022e786000000e65f30236a00c32570000010834c09d6c22c749c00000ea8410ec890a61d9700019cb02850a70027bf55c00027c65014209208ca95600001b324610936c24634dc019244c1038234f094a0c7000003b954008074202541c000876e8314269f09415370001819258109750226751c048206810382a5109000d70000048520800bbc2b9a1dc00001a7088029280b12cc7000002022000ad14223761c000760c460426840b028c7000004aa600094f0228869c000000c1702985908a21670000988e00108748205145800000a41bb0262d0a639970000058460c0972c205a35c00060640e0412c608b5167000001851280a4f485a855c0000162002021e60906d560000c81262509744274a29c000d320029421290816076000001b53c00b2a0299b41c00001245a3027c200b7d470000068320435e282b6271c000000a06b0199e081412700039bb176d34140209e45405393651028244e0a114c70000001936c0a588239245c018502e83882adc08581070000073362408be8207445800047201825507c086ad08000005ba3000ac1c27b171c070b620c0282aa40a878e70000019a38c096942ac94dc000000895302aa00a55d47000117170210816c23575e001307cb8c082aff0b1fda70000068e4a009de821d751c00001c0d89022340827136000240a200509cac285945c00026091814209208ca9160000001b6c0b5f3d125181c00001c048200292081d5f700015a012092b2a8253265c000b78c089429d90954517 else if k<832 then 0x1084008d0c226c51800000a808802bcb09da567000258206e50879c26f119c0001607838423fe08711e8000001343640a9f0202e41c00001829f00228608494f800009d3902909b5424be69c000720b05b428ce08799170000068126c08a6424cb65c00001ce408025b40a275370000ca922ed08f4421313a000002820704299d0a30cf70001080c0cd0a0b8236a51c00001c6c8902c7e094751701c6490160e08230276c4dc00001c308902200485961800088a3d0c2085d42c8449c00000000000000000000000001583024d098d4201961c000340c5b2424ec0a6ad070000001c62c0a098225259c000c3c4c81421360831936000091ba0c10718426b04dc000b60a48842b060a9e937000005105805e2fc276271c00001809f00156f09f19670000073900808be02ad44dc00000ef1ba021d825879f7a3a3949b683084dc26c939c0002721401428aa09edd57000000122cc08aa425ee55c000002c0c9073e41c08628018c08b82020835022a6460000d7c01884287409238b70002c0126e10aa642c8549c000d22103b42288088b978000041851810ad0c24e131c0000041080028f308118d7a78140824ef0975029d221c00012ae0d342424090454700031a0056909098067b75c000600413b4225e092a597000218b260908268260241c000000413102b510915157000002832481a7bc2c0f61c0000000000000000000000000000207400b164216d5dc000008798502a1108f156700000389068091ac2ac569c0000185d7002a9809495570000000000000000000000000001a0082020fa09af93700000491668083b021e161c00000000000000000000000001802066d0a4642a5859c0000014982021dc099295700011ba042d084d428ef15c0000049163169ea09371270000033a38408414245e55c00070af0484200709ab0b7000002134c009e8829b069c000002f8820a76309e35f70000003058c1cf10232a99c00000004ab02c4d0a91d87 else 0x9139765222ac27cb59c000268740142bd346e05070000068012c0069827e04dc00002451c8424ee0939d0700000000000000000000000000000000000000000000000000000000000000000000000d064083428d109775a70000c0372c90857427032dc000000000000000000000000009e044a1095d42b3c4dc0000000000000000000000000002001c009088229f4dc00000a01030aa6231b32570002423b20509ef428b28dc00000000000000000000000000013d1644a888260569c009d0ae0d382a5809db527018ec7310e20aabc28c955c0000084140029d00a97cc70000030a6800a0302a7151c00001040912834020ca1f7000004bc60448dac2af261c000000000000000000000001cf40316a2096dcac5249c00001819a8020b8081e1290001182a02d0852c253b4dc000010c10302c6909a4d47000001b08000a8f024f445c00000a3033023850898d170002820120909734243659c00092405834289608ea54700008a3d0c108e34237b4e005990c01f18237b084dd28000004aa60809f80245451c000464058342b6208ff18700011f0b7410acb023692dc000b58c04342a1009544c7000001ba600146fdf185da0000058e9534240f0a154f70000050c200099e423c435c00880a1c50820f5080952900031907169082c023433e000001420000272c09fb1270000003d0ec0ab0826755dc000464d4a2421850a058e700000000000000000000000000e4e8103427020a009970001443b6cd0a700249045c000014200002aa70b0f927000004902ec096742b7d6dc0000120c0b00309085e9370002490160d0a080235e4dc000d1404334a29e0a06d570002001374108b1c21073e00000002429023270894976000001b20040a2c021ae41c00081c4103426c508b5ca700029e8c7010a4482b6541c00050289c84232b0a741470000000000000000000000000001828801733f08b69b700000187420083cc217c59c000e624db3422f0085f107 else if k<1024 then if k<960 then 0x5ac6840835c236069c00000008c00e6b308d02070003040a0cd099082bbd41c00001c61b011b1708c5e070002c00310d08448240432000001ae143002883324e370001818b101081542315398000016d0b30784f0a6c267000241a36cd0ae08297351c000b0041c35143608de0d700019ebe0a90a9fc25222dc00052041314291e09c01a70001c2be0050968428a425c0000060482127e10ab09c70000068476c0ae6c2b9d29c0000001060023ee05f55f70003570b621a02fc81056a4000a2891b8422bd081c96800015a1120949e882af861c06bc06d982820a2084e148000001ba00408364233f69c000014ad810d33508c7d87000005b464409b382b2521c000000758b01616202b307000000003a40971c23cc71c000d06d8aa426c60a60517000006110800ac88208545c000000000000000000000000a40e2c74a096fc2c1539c00002c4c0b429ed0b11d97000148104c50683c2c975dc00080a34504205508c54e80000988068d08d5823c455c00000844b3027bf0a701b7000006352200b1702bf175c00062ab41b42a5c0a65917018cd900522080dc20394dc00000e2d2802a0705225470002c4b066109090297461c00000c0c81025000a5412700cc49b06860a41c2b902dc000936e1e84294809078b7000000360a108ce427c369c000008b8e00a9ae0ad41670000012820c0922c25e651c000000000000000000000000004db0301081842b9f4dc0004202001426a70818cb70000050038008d54275a55c00000000000000000000000001423256d09158250065c000010c028027d80879157000007106040b1c0228659c000000000000000000000000000000000000000000000000032e068488710895927000003900a00ae94241c51c000018d190026330a8316700031d8e6850ab2c26a31dc000000d1b80295909fe1c700000000000000000000000000016e401021950867236000004005400abe822652dc00026634724234c0906107 else 0x52504c08d602a5e2dc000014048111ca9471e517000004b476109518204875c0000000000000000000000000006b30c85c2f079fdb5c000014219b024aa08c398700000619200087c0259a3dc000004e58105693d14631700000390200098b429bb51c00016030b94282c0aa75370000050b4040b114215a35c00001c60830222808ded260000d9004ad065d421e655c000006c88002086085c9f800e88a3d0c208ae82ac639c000e40c123421390840989010f56ba0c60920021b239c000012c58012ca24a4919700030a0120948468208e5dc0000182811125b748819570002c0360a1083e4225c2e0000016243b0237c083c926000003911400ac98235149c00001605a0042f3441adf700000000000000000000000000002e5830226608785260002d8305490a998276f3dc000008c182023fc09d9a770000000000000000000000000001a10810212808241a9000300182690a1182a0439c00000000000000000000000000003b6ed08670283a39c00086e400242bca09cad470000022e3803e470228b61c000012a5a01fa7379ada67000119310890a4c825fe45c000000000000000000000000029c9202d0a20c27cc3dc00000cc0a1021fe095a54700011930689093482c4f3dc00001c91831198208e95a70000069908c0b26425f839c00b260c17182048081d907000344aa6e90804828de4dc000012f481024680a0b947000119952450829821c2360000246c1304279cb6139370001db106050aa40276241c0000005853088b80864d270000000a6200a3402b5749c00070005a342746085e5370000c6376c109681276a55c00000000000000000000000000073126c099002a273dc000960c442420a0090dd2800015d00641082202120594000000c0c102a5b09f49c70000000000000000000000000000adcf2024e60860977208045a04c309dcc22c721c0000024de0025a5082e107000001bb0ac205b0294089c0000000000000000000000 else if k<1088 then 0x39e8a6a1091d0279831c000000000000000000000000000000000000000000000061364012b8234a0ab816700011bac62d08ec8264729c000000cc5802cc909155670000113100d08d602aca41c00000cc091028cd08a91670000020d2ac09394253c59c000000342b146c83d0d5a7000007072c808b6c24425a0000000c1702a8cb284b1f7000006102084ab792b5f6dc000008ec2942a700a500d7000001b61c009818246b51c000760c16042bc709d45070000070560409eac2a5e69c00000a0c920b4a929fd5a70000068a7880916429ac35c01bd14200182a800b29c370001481a7210910c24e645c00001689500270d0ac80d70002c11e66d08d90215f6600000006802020bd084f566000001ba0c1087d4215455c00060a00034270a09aad170000000000000000000000000000e109a0225a09e3d17000005300c4225b011f749c000906c8024221e0a430b700a0198914a0a090278925c07063204d990426089ac960000000a6200a9d82af251c000020e4584220008f19060000050b4040a3a825bd41c0000140192023ab092954700000000000000000000000000c6451cb4225608f2d3700ccd8272ca08f34258731c000000000000000000000000015d3e2650a5f8232945c000004c0e80247708c1577000005002e008f9c261349c00075015e8422710aa09570000d0254cd09410256845c00000e00890203708281f70000000000000000000000000016891bb421d008481580000043040c082f025de41c000000000000000000000000ed123262209854259b41c000044edf0428b5082dd870001cb2034109ef829c259c0000123082022b808b55970001c73c10d04524231449c000d7c1089429b908439070000000000000000000000000000e15830299108125870000093528909eb82c4f41c000d76e8024274c0aa91770000d9004ad092b827fd51c000000783112047081658900028291205285a422315a0000918518148a00098a537 else if k<1152 then 0x1469024108e18227949c00091cc8024208948489b600000000000000000000000000006d488429b00a6e4e70000000000000000000000000000089530207208930e80000000000000000000000000000404490241108a35270002ceb106509584266b55c00000000000000000000000002db90181083cc248b55c000e4e810b4240f44830c60000000000000000000000000033a68834920b089f0f70000821900108998291e3dc00001a580302346081a9370001c8217c1098d0287045c00000000000000000000000000001d6240a8c8214d5dc000c2eb80b423e920d38c7000241b22a1031dc244d39c000a72380142bba0923577000343105cd08b74219d45c000006e9e8024b20b319570002d30022109670276f25c000e0ac9e3423990a5f917000004902ec2a9a426285dc00001a6881022df0a759170000003c12c0a6d07ae881c0000182803112320af358700000000000000000000000000008c182047590a4b24700000014700223fc277d59c00000000000000000000000000013030009a5c233149c0000000000000000000000010c1d0b4c60a7a8240b35c000514e41042c3108ee0b7000003aa1042aa08281b71c00000000000000000000000000069360c0ad88265245c042c74a9b882a420806cf70001193528909cb026df35c00000000000000000000000000000000000000000000000030041a3583ea08589870000000000000000000000000070240c042b2e09b68e7000004336040292026dc61cc63d74a9b8c25fc0a89d07000006322a076ba9cb26c1c0000069533023dc0a7ad0700000000000000000000000000e66c0aa4c48f0960527000001b12080b03025fd65c00000000000000000000000001deae16d0856c2c2349c000d20b099426cd08270e7000159826090a0fc267c61c000978d12342c700a4e5270000000000000000000000000013441434225e086fdb801a413906060967026fd31c00001a05a90a26101405a7 else 0xa79480232f0905d97000254b32cd0afbc2aef4dc00000000000000000000000002953d0e10ad9427b441c00216640b38270009885070002c02246d0b0a0297e25c0000000000000000000000) k >>> (90*(k%64)))%1237940039285380274899124224
def geoCode (w:Nat):=geoCodeB ((w+geoCodeA (w%382))%1159)
def sch:Scheme:=⟨true,13,potCode⟩
def tab:Table:=⟨roof,fun _ => true,shifts,geoCode,4096⟩
def cost:Quad → ℕ → ℕ:=G.charge sys sch sp tab
def partitionEA (k:Nat):Nat:=((fun k => 0x5ac40c11c5e541c03801c02444123c0082000042042382005000000080) k >>> (6*(k%64)))%64
def partitionEB (k:Nat):Nat:=((fun k => if k<64 then 0x1b002444248902831da000c1068ce96090d231622902773d483810b088001000b4040373944690a9 else 0x1daf0380b1a0004000468001844115210f7886002860439ee800083840061cd1521ac680000204c) k >>> (5*(k%64)))%32
def partitionE (w:Nat):=partitionEB ((w+partitionEA (w%39))%127)
def unitE (j:Nat):Nat :=
  let v:=if j<9 then if j<4 then if j<2 then if j<1 then 0x542afeb4a4000e5d6f4d6c000bd445009400091b9d361800070249d6c000066decaca80005e446ad2400051157000000040b010000000312df00000002672e0000000235a500000002018c00000001e878000000017ab2000000011ac900000000dd6700000000c96d00000000b89b00000000ad55000000008b340000000069b9000000005142000000004b0c00000000451100000000413b0000000033d80000000024b8000000001c450000000019170000000016f80000000015ab00000000112c000000000dac000000000a990000000009a700000000090e0000000008780000000007290000000005690000000004c900000000047a00000000045a0000 else 0x18b87f69d00004508997d0000301d415d000028b74d1d00002247aba200001e4e300c00001cfa92f8000018c2d000000010dbe00000000e27500000000beae00000000ac6000000000a498000000009700000000006934000000005b04000000004730000000003e85000000003bc600000000366a0000000028d300000000245b000000001dc6000000001a130000000018ba000000001688000000000f5a000000000dee000000000ae90000000009e90000000009860000000008aa0000000006550000000005b60000000004c90000000004480000000004250000000003f50000000003130000000002c000000000025f0000000002440000000002440000 else if j<3 then 0x208141cc600004be54d390000411589b9000039caf5a400003024016b000027f5b92b00002358559a00001c8ea00000001876e000000015e7e00000001279b00000000f6ed00000000d77400000000b56800000000932d000000007ea8000000006b900000000058f2000000004e2600000000429a000000003b660000000034c1000000002d260000000026540000000021e5000000001c1c0000000017100000000013dd000000001216000000000ec1000000000c7b000000000a080000000008b40000000007c800000000067500000000058b00000000052f00000000046900000000040c0000000003da0000000003b20000000003760000000003680000 else 0x2556a062d0000592f1f230000453128a300003fe72a7500003e9086fb000030f5d172000026a5ab8500002146b000000019aae0000000178d8000000016f31000000011ad100000000e3ad00000000d2ac00000000a08f000000009108000000008ddb0000000069e50000000055e1000000005075000000003d3c00000000392500000000376f000000002bd70000000023c10000000021d20000000019d7000000001731000000001606000000001118000000000e43000000000cfa000000000a1e00000000096b0000000009440000000006c90000000005ea0000000005990000000004920000000004880000000004880000000004190000000003ff0000 else if j<6 then if j<5 then 0x2742fb55e80004e434dd7800046c1bad40000400c9e3c00003c7a691100003a26f7ea00002b912d7c00001ff6700000001d04d00000001a57d000000018ba7000000017c0100000001177a00000000cc9f00000000bbb300000000aa4400000000a2af0000000099b5000000006a54000000004d87000000004511000000003e67000000003a2d0000000038b50000000029e4000000001f77000000001d4b000000001b48000000001aa50000000019110000000010fa000000000bf1000000000a910000000009780000000009100000000008ca0000000006520000000005910000000005440000000004f10000000004ec0000000004ec0000000004d40000 else 0x8e37c440f80012e755c468001182dfcd600010dec35a58000fd170fe58000e46b4bd4000082f6e99400006d1f2000000064b96000000060dbd00000005aa1f000000051c4c00000002cc93000000027059000000024316000000022c8f0000000208e800000001d1fa00000000ff6b00000000de2f00000000ccf200000000c33000000000b5c400000000a224000000005b10000000004d260000000047290000000044a4000000003fd200000000381b000000001d840000000018de0000000016ab00000000151600000000134f0000000010d60000000009ec0000000008710000000007c60000000007780000000007270000000006c50000000006b10000 else if j<7 then 0x5bdbbcbc40000efa450210000bcb8ee810000a7d519a100007c19f92100007429f3a000006a9ae6c0000057ac9000000044b2f00000003cf7600000002a89e000000027c880000000247b100000002035300000001913200000001605900000000f86300000000e7db00000000d56a00000000b523000000008c9e000000007cb7000000005aa50000000053aa000000004ce20000000043600000000036c80000000030ea0000000020fc000000001edd000000001ba20000000016ee00000000112f000000000f22000000000c6c000000000b3a000000000a150000000008be00000000077d0000000006a70000000004db0000000004890000000004690000 else if j<8 then 0x161559221000034a400e800002a861a0700002242afcb00002102080900001cf2f88f00001929a6cf000013ed100000000fe7100000000d0f100000000cb9d00000000b4d6000000009cba0000000085a90000000067c90000000050cc000000004cba000000004403000000003c350000000031770000000028a500000000214b000000002091000000001d16000000001a1f0000000014d8000000001098000000000c38000000000b9a000000000a4f0000000009260000000007890000000006810000000005030000000004e700000000046e00000000041100000000038a0000000003130000000002c90000000002c70000000002c70000000002c70000 else 0xe76acdbd00001d3b10e000001b4d942000001aeaddd2000019397fd200000d62ef1c80000cdccbfc80000c0c980000000b5b380000000b33980000000a7918000000058818000000055658000000052f6800000004f1c800000004e6080000000480b8000000024d38000000023418000000022388000000020d8800000002062800000001d7d800000000e9c800000000df4800000000d8c800000000d15800000000caf800000000bca80000000068780000000063b80000000061f8000000005f08000000005c880000000055480000000029e80000000029780000000028a8000000002818000000002768000000002498000000002498000000002448000 else if j<13 then if j<11 then if j<10 then 0x31bf293c53000ad36bea0f80042c74cfff80042c74cfff800429a52660800429a526608004240e8583800412db980000018afb280000018afb280000018a48880000018a488800000188b73800000188b7380000008e12d80000008e12d80000008dea980000008dea980000008d46580000008d46580000002ec5f80000002ec5f80000002eb9780000002eb9780000002e90f80000002e90f80000000cc4380000000cc4380000000cc0380000000cc0380000000cb7380000000cb738000000033cf8000000033cf8000000033988000000033988000000033388000000033388000000007198000000007198000000007198000000007198000000006f58000 else 0x446ded05f000093816d43c0008f7a0fc3c0008650fff40000785c1ec0000052a6426000004c5d9243800032fb500000003180900000002e38b000000028e9900000001c92000000001a7c8000000013fdd00000001364b00000001233c00000000ff7100000000ab43000000009c2f000000006ff8000000006cea0000000065fd000000005bb100000000419d000000003cc8000000002b65000000002a3b0000000027bf0000000022cb0000000019180000000016d800000000105d000000001003000000000ed7000000000d110000000008950000000008110000000005af00000000059100000000056b0000000005250000000004450000000004030000 else if j<12 then 0x3ba7cf1698000870655bc80007c9755d500006b836c478000665878678000412288428000382968e680003345000000002f807000000028c76000000026fe3000000018234000000014e1f000000013cd500000001288500000000fd6d00000000f0a9000000008fa4000000007f300000000077e2000000006fe3000000006209000000005e0e000000003dd50000000035ce0000000032ee000000002fa80000000027d20000000025cd0000000015f1000000001251000000001119000000000fe8000000000dad000000000cc800000000083200000000078d00000000073100000000068000000000054000000000054000000000048500000000044f0000 else 0x19e50166480003b698c73400035f99aea40002d5fdd58400027e64274c000215f28d540001cbe3664c0001595800000001340000000000ff8800000000e2ed00000000c24600000000a5450000000083b000000000755e0000000065730000000057dc000000004aaf0000000040630000000034f2000000002ef0000000002797000000002395000000001e710000000019d400000000150e0000000012f0000000001100000000000e99000000000c30000000000ae50000000008f80000000007e20000000006ec0000000005ca0000000004d700000000042d00000000039b0000000003600000000003410000000003250000000002fb0000000002e10000 else if j<15 then if j<14 then 0x19d6a321480003e93be240000345932e68000284531a68000241c7e21800020d789c100001ae50781000017830000000013a7300000000f02400000000d85800000000c90100000000a99700000000a0e80000000086ba00000000687b000000005deb00000000553d0000000045a000000000422a0000000036a00000000029700000000024000000000020db000000001b050000000019cb00000000151500000000108c000000000f4c000000000de2000000000bc2000000000b4c00000000096700000000072600000000068800000000060d00000000050f0000000004cf0000000004360000000003ba0000000003a500000000038300000000037a0000 else 0x2f48aab0180007030c71bc00060045d0a40005aa2457b80005134205c80003b6e39e6400035acf71d400026e6200000002084500000001ecdb00000001b731000000013bda000000011d0f00000000e43000000000c14f00000000b5df000000009f79000000007b51000000006cf20000000052780000000046660000000041ce000000003b9d000000002971000000002474000000001ec00000000018c600000000174e000000001402000000000e86000000000c6b00000000095800000000084f0000000007930000000006e40000000005620000000004f200000000043f00000000037c00000000037000000000031c0000000002760000000002650000 else if j<16 then 0x3ae6b09e3800081a7bf690000809d6d6900007d35f3c900005abfcd8600004ea61a0d000040d2d1b580002c75100000002c22900000002b0fb00000001e2ce000000019d3300000001519000000000fea900000000fd4100000000f61500000000b24e0000000096aa000000007c9b000000005cfb000000005c53000000005991000000003e9b0000000033a1000000002907000000001fc8000000001f98000000001e080000000015280000000010ac000000000e24000000000b3e000000000ade000000000a7c0000000007f20000000006d900000000059c0000000003ff0000000003e70000000003b60000000002e00000000002870000000002570000 else if j<17 then 0x375b6851780009b0226d0000084132b6000004e1441c000004437df40000042841d12c0003f3b24d4c000380d700000002ef5400000001b9a50000000182c0000000017414000000016433000000015441000000011a9c00000000b3f0000000009372000000008e7100000000864c000000007ec6000000006af8000000003fdf0000000038240000000035e30000000033390000000031240000000028cd0000000019d900000000154900000000149b00000000139c000000001263000000000f380000000009ad0000000008070000000007b00000000007440000000006da0000000005890000000004060000000003ab0000000003870000000003850000 else 0x24b3b8912000053dd0f4800004bc7f04a00003f47cb0a000038c63f8a0000318822ea000029122c0200001db5600000001ad48000000016531000000013f2d000000011c0500000000ed7300000000c27800000000af3a0000000091ae0000000082c400000000748b000000005c02000000004a7a0000000043820000000037cc000000002e1d00000000291c00000000217d000000001c0f0000000019a10000000014da0000000012ab000000001049000000000ce5000000000b22000000000a490000000009050000000007970000000006690000000005590000000004c000000000044a0000000003b70000000003a100000000037700000000033b0000
  Nat.rec 0 (fun i b => b+ (((v >>> (48*i))%2^48) <<< (64*i))) 43
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000000 in
theorem passed:Verified sys G sch sp tab (boxes 3 28 41) 1 19 40:=by
  refine ⟨by decide,⟨badCode,14,?_⟩,?_,Machine.collectN 18 unitE,?_,?_,?_⟩
  · intro i e
    change i<8 at e
    interval_cases i <;> decide +kernel
  · decide +kernel
  · apply splitSum (k:=3) _ partitionE _ (by decide) (by decide)
    intro i h
    interval_cases i <;> decide +kernel
  · decide +kernel
  · decide +kernel
lemma long (three:Three) {D:ℕ} {u:ℤ} (d:D%24=11∨D%24=14)
    (h:lo≤energy D) (r:u%3≠0):∃ i:Frm D u,H i:=by
  apply key (by omega) h (by omega) r passed rfl rfl
  intro c e
  obtain ⟨w,g,k⟩:=Lane.primitive three (n:=D) (by omega)
  have p:10^8≤D:=by unfold energy lo at h;split at h <;> omega
  have l:lo≤4*D:=by unfold energy at h;split at h <;> omega
  have t:=Ham.Rows.lower k g (by omega) p (logLo (by exact_mod_cast l)) (e w k)
  simpa only [Ham.Rows.loss,if_neg (show D%3≠0 by omega),mul_one] using t
end EvenNet
end Beam
end PowerEight.Fan
namespace PowerEight
def Cone (n:ℕ) (s:ℤ):Prop :=
  ∃ A B W:ℤ,6*(n:ℤ)-s^2=2*A^2+3*B^2+6*W^2 ∧
    3 ∣ A+s∧B%2=s%2∧0 ≤ 2*A-s∧2*A-s ≤ 3*B
variable {t:ℤ}
lemma adjust {x:ℤ} (ht:t%3 ≠ 0) (hx:x%3 ≠ 0) :
    ∃ u:ℤ,u%3=t%3∧(u=x∨u= -x):=by
  by_cases h:x%3=t%3
  · exact ⟨x,h,Or.inl rfl⟩
  · exact ⟨-x,by omega,Or.inr rfl⟩
abbrev Shift (t:ℤ):=t=1∨t=2∨t=4
open Fan Fan.Beam Fan.Beam.EvenNet Fan.Beam.Levels
lemma angle_of_cross {a b e:ℤ} (h:a<0∧b>0∨a>0∧b<0)
    (ha:a%3≠0) (hb:b%3≠0) (he:e%3=0):Angle a b e:=by
  unfold Angle Pass
  omega
structure Frame (m t a b e:ℤ):Prop where
  norm:a^2+b^2+e^2=m
  a3:a%3=t%3
  b3:b%3=t%3
  e3:e%3=0
theorem cone_of_pass {n:ℕ} {t X Y Z:ℤ} (ht:Shift t)
    (hN:X^2+Y^2+Z^2=6*(n:ℤ)-t^2)
    (hyz:Y%2=Z%2) (hx:X%2=t%2)
    (hd:(Y-Z)%3=t%3) (hs:(X+Y+Z)%3=0)
    (hp:Pass (Y-Z) (X+Y+Z)):Cone n t:=by
  let A:=(Y-Z)/2
  let B:=(X+Y+Z)/3
  let W:=(Y+Z-2*X)/6
  have ha:2*A=Y-Z:=by unfold A;omega
  have hb:3*B=X+Y+Z:=by unfold B;omega
  have hw:6*W=Y+Z-2*X:=by unfold W;omega
  have hl:t≤Y-Z:=by
    unfold Pass at hp
    rcases ht with rfl|rfl|rfl <;> omega
  have hab:|B|=B ∨ |B|= -B:=abs_choice B
  have hpos:=abs_nonneg B
  refine ⟨A,|B|,W,?_,by omega,by omega,by omega,?_⟩
  · rw [sq_abs,← hN]
    have hX:X=B-2*W:=by omega
    have hY:Y=A+B+W:=by omega
    have hZ:Z= -A+B+W:=by omega
    rw [hX,hY,hZ]
    ring
  · unfold Pass at hp
    rcases ht with rfl|rfl|rfl <;> omega
theorem cone_of_angle {n:ℕ} {t a b e:ℤ} (hn:n%2=0) (ht:Shift t)
    (h:Frame (6*(n:ℤ)-t^2) t a b e)
    (good:Angle a b e):Cone n t:=by
  obtain ⟨he,ha,hb,hc⟩:=h
  have par:a%2=t%2∧b%2=t%2∧e%2=t%2:=by
    clear ha hb hc ht good
    have p:=sq_four a
    have q:=sq_four b
    have r:=sq_four e
    have s:=sq_four t
    have res:a%2+b%2+e%2+t%2=0∨a%2+b%2+e%2+t%2=4:=by omega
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
lemma best {D:ℕ} {u:ℤ} (d:D%24=11∨D%24=14)
    (h:lo≤energy D) (r:u%3≠0):∃ a b e:ℤ,
    Frame D u a b e∧Angle a b e:=by
  obtain ⟨⟨v,g,k⟩,l⟩:=long OMAmo302465R1H1Legendre.legendre_three_squares d h r
  rw [idn] at g
  simp only [N,dot] at g
  exact ⟨v.x,v.y,v.z,⟨by simpa only [sq] using g,k.1,k.2.1,k.2.2⟩,l⟩
def Grit (D:ℕ) (t:ℤ):=∃ a b e:ℤ,Frame D t a b e∧Angle a b e
lemma twice {a b e:ℤ} (p:Angle a b e):Angle (2*a) (2*b) (2*e):=by
  unfold Angle Pass at *
  rcases p with h|h|h|h|h|h
  · left;omega
  · right;left;omega
  · right;right;left;omega
  · right;right;right;left;omega
  · right;right;right;right;left;omega
  · right;right;right;right;right;omega
def Outside (a b e:ℤ):Prop :=
  (0<a∧0<b ∧
    ((a<e∧b<e)∨(a< -e∧b< -e) ∨
      (2*e<a∧2*e<b ∧ -2*e<a ∧ -2*e<b∧a<2*b∧b<2*a))) ∨
  (a<0∧b<0∧e< -2*a∧e< -2*b∧2*a<e∧2*b<e ∧
    (e< -a∨e< -b)∧(a<e∨b<e))
lemma outside_of_fail {m t a b e:ℤ} (ht:t%3≠0)
    (f:Frame m t a b e) (h:¬Angle a b e):Outside a b e:=by
  obtain ⟨_,ha,hb,he⟩:=f
  have hx:a>0∧b>0∨a<0∧b<0:=by
    by_contra nh
    exact h (angle_of_cross (by omega) (by omega) (by omega) he)
  unfold Outside
  unfold Angle Pass at h
  rcases hx with h1|h1
  · left; omega
  · right; omega
lemma out_symm {a b e:ℤ} (h:Outside a b e):Outside b a e:=by
  unfold Outside at *
  omega
lemma out_neg {a b e:ℤ} (h:Outside a b e):Outside a b (-e):=by
  unfold Outside at *
  omega
lemma out_scale {a b e:ℤ} (h:Outside a b e):Outside (5*a) (5*b) (5*e):=by
  unfold Outside at *
  omega
lemma out_opp {a b e:ℤ} (h:Outside a b e)
    (h1:Outside (5*a) (-4*b+3*e) (3*b+4*e)) :
    b > 0∧a > 0∧e>a∧3*e>4*b:=by
  unfold Outside at *
  omega
lemma out_excl {a b e:ℤ} (h:Outside a b e)
    (h1:Outside (5*a) (-4*b+3*e) (3*b+4*e))
    (h3:Outside (3*a-4*b) (-4*a-3*b) (5*e) ∨
          Outside (3*b-4*a) (-4*b-3*a) (5*e)):False:=by
  obtain ⟨u,v,w,x⟩:=out_opp h h1
  unfold Outside at h3
  omega
variable {m t a b e:ℤ}
lemma Frame.symm (h:Frame m t a b e):Frame m t b a e :=
  ⟨by rw [add_comm (b^2)];exact h.norm,h.b3,h.a3,h.e3⟩
lemma Frame.neg (h:Frame m t a b e):Frame m t a b (-e) :=
  ⟨by rw [neg_sq];exact h.norm,h.a3,h.b3,by have:=h.e3;omega⟩
lemma Frame.flip (h:Frame m t a b e) (r:5 ∣ e-3*b) :
    ∃ y z,Frame m t a y z∧5*y= -4*b+3*e∧5*z=3*b+4*e:=by
  obtain ⟨u,hu⟩:=r
  obtain ⟨hn,ha,hb,he⟩:=h
  have hh:e=3*b+5*u:=by omega
  refine ⟨b+3*u,e-u,⟨?_,ha,by omega,?_⟩,by omega,by omega⟩
  · rw [← hn,hh]
    ring
  · omega
lemma Frame.turn (h:Frame m t a b e) (r:5 ∣ b-2*a) :
    ∃ x y,Frame m t x y e∧5*x=3*a-4*b∧5*y= -4*a-3*b:=by
  obtain ⟨u,hu⟩:=r
  obtain ⟨hn,ha,hb,he⟩:=h
  have hh:b=2*a+5*u:=by omega
  refine ⟨-a-4*u,-2*a-3*u,⟨?_,?_,?_,he⟩,by omega,by omega⟩
  · rw [← hn,hh]
    ring
  · omega
  · omega
def Blocked (m t:ℤ):=∀ a b e,Frame m t a b e → Outside a b e
lemma Blocked.fl (no:Blocked m t) (f:Frame m t a b e) (r:5 ∣ e-3*b) :
    Outside (5*a) (-4*b+3*e) (3*b+4*e):=by
  obtain ⟨y,z,g,h,k⟩:=f.flip r
  rw [← h,← k]
  exact out_scale (no _ _ _ g)
lemma Blocked.tr (no:Blocked m t) (f:Frame m t a b e) (r:5 ∣ b-2*a) :
    Outside (3*a-4*b) (-4*a-3*b) (5*e):=by
  obtain ⟨x,y,g,h,k⟩:=f.turn r
  rw [← h,← k]
  exact out_scale (no _ _ _ g)
lemma orient {x y z:ℤ} (hm:m%3=2) (ht:t%3≠0)
    (hn:x^2+y^2+z^2=m) :
    ∃ u v w,Frame m t u v w∧∀ d:ℤ,d ∣ u → d ∣ v → d ∣ w → d ∣ x:=by
  have aux (i j k:ℤ) (hi:i%3≠0) (hj:j%3≠0) (hk:k%3=0)
      (he:i^2+j^2+k^2=m) (hx:x=i∨x=j∨x=k) :
      ∃ u v w,Frame m t u v w∧∀ d:ℤ,d ∣ u → d ∣ v → d ∣ w → d ∣ x:=by
    obtain ⟨u,p,h⟩:=adjust ht hi
    obtain ⟨v,q,g⟩:=adjust ht hj
    refine ⟨u,v,k,⟨?_,p,q,hk⟩,?_⟩
    · rcases h with rfl|rfl <;> rcases g with rfl|rfl <;> simpa only [neg_sq] using he
    · intro d hu hv hw
      have di:d ∣ i:=by rcases h with rfl|rfl <;> simpa using hu
      have dj:d ∣ j:=by rcases g with rfl|rfl <;> simpa using hv
      rcases hx with h|h|h <;> rw [h] <;> assumption
  have h:(x%3≠0∧y%3≠0∧z%3=0) ∨
      (y%3≠0∧z%3≠0∧x%3=0)∨(z%3≠0∧x%3≠0∧y%3=0):=by
    have:=sq_three x
    have:=sq_three y
    have:=sq_three z
    omega
  rcases h with ⟨u,v,w⟩|⟨u,v,w⟩|⟨u,v,w⟩
  · exact aux x y z u v w hn (.inl rfl)
  · exact aux y z x u v w (by linarith only [hn]) (.inr (.inr rfl))
  · exact aux z x y u v w (by linarith only [hn]) (.inr (.inl rfl))
namespace Eleven
lemma alternate {p:ℕ} (hp:p.Prime) (ho:p ≠ 2) :
    ∃ x y z:ℤ,x^2+y^2+z^2=11*(p:ℤ)^2∧¬ (p:ℤ) ∣ x:=by
  obtain ⟨a,b,c,d,eq,nd⟩:=qpick hp ho
  let X (s:ℤ):=diag a b c d*s+2*(b*c-a*d)+6*(b*d+a*c)
  let Y (s:ℤ):=2*(b*c+a*d)*s+diag a c b d+6*(c*d-a*b)
  let Z (s:ℤ):=2*(b*d-a*c)*s+2*(c*d+a*b)+3*diag a d b c
  have hh (s:ℤ):X s ^ 2+Y s ^ 2+Z s ^ 2=(s^2+10)*(p:ℤ)^2:=by
    rw [← eq]
    simp only [X,Y,Z,diag]; ring
  by_contra! no
  have h1:=no (X 1) (Y 1) (Z 1) (by rw [hh]; norm_num)
  have h2:=no (X (-1)) (Y (-1)) (Z (-1)) (by rw [hh]; norm_num)
  have hd:(p:ℤ) ∣ 2*diag a b c d:=by
    rw [show 2*diag a b c d=X 1-X (-1) by unfold X; ring]
    exact dvd_sub h1 h2
  have e:=((iPrime hp).dvd_or_dvd hd).resolve_right nd
  have le:=Nat.le_of_dvd (by decide:0<2) (show p ∣ 2 by exact_mod_cast e)
  have:=hp.two_le
  omega
end Eleven
def SplitFive (m:ℤ):=(m:ZMod 5)=1∨(m:ZMod 5)= -1
def Side (a b e:ℤ):=5 ∣ e-3*a∨5 ∣ e-3*b
def PairTurn (a b:ℤ):=5 ∣ b-2*a∨5 ∣ a-2*b
lemma Frame.walk (ht:t%3≠0) (f:Frame m t a b e) :
    ∃ s:ℤ,3*s=2*(a-b+e) ∧
      (Frame m t (a-s) (b+s) (s-e) ∨
       Frame m t (e-s) (s-a) (b+s) ∨
       Frame m t (-b-s) (s-e) (s-a)):=by
  obtain ⟨h,ha,hb,he⟩:=f
  let s:=2*((a-b+e)/3)
  have hs:3*s=2*(a-b+e):=by unfold s;omega
  have n:(a-s)^2+(b+s)^2+(s-e)^2=m:=by
    linear_combination h+s*hs
  have q:s%3=0∨s%3=(-b)%3∨s%3=a%3:=by
    have:t%3=1∨t%3=2:=by omega
    omega
  refine ⟨s,hs,?_⟩
  rcases q with q|q|q
  · exact .inl ⟨n,by omega,by omega,by omega⟩
  · exact .inr (.inl ⟨by linarith only [n],by omega,by omega,by omega⟩)
  · exact .inr (.inr ⟨by linarith only [n],by omega,by omega,by omega⟩)
lemma Blocked.plus (no:Blocked m t) (f:Frame m t a b e) (r:5 ∣ e-3*b) :
    b>0∧a>0∧e>a∧3*e>4*b :=
  out_opp (no _ _ _ f) (no.fl f r)
set_option maxHeartbeats 1500000 in
lemma Blocked.notTurn (ht:t%3≠0) (no:Blocked m t) (f:Frame m t a b e)
    (h:5 ∣ e) (r:5 ∣ b-2*a):False:=by
  have p:=no _ _ _ f
  have q:=no.tr f r
  obtain ⟨s,hs,H|H|H⟩:=f.walk ht
  · have k:=no.plus H.neg (by omega)
    unfold Outside at p q
    omega
  · have k:=no.plus H.symm.neg (by omega)
    unfold Outside at p q
    omega
  · have u:=no _ _ _ H
    have v:=no.tr H.symm (by omega)
    unfold Outside at p q u v
    omega
structure Rigid (m t:ℤ):Prop where
  nonzero:t%3≠0
  plus:∀ {a b e},Frame m t a b e → 5 ∣ e-3*b →
    0<a∧0<b∧b<e∧¬PairTurn a b
  notTurn:t%3≠0 → ∀ {a b e},Frame m t a b e → 5 ∣ e → 5 ∣ b-2*a → False
lemma Rigid.side (no:Rigid m t) (f:Frame m t a b e) (hs:Side a b e) :
    0<e∧¬PairTurn a b:=by
  rcases hs with h|h
  · obtain ⟨_,u,v,w⟩:=no.plus f.symm h
    exact ⟨by omega,fun s => w (Or.symm s)⟩
  · obtain ⟨_,u,v,w⟩:=no.plus f h
    exact ⟨by omega,w⟩
lemma Blocked.side (no:Blocked m t) (f:Frame m t a b e) (hs:Side a b e) :
    0<e∧¬PairTurn a b:=by
  have aux {a b:ℤ} (h:Frame m t a b e) (r:5 ∣ e-3*b):0<e∧¬PairTurn a b:=by
    have g:=no.fl h r
    have o:=no _ _ _ h
    refine ⟨by have:=out_opp o g;omega,?_⟩
    rintro (u|u)
    · exact out_excl o g (.inl (no.tr h u))
    · exact out_excl o g (.inr (no.tr h.symm u))
  rcases hs with h|h
  · have H:=aux f.symm h
    exact ⟨H.1,fun u => H.2 (Or.symm u)⟩
  · exact aux f h
lemma Blocked.rigid (no:Blocked m t) (ht:t%3≠0):Rigid m t where
  nonzero:=ht
  notTurn:=fun h _ _ _ f => no.notTurn h f
  plus:=by
    intro a b e f r
    obtain ⟨u,v,_,w⟩:=no.plus f r
    exact ⟨v,u,by omega,(no.side f (.inr r)).2⟩
lemma mod5_cases (sp:SplitFive m) (f:Frame m t a b e) :
    (5 ∣ a∧5 ∣ b) ∨
    (5 ∣ a-b∧(5 ∣ e-3*a∨5 ∣ -e-3*a)) ∨
    (Side a b e∧Side a b (-e)) ∨
    ((Side a b e∨Side a b (-e))∧PairTurn a b):=by
  have table:∀ x y z:ZMod 5,
      x^2+y^2+z^2=1∨x^2+y^2+z^2= -1 →
      (x=0∧y=0)∨(x=y∧(z=3*x ∨ -z=3*x)) ∨
      ((z=3*x∨z=3*y)∧(-z=3*x ∨ -z=3*y)) ∨
      (((z=3*x∨z=3*y)∨(-z=3*x ∨ -z=3*y))∧(y=2*x∨x=2*y)):=by
    decide +kernel
  have h:=table a b e (by unfold SplitFive at sp;rw [← f.norm] at sp;push_cast at sp;exact sp)
  have dvd5 (x:ℤ):5 ∣ x ↔ (x:ZMod 5)=0:=(ZMod.intCast_zmod_eq_zero_iff_dvd x 5).symm
  simp only [Side,PairTurn,dvd5,Int.cast_sub,
    Int.cast_neg,Int.cast_mul,Int.cast_ofNat,sub_eq_zero]
  exact h
lemma Rigid.both (no:Rigid m t) (sp:SplitFive m) (f:Frame m t a b e) :
    (5 ∣ a∧5 ∣ b) ∨
    (5 ∣ a-b∧(5 ∣ e-3*a∨5 ∣ -e-3*a)):=by
  rcases mod5_cases sp f with h|h|⟨p,q⟩|⟨p|p,q⟩
  · exact .inl h
  · exact .inr h
  · have:=(no.side f p).1
    have:=(no.side f.neg q).1
    omega
  · exact False.elim ((no.side f p).2 q)
  · exact False.elim ((no.side f.neg p).2 q)
theorem Rigid.deep (no:Rigid m t) (sp:SplitFive m) (k:ℕ) :
    ∀ {x y z},Frame m t x y z → (5:ℤ)^k ∣ x-y:=by
  induction k with
  | zero => simp
  | succ k ih =>
    intro x y z f
    have lift {u v w} (g:Frame m t u v w):(5:ℤ)^(k+1) ∣ 5*(u-v):=by
      rw [pow_succ']
      exact mul_dvd_mul_left _ (ih g)
    have turn {u v w} (g:Frame m t u v w) (p:5 ∣ u) (q:5 ∣ v) :
        (5:ℤ)^(k+1) ∣ 7*u-v:=by
      obtain ⟨r,s,g',hr,hs⟩:=g.turn (by omega)
      rw [show 7*u-v=5*(r-s) by omega]
      exact lift g'
    have both {w:ℤ} (g:Frame m t x y w) (p:5 ∣ x-y) (q:5 ∣ w-3*x) :
        (5:ℤ)^(k+1) ∣ x-y:=by
      obtain ⟨r,s,g',hr,_⟩:=g.flip (by omega)
      obtain ⟨u,v,g'',hu,_⟩:=g.symm.flip q
      have hd:=dvd_sub (lift g') (lift g'')
      rwa [show 5*(x-r)-5*(y-u)=x-y by omega] at hd
    rcases no.both sp f with ⟨p,q⟩|⟨p,q|q⟩
    · have h:=dvd_sub (turn f p q) (turn f.symm q p)
      have r:=dvd_sub (dvd_mul_of_dvd_right h 2) (dvd_mul_of_dvd_right (lift f) 3)
      rwa [show 2*(7*x-y-(7*y-x))-3*(5*(x-y))=x-y by ring] at r
    · exact both f p q
    · exact both f.neg p q
lemma Rigid.eq (no:Rigid m t) (sp:SplitFive m) (f:Frame m t a b e):a=b:=by
  by_contra ne
  have hd:=no.deep sp (a-b).natAbs f
  have he:=Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr ne)) (Int.natAbs_dvd_natAbs.mpr hd)
  rw [Int.natAbs_pow] at he
  exact (Nat.not_le_of_gt (lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_left (by decide:2 ≤ (5:ℤ).natAbs) (a-b).natAbs))) he
lemma Rigid.axis (no:Rigid m t) (sp:SplitFive m) (f:Frame m t a b e) :
    a=b∧(e=3*a∨e= -3*a)∧0<a∧m=11*a^2:=by
  have h:=no.eq sp f
  subst b
  have diag {z} (g:Frame m t a a z) (p:5 ∣ z-3*a):z=3*a∧0<a:=by
    obtain ⟨x,y,hx,q,_⟩:=g.flip p
    have:=no.eq sp hx
    have:=(no.side g (Or.inl p)).1
    omega
  rcases no.both sp f with ⟨p,_⟩|⟨_,p|p⟩
  · obtain ⟨x,y,hx,q,r⟩:=f.turn (by omega)
    have:=no.eq sp hx
    have h0:=no.nonzero
    have h1:=f.a3
    omega
  · obtain ⟨r,v⟩:=diag f p
    exact ⟨rfl,Or.inl r,v,by rw [← f.norm,r];ring⟩
  · obtain ⟨r,v⟩:=diag f.neg p
    have u:e= -3*a:=by omega
    exact ⟨rfl,Or.inr u,v,by rw [← f.norm,u];ring⟩
lemma Rigid.noOdd (no:Rigid m t) (sp:SplitFive m) (hm:m%3=2)
    (ht:t%3≠0) (f:Frame m t a b e) {p:ℕ}
    (hp:p.Prime) (ho:p≠2) (hd:(p:ℤ) ∣ a):False:=by
  obtain ⟨_,_,ha,hma⟩:=no.axis sp f
  obtain ⟨r,hr⟩:=hd
  have h0:r≠0:=by intro h; rw [h,mul_zero] at hr;omega
  obtain ⟨x,y,z,hn,hx⟩:=Eleven.alternate hp ho
  have hEq:(x*r)^2+(y*r)^2+(z*r)^2=m:=by
    rw [hma,hr]
    linear_combination r^2*hn
  obtain ⟨u,v,w,g,hg⟩:=orient hm ht hEq
  obtain ⟨huv,hw,hu,hmu⟩:=no.axis sp g
  have h:a=u:=by
    have eq:a^2=u^2:=by linarith only [hma,hmu]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e|e <;> omega
  have hu':a ∣ u:=h ▸ dvd_refl _
  have hv':a ∣ v:=huv ▸ hu'
  have hw':a ∣ w:=by
    rcases hw with h|h <;> rw [h] <;> exact dvd_mul_of_dvd_right hu' _
  obtain ⟨j,hj⟩:=hg a hu' hv' hw'
  apply hx
  refine ⟨j,mul_right_cancel₀ h0 ?_⟩
  rw [hj,hr]
  ring
lemma Rigid.small (no:Rigid m t) (sp:SplitFive m) (hm:m%3=2)
    (ht:t%3≠0) (f:Frame m t a b e) (hn:¬16 ∣ m):a=1∨a=2:=by
  obtain ⟨_,_,ha,hma⟩:=no.axis sp f
  have not4:¬4 ∣ a:=by
    rintro ⟨r,h⟩
    exact hn ⟨11*r^2,by rw [hma,h];ring⟩
  by_contra h
  have oddFactor (d:ℕ) (hd:(d:ℤ) ∣ a) (ho:¬2 ∣ d) (h1:d≠1):False:=by
    obtain ⟨p,hp,hdp⟩:=Nat.exists_prime_and_dvd h1
    exact no.noOdd sp hm ht f hp (by rintro rfl;exact ho hdp)
      (dvd_trans (by exact_mod_cast hdp) hd)
  by_cases even:2 ∣ a
  · exact oddFactor (a.toNat/2) ⟨2,by omega⟩ (by omega) (by omega)
  · exact oddFactor a.toNat ⟨1,by omega⟩ (by omega) (by omega)
lemma existence (three:Three) {n:ℕ} (hn:n%16=10) (ht:Shift t) :
    ∃ a b e,Frame (6*(n:ℤ)-t^2) t a b e:=by
  let m:=6*(n:ℤ)-t^2
  have h0:0 ≤ m:=by unfold m;rcases ht with rfl|rfl|rfl <;> norm_num <;> omega
  have hm:m%3=2:=by unfold m;rcases ht with rfl|rfl|rfl <;> norm_num <;> omega
  have h3:t%3≠0:=by rcases ht with rfl|rfl|rfl <;> decide
  have ex:∀ i j:ℕ,m.toNat ≠ 4^i*(8*j+7):=by
    rintro (_|_|i) j he
    · rw [pow_zero,one_mul] at he
      unfold m at he
      rcases ht with rfl|rfl|rfl <;> norm_num at he <;> omega
    · rw [pow_one] at he
      unfold m at he
      rcases ht with rfl|rfl|rfl <;> norm_num at he <;> omega
    · have h16:16 ∣ m.toNat:=⟨4^i*(8*j+7),by rw [he,pow_add];ring⟩
      unfold m at h16
      rcases ht with rfl|rfl|rfl <;> norm_num at h16 <;> omega
  obtain ⟨x,y,z,h⟩:=three _ ex
  have hz:(x:ℤ)^2+y^2+z^2=m:=by
    conv_rhs => rw [← Int.toNat_of_nonneg h0]
    exact_mod_cast h
  obtain ⟨a,b,e,f,_⟩:=orient hm h3 hz
  exact ⟨a,b,e,f⟩
theorem shifted_five (three:Three) {n:ℕ} (hn:n%16=10) (ht:Shift t)
    (sp:SplitFive (6*(n:ℤ)-t^2)):Cone n t:=by
  have h3:t%3≠0:=by rcases ht with rfl|rfl|rfl <;> decide
  obtain ⟨a,b,e,f⟩:=existence three hn ht
  by_contra h
  have no:Blocked (6*(n:ℤ)-t^2) t:=fun _ _ _ g =>
    outside_of_fail h3 g (fun hx => h (cone_of_angle (by omega) ht g hx))
  have hm:(6*(n:ℤ)-t^2)%3=2:=by rcases ht with rfl|rfl|rfl <;> norm_num <;> omega
  have h16:¬16 ∣ 6*(n:ℤ)-t^2:=by rcases ht with rfl|rfl|rfl <;> norm_num <;> omega
  have sm:=(no.rigid h3).small sp hm h3 f h16
  have he:=((no.rigid h3).axis sp f).2.2.2
  have ha:=f.a3
  rcases ht with rfl|rfl|rfl <;> rcases sm with rfl|rfl <;> norm_num at he ha <;> omega
lemma Rigid.ramRec (no:Rigid m t) (ht:t%3≠0) (f:Frame m t a b e)
    (h:5 ∣ a) (r:5 ∣ e-3*b) :
    ∃ x y z u v w,Frame m t x y z∧5 ∣ x∧5 ∣ z-3*y ∧
      Frame m t u v w∧5 ∣ u∧5 ∣ w-3*v ∧
      3*((x-y)+(u-v)) = -5*(a-b):=by
  have hp:=no.plus f r
  obtain ⟨s,hs,H|H|H⟩:=f.walk ht
  · exact (no.notTurn ht H (by omega) (by omega)).elim
  · obtain ⟨l,hl,G|G|G⟩:=f.neg.walk ht
    · have:=no.plus G.symm.neg (by omega)
      omega
    · exact (no.notTurn ht G.symm (by omega) (by omega)).elim
    · exact ⟨_,_,_,_,_,_,H,by omega,by omega,G.neg,by omega,by omega,by omega⟩
  · have:=no.plus H.symm (by omega)
    omega
theorem Rigid.ramDeep (no:Rigid m t) (ht:t%3≠0) (k:ℕ) :
    ∀ {a b e},Frame m t a b e → 5 ∣ a → 5 ∣ e-3*b → (3:ℤ)^k ∣ a-b:=by
  induction k with
  | zero => simp
  | succ k ih =>
    intro a b e f h r
    obtain ⟨x,y,z,u,v,w,g,hx,hz,p,hu,hw,he⟩:=no.ramRec ht f h r
    have q:=mul_dvd_mul_left (3:ℤ) (dvd_add (ih g hx hz) (ih p hu hw))
    have i:=mul_dvd_mul_left (3:ℤ) (ih f h r)
    rw [he] at q
    rw [pow_succ']
    have j:=dvd_add q (dvd_mul_of_dvd_right i 2)
    rwa [show -5*(a-b)+2*(3*(a-b))=a-b by ring] at j
lemma Rigid.noRam (no:Rigid m t) (ht:t%3≠0) (f:Frame m t a b e)
    (h:5 ∣ a) (r:5 ∣ e-3*b):False:=by
  have ne:a≠b:=by
    rintro rfl
    exact no.notTurn ht f (by omega) (by omega)
  have hd:=no.ramDeep ht (a-b).natAbs f h r
  have he:=Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr ne)) (Int.natAbs_dvd_natAbs.mpr hd)
  rw [Int.natAbs_pow] at he
  exact (Nat.not_le_of_gt (lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_left (by decide:2 ≤ (3:ℤ).natAbs) (a-b).natAbs))) he
lemma Rigid.coprime (no:Rigid m t) (ht:t%3≠0) (f:Frame m t a b e) :
    (m:ZMod 5)≠0:=by
  intro hm
  have table:∀ x y z:ZMod 5,x^2+y^2+z^2=0 →
      (x=0∧(z=3*y ∨ -z=3*y))∨(y=0∧(z=3*x ∨ -z=3*x)) ∨
      (z=0∧(y=2*x∨x=2*y)):=by decide +kernel
  have hm':(5 ∣ a∧(5 ∣ e-3*b∨5 ∣ -e-3*b))∨(5 ∣ b∧(5 ∣ e-3*a∨5 ∣ -e-3*a)) ∨
      (5 ∣ e∧(5 ∣ b-2*a∨5 ∣ a-2*b)):=by
    have dvd5 (x:ℤ):5 ∣ x ↔ (x:ZMod 5)=0:=(ZMod.intCast_zmod_eq_zero_iff_dvd x 5).symm
    simp only [dvd5,Int.cast_sub,Int.cast_neg,Int.cast_mul,Int.cast_ofNat,sub_eq_zero]
    exact table a b e (by rw [← f.norm] at hm;push_cast at hm;exact hm)
  rcases hm' with ⟨p,q|q⟩|⟨p,q|q⟩|⟨p,q|q⟩
  · exact no.noRam ht f p q
  · exact no.noRam ht f.neg p q
  · exact no.noRam ht f.symm p q
  · exact no.noRam ht f.symm.neg p q
  · exact no.notTurn ht f p q
  · exact no.notTurn ht f.symm p q
theorem shifted_ram (three:Three) {n:ℕ} (hn:n%16=10) (ht:Shift t)
    (sp:((6*(n:ℤ)-t^2:ℤ):ZMod 5)=0):Cone n t:=by
  have h3:t%3≠0:=by rcases ht with rfl|rfl|rfl <;> decide
  obtain ⟨a,b,e,f⟩:=existence three hn ht
  by_contra h
  have no:Blocked (6*(n:ℤ)-t^2) t:=fun _ _ _ g =>
    outside_of_fail h3 g (fun hx => h (cone_of_angle (by omega) ht g hx))
  exact (no.rigid h3).coprime h3 f sp
namespace Wide
def Five (m:ℤ):=(m:ZMod 5)=0∨SplitFive m
end Wide
namespace Bits
def band (f:Nat → Nat) (n:Nat):Nat:=Nat.rec 0 (fun i b => b ||| f i) n
def block (n:Nat):=(1 <<< n) - (1:Nat)
theorem hit {f:ℕ → ℕ} {n j:ℕ} (h:(band f n).testBit j=true) :
    ∃ i < n,(f i).testBit j=true:=by
  induction n with
  | zero => simp [band] at h
  | succ n ih =>
    change (band f n ||| f n).testBit j=true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨i,hi,e⟩:=ih h
      exact ⟨i,by omega,e⟩
    · exact ⟨n,by omega,h⟩
theorem moved {s d i:ℕ} (h:(s <<< d).testBit i=true) :
    d ≤ i∧s.testBit (i-d)=true:=by
  simpa only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] using h
theorem singleton_hit {i j:ℕ} (h:((1:ℕ) <<< i).testBit j=true):i=j:=by
  obtain ⟨h1,h2⟩:=moved h
  rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h2
  omega
lemma block_hit {mask width i:ℕ} (h:mask &&& block width=block width) (hi:i < width) :
    mask.testBit i=true:=by
  have h1:=congrArg (fun x:ℕ => x.testBit i) h
  have hb:(block width).testBit i=true:=by
    rw [block,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact hi
  rwa [Nat.testBit_and,hb,Bool.and_true] at h1
def form (r d k:ℕ):=r+d*k
def bump (r d k m:ℕ):=band (fun i => m <<< (form r d i ^ 2 / 24)) k
lemma bumped {r d k m j:ℕ} (hd:6∣d) (ok:d=12∨r%2=1∧d=6)
    (h:(bump r d k m).testBit j=true) :
    ∃ x t:ℕ,x%3=r%3∧x^2+24*t=24*j+r^2%24∧m.testBit t=true:=by
  obtain ⟨i,_,p⟩:=hit h
  obtain ⟨l,g⟩:=moved p
  refine ⟨form r d i,_,?_,?_,g⟩
  · unfold form
    rcases ok with rfl|⟨_,rfl⟩ <;> omega
  · have w:form r d i ^ 2 %24=r^2%24:=by
      unfold form
      rcases ok with rfl|⟨u,rfl⟩
      · rw [show (r+12*i)^2=r^2+24*(r*i+6*i^2) by ring,Nat.add_mul_mod_self_left]
      · obtain ⟨v,rfl⟩:∃ v,r=2*v+1:=⟨r/2,by omega⟩
        obtain ⟨w,p⟩:∃ w,i*(i+1)=2*w :=
          ⟨i*(i+1)/2,by have:=Nat.even_mul_succ_self i;rw [even_iff_two_dvd] at this;omega⟩
        rw [show (2*v+1+6*i)^2=(2*v+1)^2+24*(v*i+i^2+w) by nlinarith,
          Nat.add_mul_mod_self_left]
    omega
def planC (x d y e z f:ℕ) :=
  bump x d (3276/d) (bump y e (3276/e) (bump z f (3276/f) 1))
    <<< ((x^2%24+y^2%24+z^2%24)/24)
def Crossed (D:ℕ):=∃ x y z:ℕ,x%3=2∧y%3=1∧z%3=0∧x^2+y^2+z^2=D
abbrev Step (x d:ℕ):=6∣d∧(d=12∨x%2=1∧d=6)
lemma crossed {x d y e z f j D:ℕ} (a:Step x d) (b:Step y e) (c:Step z f)
    (l:x%3=2∧y%3=1∧z%3=0)
    (u:(x^2%24+y^2%24+z^2%24)%24=D%24)
    (q:D/24=j) (p:(planC x d y e z f).testBit j=true):Crossed D:=by
  obtain ⟨le,v⟩:=moved p
  obtain ⟨X,r,hx,x1,g⟩:=bumped a.1 a.2 v
  obtain ⟨Y,s,hy,y1,g⟩:=bumped b.1 b.2 g
  obtain ⟨Z,t,hz,z1,g⟩:=bumped c.1 c.2 g
  rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at g
  exact ⟨X,Y,Z,hx.trans l.1,hy.trans l.2.1,hz.trans l.2.2,by omega⟩
def miss11:=(1:ℕ) ||| (1 <<< 2) ||| (1 <<< 9) ||| (1 <<< 13) ||| (1 <<< 18) ||| (1 <<< 39) ||| (1 <<< 43)
def miss14:=(1:ℕ) <<< 1 ||| (1 <<< 22)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma slice11:(planC 5 6 1 6 3 6 ||| miss11) &&& block 420000=block 420000:=by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
lemma slice14:(planC 2 12 1 6 3 6 ||| planC 5 6 10 12 3 6 ||| planC 5 6 1 6 6 12 ||| miss14)
    &&& block 420000=block 420000:=by
  decide +kernel
lemma short {D:ℕ} (b:D<10000000) (k:D%24=11∨D%24=14):Crossed D ∨
    D=11∨D=59∨D=227∨D=323∨D=443∨D=947∨D=1043∨D=38∨D=542:=by
  have hd:D/24<420000:=by omega
  rcases k with k|k
  · have e:=block_hit slice11 hd
    rw [Nat.testBit_or,Bool.or_eq_true] at e
    rcases e with e|e
    · exact Or.inl (crossed (by decide) (by decide) (by decide) (by decide) (by rw [k];decide) rfl e)
    right
    simp only [miss11,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_one_eq_true_iff_self_eq_zero] at e
    rcases e with (((((e|e)|e)|e)|e)|e)|e
    · omega
    all_goals have:=singleton_hit e;omega
  · have e:=block_hit slice14 hd
    simp only [Nat.testBit_or,Bool.or_eq_true] at e
    rcases e with ((e|e)|e)|e
    · exact Or.inl (crossed (by decide) (by decide) (by decide) (by decide) (by rw [k];decide) rfl e)
    · exact Or.inl (crossed (by decide) (by decide) (by decide) (by decide) (by rw [k];decide) rfl e)
    · exact Or.inl (crossed (by decide) (by decide) (by decide) (by decide) (by rw [k];decide) rfl e)
    right
    rw [miss14,Nat.testBit_or,Bool.or_eq_true] at e
    rcases e with e|e <;> have:=singleton_hit e <;> omega
end Bits
lemma crossG {D:ℕ} {u:ℤ} (s:u=1∨u=2) (a:Bits.Crossed D):Grit D u:=by
  obtain ⟨x,y,z,p,q,r,h⟩:=a
  have g:(x:ℤ)^2+y^2+z^2=D:=by exact_mod_cast h
  rcases s with rfl|rfl
  · exact ⟨-x,y,z,⟨by rw [neg_sq];exact g,by omega,by omega,by omega⟩,
      angle_of_cross (by omega) (by omega) (by omega) (by omega)⟩
  · exact ⟨x,-y,z,⟨by rw [neg_sq];exact g,by omega,by omega,by omega⟩,
      angle_of_cross (by omega) (by omega) (by omega) (by omega)⟩
def UseD (D:ℕ) (u:ℤ) :=
    (u=1∧(D%96=59∨D%24=14∧D≠38))∨u=2∧D%24=11
lemma tiny {D:ℕ} {u:ℤ} (s:UseD D u) (b:D<10000000):Grit D u:=by
  unfold UseD at s
  rcases Bits.short b (by omega) with a|a
  · exact crossG (by omega) a
  rcases s with ⟨rfl,h⟩|⟨rfl,h⟩
  · have:D=59∨D=443∨D=542:=by omega
    rcases this with rfl|rfl|rfl
    · exact ⟨1,7,3,⟨by decide,by decide,by decide,by decide⟩,by unfold Angle Pass;decide⟩
    · exact ⟨1,19,9,⟨by decide,by decide,by decide,by decide⟩,by unfold Angle Pass;decide⟩
    · exact ⟨-23,-2,3,⟨by decide,by decide,by decide,by decide⟩,by unfold Angle Pass;decide⟩
  · have:D=11∨D=59∨D=227∨D=323∨D=443∨D=947∨D=1043:=by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨-1,-1,3,⟨by decide,by decide,by decide,by decide⟩,by unfold Angle Pass;decide⟩
    · exact ⟨-7,-1,3,⟨by decide,by decide,by decide,by decide⟩,by unfold Angle Pass;decide⟩
    · exact ⟨-1,-1,15,⟨by decide,by decide,by decide,by decide⟩,by unfold Angle Pass;decide⟩
    · exact ⟨-7,-7,15,⟨by decide,by decide,by decide,by decide⟩,by unfold Angle Pass;decide⟩
    · exact ⟨-19,-1,9,⟨by decide,by decide,by decide,by decide⟩,by unfold Angle Pass;decide⟩
    · exact ⟨-13,-7,27,⟨by decide,by decide,by decide,by decide⟩,by unfold Angle Pass;decide⟩
    · exact ⟨-31,-1,9,⟨by decide,by decide,by decide,by decide⟩,by unfold Angle Pass;decide⟩
namespace FilterN
structure Task where
  L:List ℕ
  a:ℕ
  step:ℕ
  witness:ℕ → Bool
def byte (a i:Nat):=(a >>> (8*i))%256
structure Jump where
  q:Nat
  inv:Nat
  count:Nat
  digits:Nat
  proof:Nat
structure Mask where
  q:Nat
  inv:Nat
  bits:Nat
  depth:Nat
  root:Nat
def fill (m:Mask):Nat :=
  Nat.rec m.bits (fun i v => v ||| (1 <<< (((m.q - i^2%m.q)*m.root)%m.q))) m.q
def jumpValid (t:Task) (S:Nat) (m:Jump) :=
  decide (m.q ∈ t.L∧1 < m.q∧S*m.inv%m.q=1∧0 < m.count) &&
  allN m.q (fun u =>
    let d:=byte m.proof u
    decide ((d^2+t.a*(S*u))%m.q=0∨(d < m.count∧byte m.digits d=u)))
def maskValid (t:Task) (S width:Nat) (m:Mask) :=
  decide (m.q ∈ t.L∧1 < m.q∧S*m.inv%m.q=1∧t.a*S*m.root%m.q=1 ∧
    width+m.q ≤ m.q <<< m.depth∧fill m=(1 <<< m.q)-1)
def jumpsValid (t:Task):Nat → List Jump → Bool
  | _,[] => true
  | S,m::ms => jumpValid t S m && jumpsValid t (S*m.q) ms
def stride:Nat → List Jump → Nat
  | S,[] => S
  | S,m::ms => stride (S*m.q) ms
def size:List Jump → Nat
  | [] => 1
  | m::ms => m.count*size ms
def offset (m:Jump) (r i:Nat) :=
  (byte m.digits (i%m.count)+m.q-(r*m.inv)%m.q)%m.q
def base:Nat → List Jump → Nat → Nat → Nat
  | _,[],r,_ => r
  | S,m::ms,r,i => base (S*m.q) ms (r+S*offset m r i) (i/m.count)
structure Pack where
  q:Nat
  inv:Nat
  depth:Nat
  group:List Mask
def packValid (t:Task) (S w:Nat) (g:Pack) :=
  decide (1 < g.q∧S*g.inv%g.q=1∧w+g.q ≤ g.q <<< g.depth) &&
  g.group.all (fun m => decide (g.q%m.q=0) && maskValid t S g.q m)
structure Plan where
  jumps:List Jump
  width:Nat
  masks:List Pack
def good (t:Task) (p:Plan) :=
  jumpsValid t t.step p.jumps &&
  p.masks.all (packValid t (stride t.step p.jumps) p.width)
def spread (q bits z:Nat):Nat :=
  Nat.rec bits (fun i a => a ||| (a <<< (q <<< i))) z
def mask (L:List Mask) (x:Nat):Nat :=
  L.foldl (fun y m => y &&& spread m.q m.bits m.depth) x
def keep (m:Pack) (r:Nat) :=
  spread m.q (mask m.group ((1 <<< m.q)-1)) m.depth >>> (r*m.inv%m.q)
def sieve (r:Nat):List Pack → Nat → Nat
  | [],x => x
  | m::ms,x => if x=0 then 0 else sieve r ms (x &&& keep m r)
def loc (x:Nat):Nat :=
  Nat.rec (motive:=fun _ => Nat → Nat) (fun _ => 0)
   (fun i f n =>
     let w:=1 <<< i
     let m:=n >>> w
     if m=0 then f n else w+f m) 25 x
def safe (t:Task) (S r x:Nat):Bool :=
  if x=0 then true else
    let k:=loc x
    let a:=x ^^^ (1 <<< k)
    let l:=loc a
    t.witness (r+S*k) && (a==0 || (a == (1 <<< l) && t.witness (r+S*l)))
def line (t:Task) (p:Plan) (r i:Nat) :=
  let a:=base t.step p.jumps r i
  safe t (stride t.step p.jumps) a (sieve a p.masks ((1 <<< p.width)-1))
def batch (t:Task) (p:Plan) (r start len:Nat) :=
  allN len (fun i => line t p r (start+i))
def Covers (t:Task) (p:Plan) (r start len:Nat) :=
  ∀ i,i<len → line t p r (start+i)=true
theorem part {t:Task} {p:Plan} {r start len:Nat} (h:batch t p r start len=true) :
    Covers t p r start len :=
  fun _ hi => all_ok h _ hi
theorem join {t:Task} {p:Plan} {r s a b:Nat}
    (x:Covers t p r s a) (y:Covers t p r (s+a) b):Covers t p r s (a+b):=by
  intro i hi
  by_cases f:i<a
  · exact x i f
  · have e:=y (i-a) (by omega)
    rw [show s+a+(i-a)=s+i by omega] at e
    exact e
variable {n r S i j q b w z:ℕ} {t:Task}
def Avoid (t:Task) (n:ℕ):=∀ q ∈ t.L,∀ d:ℕ,(d^2+t.a*n)%q ≠ 0
lemma restore (hq:1<q) (hi:S*b%q=1) (e:n=r+S*i) :
    S*((r*b%q+i)%q) ≡ n [MOD q]:=by
  have a:=(Nat.mod_modEq (r*b%q+i) q).trans ((Nat.mod_modEq (r*b) q).add_right i)
  have h1:S*b ≡ 1 [MOD q]:=Nat.ModEq.symm
    (by unfold Nat.ModEq;rw [Nat.mod_eq_of_lt hq,hi])
  calc
    _ ≡ S*(r*b+i) [MOD q]:=a.mul_left _
    _=(S*b)*r+S*i:=by ring
    _ ≡ 1*r+S*i [MOD q]:=(h1.mul_right _).add_right _
    _=n:=by rw [one_mul,e]
lemma no_square (a:Avoid t n) (hq:q ∈ t.L) (e:S*j ≡ n [MOD q]) (d:ℕ) :
    (d^2+t.a*(S*j))%q≠0:=by
  intro h
  have E:=(e.mul_left t.a).add_left (d^2)
  unfold Nat.ModEq at E
  exact a q hq d (E.symm.trans h)
lemma restore_digit (hq:0<q) (a i:ℕ) :
    ((a%q+i)%q+q-a%q)%q=i%q:=by
  let u:=(a%q+i)%q
  have h:u+q-a%q+a%q=u+q:=Nat.sub_add_cancel (by have:=Nat.mod_lt a hq;omega)
  apply Nat.ModEq.add_right_cancel' (a%q)
  change (u+q-a%q+a%q)%q=(i+a%q)%q
  rw [h,Nat.add_mod_right,add_comm i]
  exact Nat.mod_mod _ _
lemma advance (a:Avoid t n) (e:n=r+S*i) {m:Jump} (h:jumpValid t S m=true) :
    ∃ d,d < m.count∧∀ k,n=r+S*offset m r (d+m.count*k)+S*m.q*(i/m.q):=by
  simp only [jumpValid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hq,qp,hi,hc⟩,allv⟩:=h
  have hp:0 < m.q:=Nat.zero_lt_of_lt qp
  let u:=(r*m.inv%m.q+i)%m.q
  have t:=all_ok allv _ (show u < m.q from Nat.mod_lt _ hp)
  simp only [decide_eq_true_eq] at t
  obtain ⟨small,ok⟩:=t.resolve_left (no_square a hq (restore qp hi e) _)
  refine ⟨_,small,?_⟩
  intro k
  rw [offset,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small,ok]
  unfold u
  rw [restore_digit hp,e]
  have t:=congrArg (fun j => S*j) (Nat.mod_add_div i m.q)
  linarith only [t]
lemma path (a:Avoid t n) (e:n=r+S*i) {ms:List Jump} (h:jumpsValid t S ms=true) :
    ∃ j,j<size ms∧∃ k,n=base S ms r j+stride S ms*k:=by
  induction ms generalizing r S i with
  | nil => exact ⟨0,by decide,i,e⟩
  | cons m ms ih =>
    rw [jumpsValid,Bool.and_eq_true] at h
    obtain ⟨d,hd,y⟩:=advance a e h.1
    obtain ⟨j,hj,k,hk⟩:=ih (y 0) h.2
    have hc:0 < m.count:=lt_of_le_of_lt (Nat.zero_le d) hd
    refine ⟨d+m.count*j,?_,k,?_⟩
    · rw [size]
      calc
        _ < m.count+m.count*j:=Nat.add_lt_add_right hd _
        _=m.count*(j+1):=by ring
        _ ≤ _:=Nat.mul_le_mul_left _ hj
    · have q:offset m r (d+m.count*j)=offset m r (d+m.count*0):=by
        simp only [offset,Nat.add_mul_mod_self_left]
      rw [base,q,Nat.add_mul_div_left _ _ hc,Nat.div_eq_of_lt hd,zero_add,stride]
      exact hk
variable {n r S i j q b w z:ℕ}
lemma spread_at (h:i<q <<< z) (a:b.testBit (i%q)=true) :
    (spread q b z).testBit i=true:=by
  induction z generalizing i with
  | zero =>
    have g:i<q:=by simpa using h
    rw [Nat.mod_eq_of_lt g] at a
    exact a
  | succ z ih =>
    change (spread q b z ||| (spread q b z <<< (q <<< z))).testBit i=true
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
    rcases lt_or_ge i (q <<< z) with t|t
    · exact .inl (ih t a)
    have f:q <<< (z+1)=2*(q <<< z):=by simp only [Nat.shiftLeft_eq,pow_succ];ring
    rw [f] at h
    refine .inr ⟨t,ih (by omega) ?_⟩
    have e:(i-(q <<< z))%q=i%q:=by
      calc
        _=(i-(q <<< z)+q*(2^z))%q:=(Nat.add_mul_mod_self_left _ _ _).symm
        _=_:=by rw [← Nat.shiftLeft_eq,Nat.sub_add_cancel t]
    rw [e]; exact a
lemma filled {m:Mask} (h:fill m=(1 <<< m.q)-1) (hi:i < m.q) :
    m.bits.testBit i=true∨∃ d:ℕ,i=(m.q-d^2%m.q)*m.root%m.q:=by
  have u:(fill m).testBit i=true:=by
    rw [h,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq];exact hi
  suffices ∀ n:ℕ,(Nat.rec m.bits (fun r v => v ||| (1 <<< (((m.q-r^2%m.q)*m.root)%m.q))) n:ℕ).testBit i=true →
      m.bits.testBit i=true∨∃ d:ℕ,i=(m.q-d^2%m.q)*m.root%m.q from this m.q u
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
lemma mask_at (a:Avoid t n) (e:S*i ≡ n [MOD q]) (hi:i<q)
    {m:Mask} (h:maskValid t S q m=true) (d:m.q∣q) :
    (spread m.q m.bits m.depth).testBit i=true:=by
  obtain ⟨hq,qp,hb,hr,hw,hv⟩:=of_decide_eq_true h
  have hp:0 < m.q:=by omega
  apply spread_at (by omega)
  rcases filled hv (Nat.mod_lt (i) hp) with x|⟨d,x⟩
  · exact x
  apply (no_square a hq (((Nat.mod_modEq _ _).mul_left _).trans (e.of_dvd ‹m.q∣q›)) d _).elim
  have c:t.a*S*m.root ≡ 1 [MOD m.q]:=by
    unfold Nat.ModEq;rw [Nat.mod_eq_of_lt qp,hr]
  change d^2+t.a*(S*((i)%m.q)) ≡ 0 [MOD m.q]
  rw [x]
  calc
    _ ≡ d^2+t.a*(S*((m.q-d^2%m.q)*m.root)) [MOD m.q] :=
      ((Nat.mod_modEq _ _).mul_left _|>.mul_left _).add_left _
    _=d^2+(m.q-d^2%m.q)*(t.a*S*m.root):=by ring
    _ ≡ d^2%m.q+(m.q-d^2%m.q)*1 [MOD m.q] :=
      (Nat.mod_modEq _ _).symm.add (c.mul_left _)
    _=m.q:=by rw [mul_one,Nat.add_sub_of_le (Nat.mod_lt _ hp).le]
    _ ≡ 0 [MOD m.q]:=by simp [Nat.ModEq]
lemma keep_at (a:Avoid t n) (e:n=r+S*i) (hi:i<w) {m:Pack}
    (h:packValid t S w m=true):(keep m r).testBit i=true:=by
  simp only [packValid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hq,hb,hw⟩,hv⟩:=h
  have l:=Nat.mod_lt (r*m.inv) (by omega:0 < m.q)
  rw [keep,Nat.testBit_shiftRight]
  apply spread_at (by omega)
  let k:=(r*m.inv%m.q+i)%m.q
  have g:k < m.q:=Nat.mod_lt _ (by omega)
  suffices ∀ (L:List Mask) x,L.all (fun z => decide (m.q%z.q=0) && maskValid t S m.q z)=true →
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
lemma sieve_at (a:Avoid t n) (e:n=r+S*i) (hi:i<w)
    {L:List Pack} (h:L.all (packValid t S w)=true) {x:ℕ} (hx:x.testBit i=true) :
    (sieve r L x).testBit i=true:=by
  induction L generalizing x with
  | nil => exact hx
  | cons m ms ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    have h0:x≠0:=by intro k;rw [k,Nat.zero_testBit] at hx;contradiction
    rw [sieve,if_neg h0]
    apply ih h.2
    rw [Nat.testBit_and,hx,keep_at a e hi h.1];rfl
lemma safe_at (e:n=r+S*i) {x:ℕ} (h:safe t S r x=true) (hx:x.testBit i=true) :
    t.witness n=true:=by
  have h0:x≠0:=by intro k;rw [k,Nat.zero_testBit] at hx;contradiction
  let k:=loc x
  let y:=x ^^^ (1 <<< k)
  change (if x=0 then true else t.witness (r+S*k) &&
    (y==0 || (y == (1 <<< loc y) && t.witness (r+S*loc y))))=true at h
  simp only [if_neg h0,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  by_cases u:k=i
  · rw [e,←u];exact h.1
  have j:y.testBit i=true:=by
    rw [show y=x ^^^ (1 <<< k) from rfl,Nat.testBit_xor,hx,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,
      decide_eq_false u];rfl
  rcases h.2 with a|⟨a,b⟩
  · rw [a,Nat.zero_testBit] at j;contradiction
  have g:=congrArg (fun z => Nat.testBit z i) a
  rw [j,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow] at g
  rw [e,←of_decide_eq_true g.symm];exact b
theorem single (a:Avoid t n) (e:n%t.step=r) (p:Plan)
    (h:good t p=true) (l:n<stride t.step p.jumps*p.width)
    (u:Covers t p r 0 (size p.jumps)):t.witness n=true:=by
  obtain ⟨f,v⟩:=(Bool.and_eq_true _ _).mp h
  have eq:n=r+t.step*(n/t.step):=by rw [← e,Nat.mod_add_div]
  obtain ⟨j,c,k,g⟩:=path a eq f
  have y:=u j c
  rw [zero_add,line] at y
  have hh:k<p.width:=Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt
    (Nat.le_add_left _ (base t.step p.jumps r j)) (by rw [← g];exact l))
  apply safe_at g y
  apply sieve_at a g hh v
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  exact hh
end FilterN
namespace FilterN
lemma gather {t:Task} {p:Plan} {r b l:Nat}
    (h:∀ i:ℕ,i<b → batch t p r (i*l) l=true) :
    Covers t p r 0 (b*l):=by
  intro i hi
  have u:0<l:=Nat.pos_of_ne_zero (by rintro rfl; simp at hi)
  have j:=part (h (i/l) ((Nat.div_lt_iff_lt_mul u).mpr hi)) _ (Nat.mod_lt i u)
  rw [mul_comm,Nat.div_add_mod] at j
  rwa [zero_add]
def shortPairA (k:Nat):Nat:=((fun k => if k<64 then 0x34700042c00400000851400000020c0901c90000081c080000400300042020438027043418612001910600280060400300000800200582 else 0x21800300e00250c042bab2205000405900744a29c044d3944a9c207) k >>> (7*(k%64)))%128
def shortPairB (k:Nat):Nat:=((fun k => if k<128 then if k<64 then 0x32d25e943d299162c2426b4266028476ee5774dcb83f50ce6464c00000002dd4287ce6f86e400000000000000039fe2b64d4186d162c6530c88299df0d8e761d521818b208a34c471182cf0000000000000000000000054100e100000000d8993253de24f4c00000001cca23fcca28263556a6e0c591056912e6020ca8c8f592e2e303814d8c8f31223fbeec8b4975f6616b80000000033e2564b079cbb444e332d48b8ab514ae6aac9b18449076a2084be28353000000000000000000000002048a9d0d8c045d470810d5dc26b6c000000024ce0ca567db12500000000c7d1283099e2b581388443000000000000000 else 0x23840ca486788270f0e8c856e386e9693e44fc51c8c0b07f419ac74d8fdd0cfe8bc478c85211bf01519bb490737e92787444d94d5a0524c049c08c7d133a5a7400f8f95466a0b0c38301d935de6aadbd881a936da656c00000002f6c335cca10b03255e0c7451513c7238a01640f08c95360e3405c149e714ffaa1fd6e681370d0a329da0a814f3f3e6104000000072aa1c7c48389d719bc0330b018c59589a590c0000000243e03ecab090790000000074d8d971b3266d49cf96555a323ddcae3824b6bba39a4ce199312d621ec9962839b2582235407587bb1efe0aace3a8d0a00744a6c00000000000000100b9943 else if k<192 then 0x6b666d4f8978455ea0e0bb40ff82cf32663f3805a825741ae010514396f71cf4392d75884851172233c20aa8a9238a288962c9df3030e068cc5487c179fa23a84c107c11fe80a2dfe68bdb014610c4d508d2516ee27d40d895c56b8af0a4327a88b440c3374423bb93079e084c1c781ea672202cc18b06b90926185e1cf88031b3204645b58d6d0e36257d461acff061a6f8c537b593403a6404f90815e7b7a032d9418ca795c64e5d1c489950176263c8528cc52fcc11b51ee8aaf708e74cd374820337e224d40938b15202a11e477e830f28821d84c5507cd20a22b642948bb703025b4ca3e8413148a34ad4b5a6c3 else 0x124887df27e6611ec85947500000000000000027c212bc0000000352a22f4000000057563a34606049d062c22658e7c16379168aec69607fd063244fc74d8cad3bc671840728c6b130a3645e3686590ef60c2cb52824b6cf27a86ed7a8f76d5223e54af9103225e59b49b79bd7058a149c3e486292276374d5b18b811a2a053dbdb9769a3eea46d2c6a1773d6a4c1c7c8803574f629b4cf0a7e3) k >>> (30*(k%64)))%1073741824
def shortPair (w:Nat):=shortPairB ((w+shortPairA (w%97))%233)
def rt (n:Nat):Nat :=
  Nat.rec (1 <<< ((loc n / 2)+1)) (fun _ g => (g+n/g)/2) 7
def eWin (n:Nat) :=
  let x:=shortPair n%32768
  let y:=shortPair n/32768
  let z:=rt (n-x^2-y^2)
  decide (x%3=2∧y%3=1∧z%3=0∧x^2+y^2+z^2=n)
def eT:Task:=⟨[5,13,17,19,31,37,47,53,59,61,67,71,73,79,89,101,103,109,127,131,137,139,149,151,173,179,181,193,197,199],1,24,eWin⟩
def eP:Plan:=⟨[⟨5,4,2,0x302,0x201000100⟩,⟨13,9,6,0xb0807060502,0x4050305040302010102000600⟩,⟨17,4,8,0xe0c0b0a07060503,0x803070106050406070302010400050200⟩,⟨19,14,9,0x120f0e0d0c0a080302,0x8070807060504050306020309010401000200⟩],17861396,[⟨143153,136057,7,[⟨37,8,0x165e211e9a,12,8⟩,⟨53,6,0xd228fccfc512c,12,6⟩,⟨73,58,0x1eb22c742790b8d135e,11,58⟩]⟩,⟨144491,79417,7,[⟨31,26,0x6de2b848,13,26⟩,⟨59,3,0x22b62183e7b92ba,12,3⟩,⟨79,22,0x130b409e755186fd2f36,11,22⟩]⟩,⟨289567,49041,6,[⟨47,20,0x7bcae4d8ac20,13,20⟩,⟨61,58,0x8ec196bf5a60dc4,13,58⟩,⟨101,56,0xc6e480f2cfaad57cd3c049d8c,12,56⟩]⟩,⟨604139,229269,5,[⟨67,62,0x359c281ba27ebc652,14,62⟩,⟨71,10,0x1164729716b1d977e,14,10⟩,⟨127,34,0x172a099c419697f17016967dc66fab16,13,34⟩]⟩,⟨17533,3122,10,[⟨89,7,0x1b3c3b902a6b59502770f36,8,7⟩,⟨197,167,0x12d864fb1b7c55c7f082152b33352a1043f8ea8fb637c986d2,7,167⟩]⟩,⟨17819,16094,10,[⟨103,26,0x16380e9115bd964257768fe396,8,26⟩,⟨173,5,0x1299e1f15fb456f22411973a620913da8b7ea3e1e652,7,5⟩]⟩,⟨17947,12855,10,[⟨131,17,0x5d5d8c587b5ecd3fc034c8521e5ce4544,8,17⟩,⟨137,114,0x1a74fc92abc21827733b90610f5524fcb96,8,114⟩]⟩,⟨35621,680,9,[⟨179,143,0x5c4fda550937d8dcfa3cf5c50c3a0c4e4136f55a40dc4,8,143⟩,⟨199,83,0x6de6a96dd8977ce7e281c27a2ba1bc7eb818c116e4496a9848,8,83⟩]⟩,⟨19729,5890,10,[⟨109,4,0x8ad9c60b17a4ffc97a3418e6d44,8,4⟩,⟨181,98,0x1717e2151bcfb266b4947840878a4b59937cf62a11fa3a,7,98⟩]⟩,⟨20711,19766,10,[⟨139,28,0x30ab7730c190a4be0af82daf67cf3112af2,8,28⟩,⟨149,98,0x13d036bbd749d181671239a062e4baf75b02f2,8,98⟩]⟩,⟨29143,5781,10,[⟨151,43,0x130f01ba50429ecd7355314c86bdf5a27f0f36,8,43⟩,⟨193,184,0x10d56899df3471b0adbe87c84f85f6d43638b3ee645aac20,8,184⟩]⟩]⟩
def eB:Plan:={eP with width:=eP.width/4}
set_option maxHeartbeats 512000000 in
set_option maxRecDepth 6000 in
theorem ledger :
    good eT eP=true ∧
    Covers eT eP 11 0 (18*48) ∧
    good eT eB=true ∧
    Covers eT eB 14 0 (18*48):=by
  refine ⟨?_,?_,?_,?_⟩
  · decide +kernel
  · apply gather
    intro i h
    interval_cases i <;> decide +kernel
  · decide +kernel
  · apply gather
    intro i h
    interval_cases i <;> decide +kernel
lemma ewon {n:ℕ} (h:Avoid eT n)
    (s:n%24=11∧n<9000000000000∨n%24=14∧n<2250000000000) :
    ∃ x y z:ℕ,x%3=2∧y%3=1∧z%3=0∧x^2+y^2+z^2=n:=by
  obtain ⟨okeP,e11,okeB,e14⟩:=ledger
  have k:eWin n=true:=by
    rcases s with ⟨r,b⟩|⟨r,b⟩
    · exact single h r eP okeP (lt_trans b (by decide +kernel)) e11
    · exact single h r eB okeB (lt_trans b (by decide +kernel)) e14
  simp only [eWin,decide_eq_true_eq] at k
  exact ⟨_,_,_,k⟩
end FilterN
open FilterN
def PendingE:=∀ (D:ℕ) (u:ℤ),UseD D u → 10000000≤D →
  energy D<lo → (∃ q∈eT.L,q≠5∧∃ d:ℕ,(d^2+D)%q=0) → Grit D u
lemma grit {D:ℕ} {u:ℤ} (h:PendingE) (s:UseD D u) (z:¬Wide.Five D) :
    Grit D u:=by
  have o:=s
  unfold UseD at o
  have k:D%24=11∨D%24=14:=by omega
  by_cases b:D<10000000
  · exact tiny s b
  by_cases f:lo≤energy D
  · exact best k f (by omega)
  by_cases w:Avoid eT D
  · apply crossG (by omega)
    exact ewon w (by unfold lo energy at f;split at f <;> omega)
  apply h D u s (by omega) (by omega)
  unfold Avoid at w
  push Not at w
  obtain ⟨q,p,d,r⟩:=w
  change (d^2+1*D)%q=0 at r
  rw [one_mul] at r
  refine ⟨q,p,?_,d,r⟩
  rintro rfl
  have e:((d^2+D:ℕ):ZMod 5)=0:=(ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero r)
  push_cast at e
  apply z
  unfold Wide.Five SplitFive
  push_cast
  exact (show ∀ x y:ZMod 5,x^2+y=0 → y=0∨y=1∨y= -1 by decide) _ _ e
lemma div4 {D:ℕ} {z:ℤ} (he:z=4*D) (h:¬Wide.Five z):¬Wide.Five D:=by
  unfold Wide.Five SplitFive at *
  rw [he] at h
  push_cast at *
  exact (show ∀ y:ZMod 5,¬(4*y=0∨4*y=1∨4*y= -1) → ¬(y=0∨y=1∨y= -1) by decide) _ h
lemma twiceOK {n D:ℕ} {t:ℤ} (h:n%4=2) (ht:t=1∨t=2)
    (he:6*(n:ℤ)-(2*t)^2=4*D) (g:Grit D t):Cone n (2*t):=by
  obtain ⟨a,b,e,⟨p,q,r,s⟩,f⟩:=g
  refine cone_of_angle (by omega) (by unfold Shift;omega) ⟨?_,by omega,by omega,by omega⟩ (twice f)
  rw [he,← p];ring
end PowerEight
namespace PowerEight.Fan
namespace Beam
open EvenNet
def spike (c j:Nat):Vec :=
  match c with
  | 0 => [⟨0,-1,0⟩,⟨-1,-1,-1⟩,⟨-1,0,0⟩,⟨-1,-1,1⟩].getD j ⟨0,-1,0⟩
  | 1 => [⟨4,2,1⟩,⟨2,2,1⟩,⟨2,4,1⟩,⟨2,4,-1⟩,⟨2,2,-1⟩,⟨4,2,-1⟩].getD j ⟨4,2,1⟩
  | 2 => [⟨2,1,2⟩,⟨0,0,1⟩,⟨1,2,2⟩,⟨1,1,1⟩].getD j ⟨2,1,2⟩
  | 3 => [⟨2,1,-2⟩,⟨0,0,-1⟩,⟨1,2,-2⟩,⟨1,1,-1⟩].getD j ⟨2,1,-2⟩
  | 4 => [⟨-1,-4,2⟩,⟨-1,-2,1⟩,⟨-1,-2,2⟩].getD j ⟨-1,-4,2⟩
  | 5 => [⟨-4,-1,2⟩,⟨-2,-1,1⟩,⟨-2,-1,2⟩].getD j ⟨-4,-1,2⟩
  | 6 => [⟨-1,-4,-2⟩,⟨-1,-2,-2⟩,⟨-1,-2,-1⟩].getD j ⟨-1,-4,-2⟩
  | _ => [⟨-4,-1,-2⟩,⟨-2,-1,-2⟩,⟨-2,-1,-1⟩].getD j ⟨-4,-1,-2⟩
def weft (d n:Nat) (g:Nat → Vec):Vec :=
  Nat.rec ⟨0,0,0⟩ (fun i a => add a (sm ((2:Int)^(d*i)) (g i))) n
def loom (g:Nat → Nat → Vec) (R T:Nat) :=
  weft (16*R) 8 (fun i => weft (16*T) 8 (g i))
def strata (d n:Nat) (g:Nat → Int):Int :=
  Nat.rec 0 (fun i a => a+(2:Int)^(d*i)*g i) n
def emit (g:Nat → Nat → Nat → Nat → Int) :=
  strata 8192 8 fun b => strata 1024 8 fun a => strata 128 8 fun j => strata 16 8 fun i => g b a j i
def centerB:=emit (fun _ _ _ _ => 32767)
def guardC:Nat:=(2^65536-1)/((2:Nat)^1024-1)
def seen8 (d:Nat) (v:Nat) :=
  let s:=v ||| (v >>> d)
  let t:=s ||| (s >>> (2*d))
  t ||| (t >>> (4*d))
def need8 (d:Nat) (v:Nat) :=
  let s:=v &&& (v >>> d)
  let t:=s &&& (s >>> (2*d))
  t &&& (t >>> (4*d))
def pane (i j:Nat) (m:Mat) :=
  let x:=dot (loom face j 8) (act m (loom spike i 1))
  need8 128 (seen8 16 ((x+centerB).toNat >>> 15))
def tape (m:Mat):=pane 64 512 m &&& pane 512 64 (turn m) &&& guardC
namespace Cloth
lemma blocksum (d n:ℕ) (f:ℕ → ℤ) :
    strata d n f = ∑ i ∈ Finset.range n,2^(d*i)*f i:=by
  induction n with
  | zero => simp [strata]
  | succ n ih =>
    rw [Finset.sum_range_succ,← ih]
    rfl
lemma along (d n:ℕ) (f:ℕ → Vec) (x:Vec) :
    dot x (weft d n f)=∑ i ∈ Finset.range n,2^(d*i)*dot x (f i):=by
  induction n with
  | zero => simp [weft,dot]
  | succ n ih =>
    rw [Finset.sum_range_succ,← ih]
    change dot x (add (weft d n f) (sm (2^(d*n)) (f n)))=_
    simp only [dot,add,sm];ring
lemma across (d n:ℕ) (f:ℕ → Vec) (x:Vec) :
    dot (weft d n f) x=∑ i ∈ Finset.range n,2^(d*i)*dot (f i) x:=by
  have e (u v):dot u v=dot v u:=by simp only [dot];ring
  rw [e,along]
  exact Finset.sum_congr rfl fun i _ => by rw [e (f i)]
lemma wedge (d n:ℕ) (f:ℕ → Vec) (x:Vec) (M:Mat) :
    dot x (act M (weft d n f))=∑ i ∈ Finset.range n,2^(d*i)*dot x (act M (f i)):=by
  have e (v):dot x (act M v)=dot (lin x M) v:=by simp only [dot,act,lin,add,sm];ring
  simp only [e,along]
lemma forward (M:Mat) :
    dot (loom face 512 8) (act M (loom spike 64 1))+centerB=
    emit (fun b a j i => dot (face b j) (act M (spike a i))+32767):=by
  simp only [centerB,emit,loom,across]
  simp only [wedge,blocksum,mul_add,Finset.sum_add_distrib]
  simp only [Finset.mul_sum]
  rw [add_left_inj]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring
lemma backward (M:Mat) :
    dot (loom face 64 8) (act M (loom spike 512 1))+centerB=
    emit (fun b a j i => dot (face a j) (act M (spike b i))+32767):=by
  simp only [centerB,emit,loom,wedge]
  simp only [across,blocksum,mul_add,Finset.sum_add_distrib]
  simp only [Finset.mul_sum]
  rw [add_left_inj]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring
lemma sizeS {d n:ℕ} {f:ℕ → ℤ} (h:∀ i<n,0≤f i∧f i<2^d) :
    0≤ strata d n f∧strata d n f < 2^(d*n):=by
  induction n with
  | zero => simp [strata]
  | succ n ih =>
    obtain ⟨l,g⟩:=ih fun i t => h i (by omega)
    obtain ⟨a,b⟩:=h n (by omega)
    change 0≤ strata d n f+2^(d*n)*f n∧strata d n f+2^(d*n)*f n<_
    rw [Nat.mul_succ,pow_add]
    have e:=mul_le_mul_of_nonneg_left (show f n+1≤2^d by omega) (by positivity:(0:ℤ)≤2^(d*n))
    constructor
    · positivity
    · linarith only [g,e]
lemma bitS {d n:ℕ} {f:ℕ → ℤ} (h:∀ i<n,0≤f i∧f i<2^d)
    {i k:ℕ} (hi:i<n) (hk:k<d) :
    (strata d n f).toNat.testBit (k+d*i)=(f i).toNat.testBit k:=by
  induction n with
  | zero => omega
  | succ n ih =>
    have a:=fun i (u:i<n) => h i (by omega)
    obtain ⟨l,g⟩:=sizeS a
    have z:=(h n (by omega)).1
    have e:(strata d (n+1) f).toNat=(strata d n f).toNat+2^(d*n)*(f n).toNat:=by
      change (strata d n f+2^(d*n)*f n).toNat=_
      apply Int.ofNat_inj.mp
      rw [Int.toNat_of_nonneg (by positivity)]
      push_cast
      rw [Int.toNat_of_nonneg l,Int.toNat_of_nonneg z]
    rw [e]
    have b:(strata d n f).toNat<2^(d*n):=by
      apply Int.ofNat_lt.mp
      rw [Int.toNat_of_nonneg l];push_cast;exact g
    by_cases q:i=n
    · subst i
      rw [Nat.testBit_add,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt b,zero_add]
    have t:=Nat.mul_le_mul_left d (show i+1≤n by omega)
    rw [Nat.mul_succ] at t
    have r:=Nat.testBit_mod_two_pow ((strata d n f).toNat+2^(d*n)*(f n).toNat) (d*n) (k+d*i)
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt b,decide_eq_true (by omega),Bool.true_and] at r
    exact r.symm.trans (ih a (by omega))
def Well (g:ℕ → ℕ → ℕ → ℕ → ℤ) :=
  ∀ b<8,∀ a<8,∀ j<8,∀ i<8,0≤g b a j i∧g b a j i<2^16
lemma beam {g:ℕ → ℕ → ℕ → ℕ → ℤ} (h:Well g) {a b j i:ℕ}
    (A:a<8) (B:b<8) (J:j<8) (I:i<8) :
    (emit g).toNat.testBit (15+16*i+128*j+1024*a+8192*b) =
    (g b a j i).toNat.testBit 15:=by
  unfold emit
  have w:=fun b u a v j t => sizeS (d:=16) (h b u a v j t)
  have x:=fun b u a v => sizeS (d:=128) (w b u a v)
  have y:=fun b u => sizeS (d:=1024) (x b u)
  rw [bitS (d:=8192) y B (by omega),bitS (d:=1024) (x b B) A (by omega),
    bitS (d:=128) (w b B a A) J (by omega),bitS (d:=16) (h b B a A j J) I (by decide)]
lemma seen {d v k i:ℕ} (h:i<8) (p:v.testBit (d*i+k)=true) :
    (seen8 d v).testBit k=true:=by
  simp only [seen8,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true]
  interval_cases i <;> grind
lemma need {d v k:ℕ} (p:∀ i<8,v.testBit (d*i+k)=true) :
    (need8 d v).testBit k=true:=by
  simp only [need8,Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true]
  have p0:=p 0 (by decide)
  have p1:=p 1 (by decide)
  have p2:=p 2 (by decide)
  have p3:=p 3 (by decide)
  have p4:=p 4 (by decide)
  have p5:=p 5 (by decide)
  have p6:=p 6 (by decide)
  have p7:=p 7 (by decide)
  grind
lemma tint {g:ℕ → ℕ → ℕ → ℕ → ℤ} (h:Well g) {a b:ℕ}
    (A:a<8) (B:b<8) (u:∀ j<8,∃ i<8,32768≤g b a j i) :
    (need8 128 (seen8 16 ((emit g).toNat >>> 15))).testBit (1024*a+8192*b)=true:=by
  apply need
  intro j J
  obtain ⟨i,I,e⟩:=u j J
  apply seen I
  rw [Nat.testBit_shiftRight,show 15+(16*i+(128*j+(1024*a+8192*b)))=
    15+16*i+128*j+1024*a+8192*b by omega,beam h A B J I,Nat.testBit_eq_decide_div_mod_eq]
  have r:=h b B a A j J i I
  norm_num at r ⊢
  omega
def len (a:ℕ):ℕ:=if a=1 then 6 else if a<4 then 4 else 3
def faceId (a i:ℕ) :=
  let p:=[0x2310,0x253140,0x3210,0x1230,0x321,0x231,0x231,0x321].getD a 0
  (p >>> (4*(i%len a)))%16
def indexR (a i:ℕ) :=
  let p:=[0x1230,0x450123,0x2301,0x1032,0x012,0x210,0x120,0x021].getD a 0
  (p >>> (4*(i%len a)))%16
def scaler (a i:ℕ):ℤ :=
  let p:=[0x1212,0x111111,0x1113,0x3111,0x121,0x121,0x121,0x121].getD a 0
  ((p >>> (4*(i%len a)))%16:ℕ)
def sides (a i:ℕ):=face a (faceId a i)
lemma corners {a:ℕ} (h:a<8) {x v:Vec} (g:∀ i,0<dot (face a i) v) (p:0<dot x v) :
    ∃ i<8,0<dot x (spike a i):=by
  have r:allN 8 (fun b => allN (len b) (fun i => decide
      (0≤dot (sides b i) (ray (sides b) 0) ∧
       0<dot (sides b i) (ray (sides b) (i+1))∧indexR b i < 8∧0<scaler b i ∧
       ray (sides b) i=sm (scaler b i) (spike b (indexR b i)))))=true:=by decide +kernel
  have k:=fun i w => of_decide_eq_true (all_ok (all_ok r a h) i w)
  have P (i):sides a (i+len a)=sides a i:=by simp only [sides,faceId,Nat.add_mod_right]
  have l:0<len a:=by unfold len;split_ifs <;> decide
  have L:Hull (len a) (sides a) :=
    ⟨l,P,fun i h => (k i h).1,fun i h => (k i h).2.1⟩
  obtain ⟨i,b,t,d,e,hb,ht,hd,he,eq⟩:=L.decomp (v:=v) fun j _ => g _
  by_contra! bad
  have R (j):dot x (ray (sides a) j) ≤ 0:=by
    have h1 (i):ray (sides a) (i+len a)=ray (sides a) i:=by
      unfold ray
      rw [P,Nat.add_right_comm i (len a) 1,P]
    rw [period l h1 j]
    obtain ⟨i,q,w⟩:=(k _ (Nat.mod_lt j l)).2.2
    rw [w,show ∀ s v,dot x (sm s v)=s*dot x v from by intros;simp only [dot,sm];ring]
    exact mul_nonpos_of_nonneg_of_nonpos q.le (bad _ i)
  have a1 (t v):dot x (sm t v)=t*dot x v:=by simp only [dot,sm];ring
  have m:=congrArg (dot x) eq
  rw [da,da,a1,a1,a1,a1] at m
  have C:=mul_pos hb p
  rw [m] at C
  exact C.not_ge (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ht.le (R _))
    (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hd (R _)) (mul_nonpos_of_nonneg_of_nonpos he (R _))))
abbrev Tiny (c:ℤ) (x:Vec):=|x.x|≤c ∧ |x.y|≤c ∧ |x.z|≤c
def Little (m:Mat):=Tiny 200 m.a∧Tiny 200 m.b∧Tiny 200 m.c
lemma small_dot {a b:ℤ} {r w:Vec} (h:Tiny a r) (t:Tiny b w) :
    |dot r w|≤3*a*b:=by
  obtain ⟨x,y,z⟩:=h
  obtain ⟨u,v,f⟩:=t
  calc
    _ ≤ |r.x*w.x|+|r.y*w.y|+|r.z*w.z| := (abs_add_le _ _).trans
      (add_le_add_left (abs_add_le _ _) _)
    _ ≤ a*b+a*b+a*b:=by
      simp only [abs_mul]
      exact add_le_add (add_le_add (mul_le_mul x u (abs_nonneg _) ((abs_nonneg _).trans x))
        (mul_le_mul y v (abs_nonneg _) ((abs_nonneg _).trans y)))
        (mul_le_mul z f (abs_nonneg _) ((abs_nonneg _).trans z))
    _=_:=by ring
lemma coat {m:Mat} (p:Little m) {b a j i:ℕ} (B:b<8) (A:a<8) (J:j<8) (I:i<8) :
    0≤dot (face b j) (act m (spike a i))+32767 ∧
    dot (face b j) (act m (spike a i))+32767<2^16:=by
  have L:allN 8 (fun a => allN 8 (fun i =>
    decide (Tiny 4 (spike a i)∧Tiny 2 (face a i))))=true:=by decide +kernel
  have S:=(of_decide_eq_true (all_ok (all_ok L a A) i I)).1
  have T:=(of_decide_eq_true (all_ok (all_ok L b B) j J)).2
  have h:Tiny (3*200*4) (act m (spike a i)) :=
    ⟨small_dot p.1 S,small_dot p.2.1 S,small_dot p.2.2 S⟩
  have r:=abs_le.mp (small_dot T h)
  norm_num at r ⊢
  omega
lemma light {m:Mat} {a b:ℕ} {x:Vec} (A:a<8) (B:b<8)
    (h:∀ i,0<dot (face a i) x) (u:∀ i,0<dot (face b i) (act m x)) :
    ∀ j<8,∃ i<8,32768≤dot (face b j) (act m (spike a i))+32767:=by
  intro j _
  obtain ⟨i,I,f⟩:=corners A h (x:=lin (face b j) m) (by rw [dlin];exact u j)
  rw [dlin] at f
  exact ⟨i,I,by omega⟩
lemma core {m:Mat} (p:Little m) (q:Little (turn m)) {a b:ℕ} {x y:Vec} (A:a<8)
    (B:b<8) (h:∀ i,0<dot (face a i) x) (g:∀ i,0<dot (face b i) y)
    (u:∀ i,0<dot (face b i) (act m x)) (v:∀ i,0<dot (face a i) (act (turn m) y)) :
    (pane 64 512 m &&& pane 512 64 (turn m)).testBit (1024*a+8192*b)=true:=by
  rw [Nat.testBit_and,Bool.and_eq_true]
  unfold pane
  dsimp only
  rw [forward,backward]
  exact ⟨tint (fun _ b _ a _ j _ i => coat p b a j i) A B (light A B h u),
     tint (fun _ b _ a _ j _ i => coat q a b j i) A B (light B A g v)⟩
end Cloth
structure Atlas where
  q:ℕ
  p:Vec
  a:ℤ
  b:ℤ
  code:ℕ → ℕ
namespace Atlas
def line (F:Atlas) (i:ℕ):Vec :=
  let k:ℤ:=i
  let x:=F.p.y*k^2
  if i=F.q then ⟨1,F.a,F.b⟩
  else ⟨1+x,(x-1)*F.a-2*F.p.y*k*F.b,(x-1)*F.b+2*k*F.a⟩
def split (F:Atlas) (D:ℤ):=∃ k:ℤ,(F.q:ℤ)∣k^2+F.p.x*F.p.y*D
def conic (F:Atlas):=(F.q:ℤ)∣F.p.y+F.p.x*F.a^2+F.p.x*F.p.y*F.b^2
lemma algebra {K:Type} [Field K] (a b u v x y z r:K)
    (d:v+u*a^2+u*v*b^2=0)
    (e:r^2+u*v*(u*x^2+v*y^2+z^2)=0)
    (nu:u≠0) (nv:v≠0) :
    x+a*y+b*z=0∨∃ i:K,(1+v*i^2)*x+((v*i^2-1)*a-2*v*i*b)*y+((v*i^2-1)*b+2*i*a)*z=0:=by
  by_cases h:x+a*y+b*z=0
  · exact Or.inl h
  let L:=x+a*y+b*z
  let J:=a*z-v*b*y
  have t:u*v*L≠0:=mul_ne_zero (mul_ne_zero nu nv) h
  let i:=(r-u*J)/(u*v*L)
  have m:u*v*L*i=r-u*J:=mul_div_cancel₀ _ t
  refine Or.inr ⟨i,?_⟩
  apply (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero t nu)
  have q:=congrArg (fun w => (w+u*J)^2) m
  unfold L J at q
  linear_combination q+e - u*(z^2+v*y^2)*d
variable {F:Atlas}
lemma cover (hp:F.q.Prime) (h:F.conic) (hz:F.p.z=1)
    (x:¬ (F.q:ℤ)∣F.p.x) (u:¬ (F.q:ℤ)∣F.p.y) (v:Vec) (d:F.split (Q F.p v)) :
    ∃ i≤F.q,(F.q:ℤ)∣dot (F.line i) v:=by
  let:Fact F.q.Prime:=⟨hp⟩
  obtain ⟨r,e⟩:=d
  have a:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ F.q).mpr h
  have b:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ F.q).mpr e
  rw [show Q F.p v=F.p.x*v.x^2+F.p.y*v.y^2+v.z^2 by simp only [Q,mu,dot,hz];ring] at b
  push_cast at a b
  rcases algebra _ _ _ _ _ _ _ _ a b (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp x)
    (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp u) with l|⟨s,l⟩
  · refine ⟨F.q,le_rfl,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
    simpa [dot,line] using l
  refine ⟨s.val,(ZMod.val_lt s).le,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
  simpa [dot,line,(ZMod.val_lt s).ne,ZMod.natCast_zmod_val] using l
def parallel (q:ℤ) (a b:Vec):Bool:=decide (¬Dvd q b∧Dvd q (vc a b))
lemma par {q:ℤ} (p:Prime q) (a b v:Vec)
    (h:parallel q a b=true) (e:q∣dot b v):q∣dot a v:=by
  obtain ⟨f,g⟩:=of_decide_eq_true h
  have z:sm (dot a v) b=add (sm (dot b v) a) (vc (vc a b) v):=by
    simp only [sm,dot,add,vc,Vec.mk.injEq]
    exact ⟨by ring,by ring,by ring⟩
  have u:Dvd q (sm (dot a v) b):=by
    rw [z]
    exact dplus (dscale e _) ⟨dvd_sub (dvd_mul_of_dvd_left g.2.1 _) (dvd_mul_of_dvd_left g.2.2 _),
      dvd_sub (dvd_mul_of_dvd_left g.2.2 _) (dvd_mul_of_dvd_left g.1 _),
      dvd_sub (dvd_mul_of_dvd_left g.1 _) (dvd_mul_of_dvd_left g.2.1 _)⟩
  by_contra w
  exact f ⟨(p.dvd_or_dvd u.1).resolve_left w,(p.dvd_or_dvd u.2.1).resolve_left w,
    (p.dvd_or_dvd u.2.2).resolve_left w⟩
def ratio (v:Vec) (u:ℤ):Vec:=⟨v.x/u,v.y/u,v.z/u⟩
def spin (q i:ℕ):Mat :=
  let a:ℤ:=↑(i%20)*3-29
  let b:ℤ:=↑(i/20%20)*3-31+q%3
  let c:ℤ:=(↑(i/400%19)-9)*3
  let d:ℤ:=(↑(i/7600%19)-9)*3
  let u:=ratio ⟨a*a+b*b-c*c-d*d,2*(b*c-a*d),2*(b*d+a*c)⟩ 4
  let v:=ratio ⟨2*(b*c+a*d),a*a+c*c-b*b-d*d,2*(c*d-a*b)⟩ 4
  let w:=ratio ⟨2*(b*d-a*c),2*(c*d+a*b),a*a+d*d-b*b-c*c⟩ 4
  if q%3=1 then ⟨u,v,w⟩ else ⟨u,w,neg v⟩
end Atlas
open Atlas (spin)
open Cloth (Tiny)
def fcast {α:Type} (i:Nat) (f:Nat → α):α:=(i+1).casesOn (f 0) f
def nn (n i v:Nat):=(v >>> (n*i)) % (2^n)
structure Plan where
 q:Nat
 a:Nat
 b:Nat
 n:Nat
 r:Nat
 u:Nat
 h:Nat
 d:Nat
 w:Nat
 spinData:Nat
 stepData:Nat
 startData:Nat
 offsets:Nat
 code:Nat
namespace Plan
variable (P:Plan)
def M (k:Nat):=fcast k fun i => spin P.q (nn 18 i P.spinData)
def entry (k d:Nat):=nn P.d (3*k+d) P.stepData
def link (k d:Nat):=P.entry k d/16
def which (k d:Nat):=P.entry k d/4%4
def mode (k d:Nat):=P.entry k d%4
def payload (k:Nat) :=
 let l:=nn P.w k P.offsets
 let r:=nn P.w (k+1) P.offsets
 (P.code >>> l)%2^(r-l)
def J (v:Vec):Vec:=⟨v.y,v.x,-v.z⟩
def sw (z:Nat) (u:Vec):=if z%2=1 then J u else u
def post (z:Nat) (A:Mat):=if z%2=1 then Mat.mk A.b A.a (neg A.c) else A
def adj (z:Nat) (A:Mat) :=
 let B:=if z/2=1 then turn A else A
 if z%2=1 then post z ⟨J B.a,J B.b,J B.c⟩ else B
def hop (k d:Nat) :=
 let m:=P.mode k d
 post m (if m/2=1 then comp (trit (P.which k d)) (P.M k) else trit d)
def scale (k d:Nat):Int:=if P.mode k d/2=1 then 3*P.q else 3
def recolor (z a:Nat):=if z%2=1 then nn 4 a 0x45672310 else a
def step (a d b:Nat):=Nat.beq ((0x200040821800408000200410410080110800100000261 >>> (d*64+a*8+b))%2) 1
def first (k d x y:Nat) :=
 let z:=P.mode k d
 let f:=recolor z (y%8)
 let g:=recolor z (y/8%8)
 step (x%8) d (if z/2=1 then g else f) &&
 step (x/8%8) (P.which k d) (if z/2=1 then f else g)
def splitV (u:Nat) (x:Vec):=decide ((u:Int)∣x.x∧(u:Int)∣x.y∧(u:Int)∣x.z)
def brief (k:Nat) (v:Vec) :=
 decide (0<dot v v∧dot v v<10000000∧v.x%3=1) && splitV P.q (act (P.M k) v)
def follows (k d:Nat) (x y:Vec) :=
 P.brief k x && decide (act (P.hop k d) x=sm (P.scale k d) y)
def look:Nat → Nat → Nat → Nat → Vec
 | 0,k,a,i => if i%16<8 then face (a%8) i else lin (face (a/8%8) i) (P.M k)
 | s+1,k,a,i =>
   let d:=a/64%4
   lin (look s (P.link k d) (a/256) i) (P.hop k d)
def ans (k a i:Nat):=P.look (i/16) k a i
def det (x y z:Vec):=dot x (vc y z)
def reject (a b c d:Vec) :=
 decide (0<det b c d∧0≤det c a d∧0≤det a b d∧0≤det b a c)
def width (h:Nat):=5+Nat.log2 (h+1)
def noArc (h k a m:Nat) :=
 let atN:=fun j => nn (width h) j m
 let f:=fun j => P.ans k a (atN j)
 let b:=fun j => Nat.ble (atN j/16) (h+1)
 b 0 && b 1 && b 2 && b 3 && reject (f 0) (f 1) (f 2) (f 3)
structure Rec where
 word:Nat
 flag:Nat
 v:Vec
def Rec.rank (a:Rec):=a.flag/4
def Rec.cat (a:Rec):=a.flag%4
structure Box where
 valid:Bool
 stream:Nat
 ls:List Rec
def decode (i:Nat) :=
 let g:=fun j => (nn P.u j i:Int)-2^(P.u-1)
 Vec.mk (g 0) (g 1) (g 2)
def attach:Nat → List Nat → Box
 | t,[] => ⟨true,t,[]⟩
 | t,x::l =>
   let g:=t%2^(P.r+2)
   let u:=t >>> (P.r+2)
   let b:=attach (if g%4=2 then u >>> (3*P.u) else u) l
   ⟨b.valid,b.stream,⟨x,g,P.decode u⟩::b.ls⟩
def initial (k:Nat) :=
 let a:=tape (P.M k)
 P.attach (P.payload k) ((List.range 64).filter fun j => Nat.beq ((a >>> (1024*j))%2) 1)
structure Arc where
 x:Rec
 d:Nat
 y:Rec
def Arc.spell (a:Arc):=a.x.word%64+64*a.d+256*a.y.word
def visit (h k:Nat) (E:Nat → Box):List Arc :=
 (E k).ls.flatMap fun x =>
 (if h=0 then [0,1,2] else [x.word/64%4]).flatMap fun d =>
 (E (P.link k d)).ls.filterMap fun y =>
 if (if h=0 then P.first k d x.word y.word else Nat.beq (x.word/256) (y.word%(64*256^(h-1))))
 then some ⟨x,d,y⟩ else none
def stay (a:Arc) :=
 Nat.beq a.x.rank a.y.rank && Nat.beq a.x.cat 1 && Nat.beq a.y.cat 1
def easy (k:Nat) (a:Arc) :=
 Nat.blt a.y.rank a.x.rank ||
 (Nat.beq a.x.rank a.y.rank && Nat.beq a.x.cat 2 && Nat.beq a.y.cat 2 &&
  P.follows k a.d a.x.v a.y.v)
def play (h k:Nat):Nat → List Arc → Bool × Nat × List Nat
 | v,[] => (true,v,[])
 | v,a::l =>
   let u:=if stay a then v/2 else v
   if stay a && Nat.beq (v%2) 1 then
     let y:=play h k u l
     (y.1,y.2.1,a.spell::y.2.2)
   else if P.easy k a then play h k u l
   else
     let y:=play h k (u >>> (4*width h)) l
     (P.noArc h k a.spell u && y.1,y.2)
def round (h k:Nat) (E:Nat → Box) :=
 let z:=P.play h k (E k).stream (P.visit h k E)
 let b:=P.attach z.2.1 z.2.2
 Box.mk z.1 b.stream b.ls
def run:Nat → Nat → Box
 | 0,k => fcast k P.initial
 | h+1,k => fcast k fun k => P.round h k (run h)
def test (h k:Nat) :=
 let b:=P.run (h+1) k
 b.valid && (!(Nat.beq (h+1) P.h) || b.ls.isEmpty)
def board:=allN P.h fun h => allN P.n fun k => P.test h k
def diag (q:Int):=Mat.mk ⟨q,0,0⟩ ⟨0,q,0⟩ ⟨0,0,q⟩
def ortho (m:Mat) (q:Int):=decide (comp (turn m) m=diag (q*q))
def line3 (a:Vec) (z:Int) :=
 decide (¬3∣a.x∧3∣a.y+a.x∧3∣a.z-z*a.x)
def match3 (m:Mat) (q:Int) :=
 let I:=diag q
 decide (Dvd 3 (sub m.a I.a)∧Dvd 3 (sub m.b I.b)∧Dvd 3 (sub m.c I.c))
def tinyM (m:Mat):=decide (Tiny 200 m.a∧Tiny 200 m.b∧Tiny 200 m.c)
def cert (m:Mat) (q:Int):=tinyM m && tinyM (turn m) && ortho m q
def index (i:Nat):=nn (P.d-2) i P.startData
def family:Atlas:=⟨P.q,⟨1,1,1⟩,P.a,P.b,fun _ => 0⟩
def start (i:Nat) :=
 let k:=P.index i/4
 let m:=adj (P.index i%4) (P.M k)
 let g:=fun r => Atlas.parallel P.q r (P.family.line i)
 decide (k<P.n) && g m.a && g m.b && g m.c
def leg (k d:Nat) :=
 let j:=P.link k d
 let e:=P.which k d
 let m:=P.hop k d
 decide (j<P.n∧e<3∧comp (trit e) (P.M k)=comp (adj (P.mode k d) (P.M j)) (trit d)) &&
 ortho m (P.scale k d) && line3 m.a 1 && line3 (turn m).a (-1)
def ready (k:Nat) :=
 let m:=P.M k
 cert m P.q && ortho (turn m) P.q && match3 m P.q && match3 (turn m) P.q &&
 allN 3 (P.leg k)
def setup:=allN (P.q+1) P.start && allN P.n P.ready
structure Right:Prop where
 prime:P.q.Prime
 more:3<P.q
 conic:P.family.conic
 check:P.setup=true
 size:0<P.h
 book:P.board=true
variable {P:Plan} {D u:ℤ}
set_option maxHeartbeats 1200000 in
theorem Right.pos (h:P.Right):0<(P.q:ℤ):=by exact_mod_cast h.prime.pos
set_option maxHeartbeats 1200000 in
theorem Right.pr (h:P.Right):Prime (P.q:ℤ):=Nat.prime_iff_prime_int.mp h.prime
set_option maxHeartbeats 1200000 in
theorem Right.unit (h:P.Right):¬(P.q:ℤ)∣3 :=
 fun e => (show (3:ℤ)<P.q by exact_mod_cast h.more).not_ge (Int.le_of_dvd (by decide) e)
set_option maxHeartbeats 1200000 in
lemma Right.basicM (h:P.Right) {k:ℕ} (g:k<P.n) :
    cert (P.M k) P.q=true∧ortho (turn (P.M k)) P.q=true∧match3 (P.M k) P.q=true ∧
    match3 (turn (P.M k)) P.q=true∧∀ d<3,P.leg k d=true:=by
  have z:=all_ok ((Bool.and_eq_true _ _).mp h.check).2 k g
  simp only [ready,Bool.and_eq_true] at z
  exact ⟨z.1.1.1.1,z.1.1.1.2,z.1.1.2,z.1.2,all_ok z.2⟩
variable {m:Mat} {q:ℤ} {x y a b:Vec}
set_option maxHeartbeats 1200000 in
lemma runcomp (m n:Mat) (v:Vec):act (comp m n) v=act m (act n v):=by
  simp only [comp,act,dlin]
set_option maxHeartbeats 1200000 in
lemma sc {a b:Vec} (p:q≠0) (h:sm q a=sm q b):a=b:=by
  simp only [sm,Vec.mk.injEq] at h
  exact vext (mul_left_cancel₀ p h.1) (mul_left_cancel₀ p h.2.1) (mul_left_cancel₀ p h.2.2)
set_option maxHeartbeats 1200000 in
lemma turn_dot (m:Mat) (v w:Vec):dot (act m v) w=dot v (act (turn m) w):=by
  simp only [turn,act,dot];ring
set_option maxHeartbeats 1200000 in
lemma backwards (p:q≠0) (g:ortho m q=true) (e:act m x=sm q y) :
    act (turn m) y=sm q x:=by
  apply sc p
  rw [←act_sm,←e,←runcomp,of_decide_eq_true g]
  simp [diag,act,dot,sm,mul_assoc]
set_option maxHeartbeats 1200000 in
lemma same (p:q≠0) (g:ortho m q=true) (e:act m x=sm q y) (f:act m a=sm q b) :
    dot y b=dot x a:=by
  apply mul_left_cancel₀ p
  rw [←dot_right,←f,show dot y (act m a)=dot (act m a) y by simp [dot,mul_comm],
      turn_dot,backwards p g e,dot_right]
  simp [dot,mul_comm]
set_option maxHeartbeats 1200000 in
lemma phase (r:¬3∣q) (h:match3 m q=true) (e:act m x=sm q y) :
    y.x%3=x.x%3∧y.y%3=x.y%3∧y.z%3=x.z%3:=by
  have t (w l:Vec) (a:Dvd 3 (sub w l)):3∣dot w x-dot l x:=by
    rw [show dot w x-dot l x=dot (sub w l) x by simp only [dot,sub];ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left a.1 _) (dvd_mul_of_dvd_left a.2.1 _))
      (dvd_mul_of_dvd_left a.2.2 _)
  obtain ⟨a,b,c⟩:=of_decide_eq_true h
  have L:=t _ _ a
  have R:=t _ _ b
  have Z:=t _ _ c
  simp only [act,sm] at e
  simp only [Vec.mk.injEq] at e
  rw [e.1] at L
  rw [e.2.1] at R
  rw [e.2.2] at Z
  simp only [diag,dot,zero_mul,zero_add,add_zero,←mul_sub] at L R Z
  have g:Prime (3:ℤ):=Eleven.iPrime (by decide)
  have:=(g.dvd_or_dvd L).resolve_left r
  have:=(g.dvd_or_dvd R).resolve_left r
  have:=(g.dvd_or_dvd Z).resolve_left r
  omega
set_option maxHeartbeats 1200000 in
def mirror (z:ℕ) (x:Frm D u):=if z%2=1 then A x else x
set_option maxHeartbeats 1200000 in
lemma mval (z:ℕ) (x:Frm D u):(mirror z x).val=sw z x:=by
  unfold mirror sw;split <;> rfl
set_option maxHeartbeats 1200000 in
lemma ss (z:ℕ) (v:Vec):sw z (sw z v)=v:=by
  unfold sw;split
  · simp [J]
  · rfl
set_option maxHeartbeats 1200000 in
lemma cleanS (z:ℕ) {v:Vec} (c:Lane.Clean v):Lane.Clean (sw z v):=by
  unfold sw;split
  · intro q h t
    exact c q h ⟨t.2.1,t.1,by simpa [J] using t.2.2⟩
  · exact c
set_option maxHeartbeats 1200000 in
lemma ad (z:ℕ) (m:Mat) (x:Vec) :
    sw z (act (adj z m) x)=act (if z/2=1 then turn m else m) (sw z x):=by
  simp only [sw,adj,post]
  split_ifs <;> simp [J,act,dot,neg,sm] <;> constructor <;> first | ring1 | constructor <;> ring
set_option maxHeartbeats 1200000 in
lemma swsm (z:ℕ) (v:Vec) (a:ℤ):sw z (sm a v)=sm a (sw z v):=by
  unfold sw;split <;> simp [J,sm]
set_option maxHeartbeats 1200000 in
lemma post_eval (z:ℕ) (m:Mat) (v:Vec):act (post z m) v=sw z (act m v):=by
  unfold post sw;split
  · simp [act,J,dn]
  · rfl
set_option maxHeartbeats 1200000 in
def leftV (z:ℕ) (v w:Frm D u):=mirror z (if z/2=1 then w else v)
set_option maxHeartbeats 1200000 in
def rightV (z:ℕ) (v w:Frm D u):=mirror z (if z/2=1 then v else w)
set_option maxHeartbeats 1200000 in
lemma formFrame (h:P.Right) {m:Mat} (o:ortho m P.q=true) (r:match3 m P.q=true)
    {v:Frm D u} {x:Vec} (e:act m v=sm P.q x) :
    Q sys.wt x=D∧x.x%3=u%3∧x.y%3=u%3∧x.z%3=0:=by
  have a:¬(3:ℤ)∣P.q:=by
    intro a
    have:(3:ℕ)=P.q:=(Nat.prime_dvd_prime_iff_eq (by decide) h.prime).mp (by exact_mod_cast a)
    exact h.more.ne this
  obtain ⟨i,j,k⟩:=phase a r e
  refine ⟨?_,i.trans v.prop.2.1,j.trans v.prop.2.2.1,k.trans v.prop.2.2.2⟩
  rw [idn]
  exact (same h.pos.ne' o e e).trans ((idn _).symm.trans v.prop.1)
set_option maxHeartbeats 1200000 in
lemma getPair (h:P.Right) {k:ℕ} (g:k<P.n) (z:ℕ)
    (v:Frm D u) (w:Vec) (e:act (adj z (P.M k)) v=sm P.q w) :
    ∃ y:Frm D u,y.val=w∧act (P.M k) (leftV z v y)=sm P.q (rightV z v y):=by
  obtain ⟨t,o,a,b,_⟩:=h.basicM g
  have f:=congrArg (sw z) e
  rw [ad,swsm,←mval] at f
  split at f
  next l =>
    let p:Frm D u:=⟨_,formFrame h o b f⟩
    refine ⟨mirror z p,by rw [mval];exact ss _ _,?_⟩
    have c:=backwards h.pos.ne' o f
    simp only [leftV,rightV,l,if_true,mval,p]
    rw [ss]
    rw [mval] at c; exact c
  next l =>
    let p:Frm D u:=⟨_,formFrame h ((Bool.and_eq_true _ _).mp t).2 a f⟩
    refine ⟨mirror z p,by rw [mval];exact ss _ _,?_⟩
    simp only [leftV,rightV,l,if_false,mval,p]
    rw [ss]
    rw [mval] at f; exact f
structure Pair (P:Plan) (D u:ℤ) where
  k:ℕ
  x:Frm D u
  y:Frm D u
  ok:k<P.n
  rel:act (P.M k) x=sm P.q y
  good:Lane.Clean x∨Lane.Clean y
set_option maxHeartbeats 1200000 in
lemma goodPair {v w:Frm D u} (z:ℕ) (c:Lane.Clean v∨Lane.Clean w) :
    Lane.Clean (leftV z v w)∨Lane.Clean (rightV z v w):=by
  simp only [leftV,rightV,mval]
  split <;> rcases c with a|a
  · exact Or.inr (cleanS _ a)
  · exact Or.inl (cleanS _ a)
  · exact Or.inl (cleanS _ a)
  · exact Or.inr (cleanS _ a)
set_option maxHeartbeats 1200000 in
lemma enter (h:P.Right) (v:Frm D u) (c:Lane.Clean v)
    (s:P.family.split D):Nonempty (Pair P D u):=by
  have i:¬(P.q:ℤ)∣1:=fun t =>
    (show (1:ℤ)<P.q by have:=h.more;omega).not_ge (Int.le_of_dvd (by decide) t)
  obtain ⟨j,b,r⟩:=Atlas.cover (F:=P.family) h.prime h.conic rfl i i v
    (show P.family.split (Q sys.wt v) by rw [v.prop.1];exact s)
  have a:=all_ok ((Bool.and_eq_true _ _).mp h.check).1 j (Nat.lt_succ_of_le b)
  simp only [start,Bool.and_eq_true,decide_eq_true_eq] at a
  obtain ⟨⟨⟨l,x⟩,y⟩,z⟩:=a
  let m:=adj (P.index j%4) (P.M (P.index j/4))
  obtain ⟨w,e⟩:=Bound.mul_witness (p:=(P.q:ℤ)) (v:=act m v)
    ⟨Atlas.par h.pr _ _ _ x r,Atlas.par h.pr _ _ _ y r,Atlas.par h.pr _ _ _ z r⟩
  obtain ⟨t,_,f⟩:=getPair h l _ v w e
  exact ⟨⟨_,_,_,l,f,goodPair _ (Or.inl c)⟩⟩
set_option maxHeartbeats 1200000 in
lemma cleanMove (r:u%3≠0) {i j:Frm D u} {d:ℕ}
    (e:edge i d j) (c:Lane.Clean i):Lane.Clean j:=by
  intro b a x
  have m:=dvd_act (sys.V d) x
  rw [(reflect e).2.2] at m
  have l:¬(b:ℤ)∣3:=by
    intro t
    have w:b=3:=(Nat.prime_dvd_prime_iff_eq a (by decide:Nat.Prime 3)).mp
      (by exact_mod_cast t)
    subst b
    exact r (j.prop.2.1.symm.trans (Int.emod_eq_zero_of_dvd x.1))
  exact c b a ⟨((Eleven.iPrime a).dvd_or_dvd m.1).resolve_left l,
    ((Eleven.iPrime a).dvd_or_dvd m.2.1).resolve_left l,((Eleven.iPrime a).dvd_or_dvd m.2.2).resolve_left l⟩
set_option maxHeartbeats 1200000 in
lemma tile (h:P.Right) {k d:ℕ} (a:k<P.n) (b:d<3) :
    P.link k d<P.n∧P.which k d<3 ∧
    comp (trit (P.which k d)) (P.M k)=comp (adj (P.mode k d) (P.M (P.link k d))) (trit d):=by
  have l:=(h.basicM a).2.2.2.2 _ b
  simp only [leg,Bool.and_eq_true] at l
  exact of_decide_eq_true l.1.1.1
variable {i j:Pair P D u} {d:ℕ}
structure Go (i:Pair P D u) (d:ℕ) (j:Pair P D u):Prop where
  lt:d<3
  ne:j.k=P.link i.k d
  walk:∃ x y,edge i.x d x∧edge i.y (P.which i.k d) y ∧
    j.x=leftV (P.mode i.k d) x y∧j.y=rightV (P.mode i.k d) x y
set_option maxHeartbeats 1200000 in
lemma advance (h:P.Right) (r:u%3≠0) (i:Pair P D u):∃ d j,Go i d j:=by
  obtain ⟨d,x,l,e⟩:=EvenNet.move r i.x
  obtain ⟨a,b,c⟩:=tile h i.ok l
  let m:=adj (P.mode i.k d) (P.M (P.link i.k d))
  have eq:sm P.q (act (trit (P.which i.k d)) i.y)=sm 3 (act m x):=by
    rw [←act_sm,←i.rel,←runcomp,c,runcomp,e,act_sm]
  have g:=dscale (dvd_refl (P.q:ℤ)) (act (trit (P.which i.k d)) i.y)
  rw [eq] at g
  obtain ⟨w,f⟩:=Bound.mul_witness (v:=act m x) (p:=(P.q:ℤ))
    ⟨(h.pr.dvd_or_dvd g.1).resolve_left h.unit,(h.pr.dvd_or_dvd g.2.1).resolve_left h.unit,
     (h.pr.dvd_or_dvd g.2.2).resolve_left h.unit⟩
  obtain ⟨y,rfl,t⟩:=getPair h a (P.mode i.k d) x w f
  have p:edge i.y (P.which i.k d) y:=by
    refine ⟨b,sc h.pos.ne' ?_⟩
    rw [eq,f]
    simp [sm,mul_left_comm]
  have v:=i.good.imp (cleanMove r (show edge i.x d x from ⟨l,e⟩)) (cleanMove r p)
  exact ⟨d,⟨_,_,_,a,t,goodPair _ v⟩,l,rfl,x,y,⟨l,e⟩,p,rfl,rfl⟩
set_option maxHeartbeats 1200000 in
lemma Go.jump (s:Go i d j):act (P.hop i.k d) i.x=sm (P.scale i.k d) j.x:=by
  obtain ⟨x,y,e,f,l,_⟩:=s.walk
  rw [l,leftV,mval,hop,post_eval,scale]
  split
  · rw [runcomp,i.rel,act_sm,f.2,swsm,swsm]
    simp [sm,mul_assoc,mul_left_comm,mul_comm]
  · rw [e.2,swsm]
set_option maxHeartbeats 1200000 in
def Bad (D u:ℤ):=∀ i:Frm D u,¬H i
set_option maxHeartbeats 1200000 in
lemma sight (r:u%3≠0) (h:Bad D u) (v:Frm D u) :
    shade v<8∧shade (K v)=flipC (shade v)∧∀ j,0<dot (face (shade v) j) v:=by
  have f:=basic (a:=v.val.x) (b:=v.val.y) (e:=v.val.z)
    (by rw [v.prop.2.1];exact r) (by rw [v.prop.2.2.1];exact r) v.prop.2.2.2 (h v)
  exact ⟨f.1,f.2.1,f.2.2.2⟩
set_option maxHeartbeats 1200000 in
def Pair.color (i:Pair P D u):=shade i.x+8*shade i.y
set_option maxHeartbeats 1200000 in
lemma color (r:u%3≠0) (h:Bad D u) (i:Pair P D u) :
    i.color<64∧i.color%8=shade i.x∧i.color/8%8=shade i.y:=by
  have a:=(sight r h i.x).1
  have b:=(sight r h i.y).1
  unfold Pair.color; omega
set_option maxHeartbeats 1200000 in
lemma seen (r:u%3≠0) (h:Bad D u) (v w:Frm D u) (t:cert m q=true)
    (p:0<q) (e:act m v=sm q w) :
    (tape m).testBit (1024*shade v+8192*shade w)=true:=by
  obtain ⟨A,_,a⟩:=sight r h v
  obtain ⟨B,_,b⟩:=sight r h w
  simp only [cert,tinyM,Bool.and_eq_true,decide_eq_true_eq] at t
  have g:=Cloth.core (m:=m) t.1.1 t.1.2 A B a b
    (fun j => by rw [e,dot_right];exact mul_pos p (b j))
    (fun j => by rw [backwards p.ne' t.2 e,dot_right];exact mul_pos p (a j))
  have G:∀ x<8,∀ y<8,guardC.testBit (1024*x+8192*y)=true:=by
    intro x X y Y
    interval_cases x <;> interval_cases y <;> decide +kernel
  rw [tape,Nat.testBit_and,g,G _ A _ B];rfl
set_option maxHeartbeats 1200000 in
lemma shadeStep (r:u%3≠0) (h:Bad D u) {v w:Frm D u} (e:edge v d w) :
    step (shade v) d (shade w)=true:=by
  have k:allN 3 (fun d => cert (trit d) 3 &&
      allN 8 (fun a => allN 8 fun b =>
        !(tape (trit d)).testBit (1024*a+8192*b) || step a d b))=true:=by
    decide +kernel
  obtain ⟨x,y⟩:=(Bool.and_eq_true _ _).mp (all_ok k d e.1)
  have t:=all_ok (all_ok y _ (sight r h v).1) _ (sight r h w).1
  simpa only [seen r h v w x (by decide) e.2,Bool.not_true,Bool.false_or] using t
set_option maxHeartbeats 1200000 in
lemma tintS (r:u%3≠0) (h:Bad D u) (z:ℕ) (v:Frm D u) :
    recolor z (shade (mirror z v))=shade v:=by
  unfold mirror recolor
  split
  · change nn 4 (shade (K v)) _=_
    rw [(sight r h v).2.1]
    have g:=(sight r h v).1
    interval_cases shade v <;> decide
  · rfl
set_option maxHeartbeats 1200000 in
lemma starts (r:u%3≠0) (h:Bad D u) (s:Go i d j) :
    P.first i.k d i.color j.color=true:=by
  obtain ⟨v,w,a,b,e,f⟩:=s.walk
  obtain ⟨_,l,m⟩:=color r h i
  obtain ⟨_,n,o⟩:=color r h j
  rw [first]
  simp only [l,m,n,o,e,f,leftV,rightV,tintS r h]
  split <;> simp only [shadeStep r h a,shadeStep r h b,Bool.and_self]
set_option maxHeartbeats 1200000 in
lemma aa {m v:ℕ} {l:List ℕ} (a:m∈l) :
    ∃ x∈(P.attach v l).ls,x.word=m:=by
  induction l generalizing v with
  | nil => simp at a
  | cons y l ih =>
    rw [attach]
    rcases List.mem_cons.mp a with rfl|g
    · exact ⟨_,List.mem_cons_self,rfl⟩
    · obtain ⟨x,b,c⟩:=ih (v:=if (v%2^(P.r+2))%4=2 then (v >>> (P.r+2)) >>> (3*P.u)
        else v >>> (P.r+2)) g
      exact ⟨x,List.mem_cons_of_mem _ b,c⟩
set_option maxHeartbeats 1200000 in
lemma firstRec (p:P.Right) (r:u%3≠0) (h:Bad D u) (i:Pair P D u) :
    ∃ x∈(P.run 0 i.k).ls,x.word=i.color:=by
  have t:=seen r h i.x i.y (p.basicM i.ok).1 p.pos i.rel
  apply aa
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (color r h i).1,?_⟩
  rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq] at t
  rw [Nat.shiftRight_eq_div_pow,show 1024*i.color=1024*shade i.x+8192*shade i.y by
    unfold Pair.color;ring,t,Nat.beq_refl]
structure Line (P:Plan) (D u:ℤ) where
 x:ℕ → Pair P D u
 d:ℕ → ℕ
 s:∀ n,Go (x n) (d n) (x (n+1))
set_option maxHeartbeats 1200000 in
lemma trail (p:P.Right) (r:u%3≠0) (i:Pair P D u) :
    Nonempty (Line P D u):=by
  choose e f t using advance p r
  let x:ℕ → Pair P D u:=Nat.rec i (fun _ => f)
  exact ⟨⟨x,fun j => e (x j),fun j => t (x j)⟩⟩
namespace Line
variable (X:Line P D u)
set_option maxHeartbeats 1200000 in
def word:ℕ → ℕ → ℕ
 | 0,n => (X.x n).color
 | t+1,n => (X.x n).color+64*X.d n+256*word t (n+1)
variable (r:u%3≠0) (h:Bad D u)
include r h
set_option maxHeartbeats 1200000 in
lemma modC (t n:ℕ):X.word t n%64=(X.x n).color:=by
  have a:=(color r h (X.x n)).1
  cases t <;> rw [word] <;> omega
set_option maxHeartbeats 1200000 in
lemma modD (t n:ℕ):X.word (t+1) n/64%4=X.d n ∧
    X.word (t+1) n/256=X.word t (n+1):=by
  have a:=(color r h (X.x n)).1
  have b:=(X.s n).lt
  rw [word];omega
set_option maxHeartbeats 1200000 in
lemma short (t n:ℕ):X.word t n<64*256^t:=by
  induction t generalizing n with
  | zero => simpa only [word,pow_zero,mul_one] using (color r h (X.x n)).1
  | succ t ih =>
    have a:=(color r h (X.x n)).1
    have b:=(X.s n).lt
    have:=ih (n+1)
    rw [word,pow_succ]
    omega
set_option maxHeartbeats 1200000 in
lemma cut (t n:ℕ):X.word (t+1) n%(64*256^t)=X.word t n:=by
  have v:∃ k,X.word (t+1) n=X.word t n+(64*256^t)*k:=by
    induction t generalizing n with
    | zero =>
      refine ⟨X.d n+4*X.word 0 (n+1),?_⟩
      simp only [word]
      ring
    | succ t ih =>
      obtain ⟨k,e⟩:=ih (n+1)
      refine ⟨k,?_⟩
      rw [word,e];conv_rhs => rw [word]
      ring
  obtain ⟨k,e⟩:=v
  rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (X.short r h t n)]
set_option maxHeartbeats 1200000 in
lemma occurs {t n:ℕ} {a b:Rec}
    (l:a∈(P.run t (X.x n).k).ls) (x:a.word=X.word t n)
    (m:b∈(P.run t (X.x (n+1)).k).ls) (y:b.word=X.word t (n+1)) :
    Arc.mk a (X.d n) b ∈ P.visit t (X.x n).k (P.run t):=by
  rw [visit]
  rw [(X.s n).ne] at m
  refine List.mem_flatMap.mpr ⟨a,l,List.mem_flatMap.mpr ⟨X.d n,?_,
    List.mem_filterMap.mpr ⟨b,m,?_⟩⟩⟩
  · cases t with
    | zero => have:=(X.s n).lt;simp;omega
    | succ t => simp only [x,X.modD r h t n,Nat.succ_ne_zero,if_false,List.mem_singleton]
  · cases t with
    | zero => simp only [x,y,word,if_true,starts r h (X.s n)]
    | succ t =>
      simp only [x,y,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,
        (X.modD r h t n).2,X.cut r h t (n+1),Nat.beq_refl,if_true]
omit r h
end Line
set_option maxHeartbeats 1200000 in
lemma scaleOk (p:P.Right) (k d:ℕ):0<P.scale k d∧(3:ℤ)∣P.scale k d:=by
  have:=p.pos
  unfold scale
  split <;> constructor <;> first | positivity | exact dvd_refl _ | exact dvd_mul_right _ _
set_option maxHeartbeats 1200000 in
lemma forbids {v a b c d:Vec} (A:0<dot a v) (B:0<dot b v)
    (C:0<dot c v) (D:0<dot d v):reject a b c d≠true:=by
  intro h
  obtain ⟨t,u,w,z⟩:=of_decide_eq_true h
  have e:det b c d*dot a v+det c a d*dot b v +
      det a b d*dot c v+det b a c*dot d v=0:=by
    simp only [det,vc,dot];ring
  linarith only [e,mul_pos t A,mul_nonneg u B.le,mul_nonneg w C.le,mul_nonneg z D.le]
namespace Line
variable (X:Line P D u) (p:P.Right) (r:u%3≠0) (h:Bad D u)
include p r h
set_option maxHeartbeats 1200000 in
lemma positive (n j t m:ℕ) (b:m≤t) :
    0<dot (P.look m (X.x n).k (X.word t n) j) (X.x n).x:=by
  induction m generalizing t n with
  | zero =>
    have a:=X.modC r h t n
    obtain ⟨_,f,g⟩:=color r h (X.x n)
    rw [look,show X.word t n%8=shade (X.x n).x by omega,
      show X.word t n/8%8=shade (X.x n).y by omega]
    split
    · exact (sight r h _).2.2 j
    · rw [dlin,(X.x n).rel,dot_right]
      exact mul_pos p.pos ((sight r h _).2.2 j)
  | succ m ih =>
    obtain _|t:=t
    · omega
    obtain ⟨l,g⟩:=X.modD r h t n
    rw [look]
    simp only [l,g,←(X.s n).ne,dlin,(X.s n).jump,dot_right]
    exact mul_pos (scaleOk p _ _).1 (ih (n+1) t (by omega))
set_option maxHeartbeats 1200000 in
lemma possible (n t m:ℕ):P.noArc t (X.x n).k (X.word (t+1) n) m≠true:=by
  intro g
  simp only [noArc,Bool.and_eq_true,Nat.ble_eq] at g
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩:=g
  exact forbids (X.positive p r h n _ _ _ a) (X.positive p r h n _ _ _ b)
    (X.positive p r h n _ _ _ c) (X.positive p r h n _ _ _ d) e
end Line
set_option maxHeartbeats 1200000 in
lemma played {t k:ℕ} {a:Arc} (s:∀ m,P.noArc t k a.spell m≠true)
    {l:List Arc} {v:ℕ} (b:(P.play t k v l).1=true) (c:a∈l) :
    P.easy k a=true∨stay a=true∧a.spell∈(P.play t k v l).2.2:=by
  induction l generalizing v with
  | nil => simp at c
  | cons y l ih =>
    rw [play] at b ⊢
    split
    next e =>
      rw [if_pos e] at b
      rcases List.mem_cons.mp c with rfl|c
      · exact Or.inr ⟨((Bool.and_eq_true _ _).mp e).1,List.mem_cons_self⟩
      · exact (ih b c).imp_right fun g => ⟨g.1,List.mem_cons_of_mem _ g.2⟩
    next n =>
      rw [if_neg n] at b
      split
      next e =>
        rw [if_pos e] at b
        rcases List.mem_cons.mp c with rfl|c
        · exact Or.inl e
        · exact ih b c
      next k =>
        rw [if_neg k] at b
        obtain ⟨e,z⟩:=(Bool.and_eq_true _ _).mp b
        rcases List.mem_cons.mp c with rfl|c
        · exact (s _ e).elim
        · exact ih z c
set_option maxHeartbeats 1200000 in
lemma spell_ok (a b:Rec) (d:ℕ):(Arc.mk a d b).spell=a.word%64+64*d+256*b.word:=rfl
namespace Line
variable (X:Line P D u)
set_option maxHeartbeats 1200000 in
def hit (t n:ℕ) (a:Rec):=a∈(P.run t (X.x n).k).ls∧a.word=X.word t n
set_option maxHeartbeats 1200000 in
def live (t n:ℕ):=∃ a,X.hit t n a
variable (p:P.Right) (r:u%3≠0) (h:Bad D u)
include p r h
set_option maxHeartbeats 1200000 in
lemma onward {t n:ℕ} (g:t<P.h) {a b:Rec} (l:X.hit t n a) (z:X.hit t (n+1) b) :
    b.rank<a.rank∨b.rank=a.rank ∧
      (a.cat=2∧b.cat=2∧P.follows (X.x n).k (X.d n) a.v b.v=true ∨
       a.cat=1∧b.cat=1∧X.live (t+1) n):=by
  let y:=Arc.mk a (X.d n) b
  have j:y.spell=X.word (t+1) n:=by
    rw [word,←z.2,←X.modC r h t n,←l.2];rfl
  have ok:=all_ok (all_ok p.book _ g) _ (X.x n).ok
  have k:=(Bool.and_eq_true _ _).mp ok |>.1
  let i:=(X.x n).k
  let L:=P.play t i (P.run t i).stream (P.visit t i (P.run t))
  have V:L.1=true:=k
  have c:∀ m,P.noArc t i y.spell m≠true:=by rw [j];exact X.possible p r h n t
  rcases played c V (X.occurs r h l.1 l.2 z.1 z.2) with f|⟨f,w⟩
  · simp only [easy,y,Bool.or_eq_true,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at f
    rcases f with e|⟨⟨⟨e,u⟩,v⟩,o⟩
    · exact Or.inl e
    · exact Or.inr ⟨e.symm,Or.inl ⟨u,v,o⟩⟩
  · simp only [stay,y,Bool.and_eq_true,Nat.beq_eq] at f
    refine Or.inr ⟨f.1.1.symm,Or.inr ⟨f.1.2,f.2,?_⟩⟩
    rw [j] at w
    exact aa (P:=P) (v:=L.2.1) w
omit p r h
end Line
set_option maxHeartbeats 1200000 in
lemma lowRank {k:ℕ} (f:ℕ → ℕ) (l:∀ n≥k,f (n+1)≤f n) :
    ∃ m≥k,∀ n≥m,f (n+1)=f n:=by
  classical
  have ex:∃ a,∃ n≥k,f n=a:=⟨_,k,le_rfl,rfl⟩
  obtain ⟨m,b,e⟩:=Nat.find_spec ex
  have least (n:ℕ) (t:k≤n):Nat.find ex≤f n:=Nat.find_min' ex ⟨n,t,rfl⟩
  have d (n:ℕ) (t:m≤n):f n=Nat.find ex:=by
    induction n,t using Nat.le_induction with
    | base => exact e
    | succ n y ih => exact le_antisymm ((l n (by omega)).trans ih.le) (least _ (by omega))
  exact ⟨m,b,fun n t => (d _ (by omega)).trans (d _ t).symm⟩
namespace Line
variable (X:Line P D u) (p:P.Right) (r:u%3≠0) (h:Bad D u)
set_option maxHeartbeats 1200000 in
def noAxis:=∀ (v:ℕ → Vec) (s:ℕ),(∀ n≥s,P.follows (X.x n).k (X.d n) (v n) (v (n+1))=true) → False
include p r h
set_option maxHeartbeats 1200000 in
lemma advanceAll (q:X.noAxis) (t:ℕ) (g:t≤P.h):∃ k,∀ n≥k,X.live t n:=by
  induction t with
  | zero => exact ⟨0,fun n _ => firstRec p r h (X.x n)⟩
  | succ t ih =>
    obtain ⟨k,j⟩:=ih (by omega)
    letI:Nonempty Rec:=⟨⟨0,0,⟨0,0,0⟩⟩⟩
    unfold live at j
    choose! a l using j
    have rule (n:ℕ) (b:k≤n):=X.onward p r h (show t<P.h from g) (l n b) (l (n+1) (by omega))
    obtain ⟨m,b,w⟩:=lowRank (k:=k) (fun n => (a n).rank)
      fun n u => (rule n u).elim le_of_lt fun z => z.1.le
    have eq (n:ℕ) (u:m≤n) :=
      ((rule n (by omega)).resolve_left (not_lt_of_ge (w n u).ge)).2
    have ok (n:ℕ) (u:m≤n):(a n).cat≠2:=by
      intro e
      apply q (fun i => (a i).v) n
      have y (i:ℕ) (b:n ≤ i):(a i).cat=2:=by
        induction i,b using Nat.le_induction with
        | base => exact e
        | succ i o ih =>
          rcases eq i (by omega) with f|f
          · exact f.2.1
          · have:=f.1;omega
      intro i b
      rcases eq i (by omega) with f|f
      · exact f.2.2
      · have:=f.1;have:=y i b;omega
    refine ⟨m,fun n u => ?_⟩
    exact ((eq n u).resolve_left fun z => ok n u z.1).2.2
set_option maxHeartbeats 1200000 in
lemma endgame (q:X.noAxis):False:=by
  obtain ⟨k,z⟩:=X.advanceAll p r h q _ le_rfl
  obtain ⟨a,l,_⟩:=z k le_rfl
  obtain ⟨t,e⟩:=Nat.exists_eq_succ_of_ne_zero p.size.ne'
  have w:=all_ok (all_ok p.book t (by omega)) _ (X.x k).ok
  simp only [test,e,Nat.succ_eq_add_one,Nat.beq_refl,Bool.not_true,Bool.false_or,Bool.and_eq_true] at w
  have y:=List.isEmpty_iff.mp w.2
  rw [e,y] at l
  simp at l
end Line
set_option maxHeartbeats 1200000 in
def perp (x a:Vec):=sub (sm (N x) a) (sm (dot x a) x)
set_option maxHeartbeats 1200000 in
lemma perp0 (x a:Vec):dot x (perp x a)=0:=by
  simp only [perp,ds,dot_right,N];ring
set_option maxHeartbeats 1200000 in
lemma perpMove (p:q≠0) (g:ortho m q=true)
    (e:act m x=sm q y) (f:act m a=sm q b) :
    act m (perp x a)=sm q (perp y b):=by
  have t (x y:Vec):act m (sub x y)=sub (act m x) (act m y):=by
    simp only [act,ds];rfl
  rw [perp,perp,t,act_sm,act_sm,e,f,N,N,same p g e e,same p g e f]
  simp only [sub,sm,Vec.mk.injEq];exact ⟨by ring,by ring,by ring⟩
set_option maxHeartbeats 1200000 in
lemma sizePerp (x a:Vec):N (perp x a)=N x*(N x*N a-dot x a^2):=by
  simp only [N,perp,sub,sm,dot];ring
set_option maxHeartbeats 1200000 in
lemma smallPerp (c:Lane.Clean x) (p:10000000≤N x)
    (l:0<N a) (t:N a<10000000):0<N (perp x a):=by
  by_contra! z
  have w:perp x a=⟨0,0,0⟩:=by
    simp only [N,dot] at z
    apply vext <;> dsimp only <;> nlinarith [sq_nonneg (perp x a).x,sq_nonneg (perp x a).y,sq_nonneg (perp x a).z]
  have j:Dvd (N x) (sm (dot x a) x):=by
    have e:sm (dot x a) x=sm (N x) a:=by
      simp only [perp,sub,Vec.mk.injEq,sub_eq_zero] at w
      exact (vext w.1 w.2.1 w.2.2).symm
    rw [e];exact dscale (dvd_refl _) _
  obtain ⟨k,hk⟩:=Ham.clean_dvd (a:=dot x a) c (by omega) j.1 j.2.1 j.2.2
  have e:=sizePerp x a
  rw [w,hk,show N ⟨0,0,0⟩=0 by decide,mul_pow,sq (N x),mul_assoc,←mul_sub] at e
  have z:=(mul_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left (by omega))).resolve_left (by omega)
  by_cases b:k=0
  · simp [b] at z;omega
  have:1≤k^2:=by nlinarith [show k≤-1∨k≥1 by omega]
  nlinarith
set_option maxHeartbeats 1200000 in
lemma limits (p:P.Right) (i:Pair P D u) (g:10000000≤D) (f:P.brief i.k a=true) :
    0<N (perp i.x a)∧N (perp i.x a)≤D*(D*10000000):=by
  simp only [brief,splitV,Bool.and_eq_true,decide_eq_true_eq] at f
  obtain ⟨⟨l,t,_⟩,r⟩:=f
  have dx:N i.x=D:=(idn _).symm.trans i.x.prop.1
  have th:N a<10000000:=t
  constructor
  · rcases i.good with c|c
    · exact smallPerp c (g.trans dx.ge) l th
    obtain ⟨b,e⟩:=Bound.mul_witness (p:=(P.q:ℤ)) (v:=act (P.M i.k) a) r
    have o:=((Bool.and_eq_true _ _).mp (p.basicM i.ok).1).2
    have d:N b=N a:=same p.pos.ne' o e e
    have w:=perpMove p.pos.ne' o i.rel e
    have t0:N (perp i.y b)=N (perp i.x a):=same p.pos.ne' o w w
    rw [←t0]
    exact smallPerp c (by rw [←idn,i.y.prop.1];exact g) (by rw [d];exact l) (by rw [d];exact th)
  · rw [sizePerp,dx]
    apply mul_le_mul_of_nonneg_left _ (by omega)
    exact (sub_le_self _ (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left th.le (by omega))
set_option maxHeartbeats 1200000 in
lemma reduce3 (w v:Vec) {z:ℤ} (l:line3 w z=true) (e:3∣dot w v) :
    3∣v.x-v.y+z*v.z:=by
  obtain ⟨a,b,c⟩:=of_decide_eq_true l
  apply ((show Prime (3:ℤ) from Eleven.iPrime (by decide)).dvd_or_dvd
    (show 3∣w.x*(v.x-v.y+z*v.z) from ?_)).resolve_left a
  rw [show w.x*(v.x-v.y+z*v.z)=dot w v-(w.y+w.x)*v.y-(w.z-z*w.x)*v.z by unfold dot;ring]
  exact dvd_sub (dvd_sub e (dvd_mul_of_dvd_left b _)) (dvd_mul_of_dvd_left c _)
set_option maxHeartbeats 1200000 in
lemma congrZero (r:u%3≠0) (v:Frm D u) (z:Vec)
    (l:3∣z.x-z.y+(-1)*z.z) (a:3∣z.x-z.y+1*z.z) (e:dot v z=0):Dvd 3 z:=by
  have k:=v.prop.2
  have p:3∣v.val.y*(z.x+z.y):=by
    rw [show v.val.y*(z.x+z.y)=dot v z+(v.val.y-v.val.x)*z.x-v.val.z*z.z by unfold dot;ring,e,zero_add]
    exact dvd_sub (dvd_mul_of_dvd_left (by omega) _) (dvd_mul_of_dvd_right (by omega) _)
  have w:=((show Prime (3:ℤ) from Eleven.iPrime (by decide)).dvd_or_dvd p).resolve_left
    (fun e => r (k.2.1.symm.trans (Int.emod_eq_zero_of_dvd e)))
  unfold Dvd;omega
set_option maxHeartbeats 1200000 in
lemma bystep {s t:ℤ} {v w:Vec} (g:3∣s) (p:0<t)
    (e:act m (sm t v)=sm s w) (a:Dvd t w):3∣dot m.a v:=by
  obtain ⟨y,rfl⟩:=Bound.mul_witness a
  rw [act_sm,show sm s (sm t y)=sm t (sm s y) by simp [sm,mul_left_comm]] at e
  have f:=sc p.ne' e
  exact (show Dvd 3 (act m v) by rw [f];exact dscale g _).1
set_option maxHeartbeats 1200000 in
lemma stepInfo (p:P.Right) (s:Go i d j) :
    ortho (P.hop i.k d) (P.scale i.k d)=true ∧
    line3 (P.hop i.k d).a 1=true∧line3 (turn (P.hop i.k d)).a (-1)=true:=by
  have l:=(p.basicM i.ok).2.2.2.2 _ s.lt
  simp only [leg,Bool.and_eq_true] at l
  exact ⟨l.1.1.2,l.1.2,l.2⟩
set_option maxHeartbeats 1200000 in
lemma Go.push (p:P.Right) (s:Go i d j) (a:P.follows i.k d x y=true) :
    act (P.hop i.k d) (perp i.x x)=sm (P.scale i.k d) (perp j.x y) :=
  perpMove (scaleOk p _ _).1.ne' (stepInfo p s).1 s.jump (of_decide_eq_true ((Bool.and_eq_true _ _).mp a).2)
set_option maxHeartbeats 1200000 in
lemma addThree (p:P.Right) (r:u%3≠0) {j':Pair P D u} {e:ℕ}
    (s:Go i d j) (t:Go j e j') (g:P.follows i.k d x y=true)
    (b:P.follows j.k e y a=true) (k:0<q)
    (l:Dvd q (perp i.x x)) (m:Dvd q (perp j.x y)) (n:Dvd q (perp j'.x a)) :
    Dvd (3*q) (perp j.x y):=by
  obtain ⟨z,w⟩:=Bound.mul_witness m
  have E:dot j.x z=0:=by
    apply mul_left_cancel₀ k.ne'
    rw [←dot_right,←w,mul_zero,perp0]
  have f:=backwards (scaleOk p _ _).1.ne' (stepInfo p s).1 (s.push p g)
  have h:=t.push p b
  rw [w] at f h
  have R:=congrZero r j.x z (reduce3 _ z (stepInfo p s).2.2 (bystep (scaleOk p _ _).2 k f l))
    (reduce3 _ z (stepInfo p t).2.1 (bystep (scaleOk p _ _).2 k h n)) E
  rw [w,mul_comm]
  exact ⟨mul_dvd_mul_left _ R.1,mul_dvd_mul_left _ R.2.1,mul_dvd_mul_left _ R.2.2⟩
set_option maxHeartbeats 1200000 in
lemma clearAxis (p:P.Right) (r:u%3≠0) (g:10000000≤D) (X:Line P D u):X.noAxis:=by
  intro f s l
  have d (k n:ℕ) (b:s+k≤n):Dvd ((3:ℤ)^k) (perp (X.x n).x (f n)):=by
    induction k generalizing n with
    | zero => simp [Dvd]
    | succ k ih =>
      obtain _|n:=n
      · omega
      rw [pow_succ']
      exact addThree p r (X.s n) (X.s (n+1)) (l n (by omega)) (l _ (by omega)) (by positivity)
        (ih _ (by omega)) (ih _ (by omega)) (ih _ (by omega))
  obtain ⟨k,e⟩:=pow_unbounded_of_one_lt (D*(D*10000000)) (show (1:ℤ)<3 by decide)
  obtain ⟨a,b⟩:=limits p (X.x (s+k)) g ((Bool.and_eq_true _ _).mp (l (s+k) (by omega))).1
  exact (b.trans_lt e).not_ge (Int.le_of_dvd a (dd _ (d k (s+k) le_rfl)))
end Plan
end Beam
end PowerEight.Fan
namespace PowerEight
open Fan Fan.Beam Fan.Beam.EvenNet Fan.Beam.Levels
namespace Fan.Beam.Plan
set_option maxHeartbeats 1200000 in
lemma wins (three:Three) {P:Plan} (h:P.Right) {D:ℕ} {u:ℤ}
    (s:UseD D u) (a:10000000≤D) {d:ℕ} (p:(d^2+D)%P.q=0):Grit D u:=by
  unfold UseD at s
  have r:u%3≠0:=by omega
  obtain ⟨w,g,t⟩:=Lane.primitive three (n:=D) (by omega)
  obtain ⟨⟨i,b,c,k⟩,e⟩:=EvenNet.orient r (by omega) w t
  subst w
  have clean:Lane.Clean i:=by
    intro q z l
    apply g q z
    fin_cases k <;> cases b <;> cases c <;> simp [variant,rot,varied,sg,Ham.cyc,Dvd] at l ⊢ <;> tauto
  have s0:P.family.split D:=by
    refine ⟨d,?_⟩
    change (P.q:ℤ)∣(d:ℤ)^2+1*1*(D:ℤ)
    rw [one_mul,one_mul]
    exact_mod_cast (Nat.dvd_of_mod_eq_zero p)
  obtain ⟨j⟩:=enter h i clean s0
  obtain ⟨X⟩:=trail h r j
  by_contra n
  refine X.endgame h r ?_ (clearAxis h r (by omega) X)
  rintro ⟨v,m,y,z,w⟩ f
  rw [idn] at m
  apply n
  exact ⟨v.x,v.y,v.z,⟨by simpa only [sq,N,dot] using m,y,z,w⟩,f⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
def q13:Plan:=⟨13,0,5,5,2,4,1,7,8,0xfddc3eb90fabc37acd1d33,0xe1a302a0059014162a3509d049,0x458a6015b46a62080,0x8c7864343400,0x85632299241837100089c20836953625662⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
lemma rq13:q13.Right:=⟨by decide,by decide,by unfold Atlas.conic;decide,by decide +kernel,by decide,by decide +kernel⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
def q17:Plan:=⟨17,0,4,6,2,7,1,7,10,0x3eb50dec74e551365a3f7213928,0x1425a1693232808491101e0398ec65c4,0x4555832a2e338352362080,0x32a7616644cb527000,0x163de05b04c3b04c7b02c2041825020c128106090408304a041825020c12810609408304a041825020c124877046c5816c10328e093d7cec81ebe7c49156fdf2631e3b0c3b9a41b999828c9ebb7c49020c424037056c5186f9d9204f5fac89af8e4110d7bb6⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
lemma rq17:q17.Right:=⟨by decide,by decide,by unfold Atlas.conic;decide,by decide +kernel,by decide,by decide +kernel⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
def q19:Plan:=⟨19,1,6,7,3,6,7,7,11,0x139404d921525147424fe0837b651d59,0x11705b464c09e828436531232d25068726200,0x6ce399552bc1a8538a0a62080,0xc0170eaf4d06fc88898000,0x46184cebcd990c42763ca03b8c6f36604176d53023b7c123417087085d81d401e055b5103e8103ec07a5f0e44bf380814aaa9bca52f0843c21c21c300836a51b16691ee28767b4c16a184d45d56cc12120fe113be5a2a79c04e9ed9bca5297c210f0843c212c9ae1b20d7440bc93a9810a41d9708363610bb6ce6084580f7ce3f2d10bd6074c05c3097d918424560324560270c0daaa48379c01a67915083680ec0982184504308a08611410c2209208611410c2282184504308a08611410c22⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
lemma rq19:q19.Right:=⟨by decide,by decide,by unfold Atlas.conic;decide,by decide +kernel,by decide,by decide +kernel⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
def q31:Plan:=⟨31,4,13,10,4,9,6,8,12,0x386ad32fc36eece1fb309f1749c4f210fb0c5d3113324,0x78747018063381598687508844212a9462699168670a37103b1402412b24,0x8911437413d91a53610a42958ce81a24b71b607510308100,0x8886fa53d3bd3513453391a615803d000,0xb0075e354daa8c9186a83c89250c78c1e0e17e082083e082083d007be4103bea4924930ab00b7041057b04dc510c30410511588370242490e8cb49c7ebbdf617c1041041f82082403e57647124900c309835804a0ac1a18358048906b81c1041041074036a78a28040ab5462f128c1a1f691103f5defb0be08208314025c9e0820f244250409fc104188779e20ee2a06e29d86240028a0004002d82734ef0906f20002084080000004100f581d15441b81201b87465a4c40ddefb0be0820820fc104104185d819bc924927955811a0820e9e8202d8748d86114520014807bce0104808c060c1c84a24a961e5d3a4b041dc4b010c104081c060235803be392012213f0410787604082810080c10623041c1⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
lemma rq31:q31.Right:=⟨by decide,by decide,by unfold Atlas.conic;decide,by decide +kernel,by decide,by decide +kernel⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
def q37:Plan:=⟨37,0,6,12,3,6,3,8,11,0x4e4e971804cca174a04d90939903df20c2804f221361a28d452051,0x538954a83491712827140209b8b4b099a4303895a074222911080755805a624965416966,0x85b6c9ab055a5b94f259aa89e42dd39a86059c5d851134340c288100,0x429732d7970ae13e46889412815a1ec1f800,0x4a555441d6043e1094e2d830d0800084294a4d6040ec30981a5003be2f9e711358114104c5b06b290a874f6c45035c38189ab60993b0443b06461de63d8b49d8a4b0ac0200c295146c5026379b5400c231d6cf1121571e844876013841b414a00ab0690245bcd3b1408ebcda99002409d8600000000060d700208400c4a3619a3619b50c2a⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
lemma rq37:q37.Right:=⟨by decide,by decide,by unfold Atlas.conic;decide,by decide +kernel,by decide,by decide +kernel⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
def q47:Plan:=⟨47,2,18,12,3,6,1,8,11,0x30af0fda43ebd93c9c4e5d8e1e93162958a92997535e43f90939a2,0x923927800a6685630bb84610a1785418b4428369051b45b35571a8a4517994332926309b,0x461a668a7b490efba5a86b1939f8c72d33eba1b68d7525de5a406055c09851014a308100,0x43b845011e2b6a5e2bb12f9db1fc38038800,0x201bc1101dcc080ec090ec099a18543d810eb6f2888767b4c08215d16122ee020d8c008e184408db3dc858373103636ec19023085d555d4aad9a8460c5b8b1755b340f42a01207a154207a15041b1276180760c0b60cc36ac9762d0b608c011db3980800119e77007b0640c4ec3156c318db794046184c46300306f0106c5056f300508423ad9ee⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
lemma rq47:q47.Right:=⟨by decide,by decide,by unfold Atlas.conic;decide,by decide +kernel,by decide,by decide +kernel⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
def q53:Plan:=⟨53,0,23,15,4,6,6,8,11,0x174ae3176932c2480ecfaae5c508d8872fdb9360e3deb920155df516e9a3162177a8,0xa7812b45b0ea8523ab180601e641b8a22a846531d8080711b742e9917896977198d13864d46139cac550c954c2,0x852abdf3e9aef9672b753638a7a4fe25981452db4c6f0f0b95a8eb1b86825392075c61440b308100,0xdf99fef0d8ca231f2063ed6a8c59381f928e3144a800,0x75e6c65ec38841b8802a000004124213915af081060c182bb6a85b05dc081b49228060884183064230c2103c5009220c182156042a30c21030ec098a01303ac183608383060a761c8b609c075e78230942035e2032aa71b060c1833000099a18468ac1724836083820e083839a1902000326864089040ac201d6de1b15d3181a0c1830503dc10ec1932692108c26692108c7329ea1b041c1070608f6092000212211820e083820e0838b604ac3b88760c931c3084490019060c1c76ce103a81b92760c8a48060103d38503d384a1d3d436083820e0820d6053d2ab61020f149⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
lemma rq53:q53.Right:=⟨by decide,by decide,by unfold Atlas.conic;decide,by decide +kernel,by decide,by decide +kernel⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
def q59:Plan:=⟨59,1,23,17,3,11,4,9,12,0x1397e5c50132e62f1e087322fc817460210491d7155564bc2c5c5993c205ba60f4923f91139a4,0x3d544a93d9d1c30409064a44a5b88476663c394e6d648b2848631d295e2aa6826d8864118e5a6cb4a40430172096568515c115100640a2d0c00,0x8284d3246b52b75c5db0d7ae489f1ea601266bd53c70c5a953cd051d0a38c8704893b05658dac0c2d31350252203860a101820200,0xf2de51e51e51c95b79a889218207e17135d047c3a32ae2151ae000,0x604cb82ed52ea9612a755cb9c40e5297b5b06ab60c3d890300c6252807de0507de4081d94505df2fd1fabf53200fde03c103001f9558118a0ab8cd6b68d445d0c316c118f609b86c3924094bf1803004404a527cde14b5127d8ab6284c07b018efde0cc10115059358143b70d6a81b5c3d047a120224100e0241332204c108322ed811a907775ec100c3bc876082206d2c890260940265c06cee9cf709e0aa24a2293d81882077891d85812077d4a0014206bab242aeadadd04de604bf57f624a514ed9926314a882b0e9081aea0ab021e01bfb7fc60362d830841b493b0c560129000100e06c0713010764e700e09c0431204c1982028205706d035b18378ec4b009485d81cbeb7d8fd450020fc0112201c0d8382040ac87b5ad083688f61c0760178625fec01802220009842759df88103b22501dc0080704e02188506b018820565703fd7f6ff8d0691ad6e906d6d5d0e1e94a529b8552e068b12c46766227294b8205745ad6c5b06b812fedfa893049f396af0849f6c5455120aec3cb91fbc108322294bf6b5adc3699f02694482b8cfaaa22a0b42b2a36034018026a21bec4812806e4a1ee24401fec0d80e22415b1455b144100200c013400803004d00200c01302004018026801006008a004018026801006009a004018026801006009a004018026⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
lemma rq59:q59.Right:=⟨by decide,by decide,by unfold Atlas.conic;decide,by decide +kernel,by decide,by decide +kernel⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
def q61:Plan:=⟨61,0,11,18,3,6,5,9,11,0x6b418fb365547d55bf4e6d8bc16299bd779621099041e315d9b0263f9591cdf481dd90a728d552055,0x2802048c9d0b44398cb248123cdc6395bb622ad3153d484db6a44596c438844100754a9542e05c0d8f0c561125ec212aa0cd6503521a049982a461306,0x105144c6c28ac91153605b19884998b5c747237505ebe530dc965abe03f6ec5e3b6ae1a1160256281e692a106910173860a101820200,0x195f1a634bab5e29447e893035cd39a70c9851c9100e20a014000,0x1080d6490d0c3087a09f26de500a42e490d84384386736f288558b7a4836b1836b0200c0ec1146c119ed3916c1950379483792408c400000005b04516185100916f29d832040109d8329e86230f621d8320000108008c23055b01657492300eaa7370843c21c21487701036a8b608d20dc6060f514e6de52f848aa14030ee08620806d80a1004dba0801d3d46008032e1c5cb0107032c00980210803f8421087e10843e0414a5136c05003a6306c30c2906f430ef32026495540aad8661d8208b0c280c56c3000014⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
lemma rq61:q61.Right:=⟨by decide,by decide,by unfold Atlas.conic;decide,by decide +kernel,by decide,by decide +kernel⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
def q67:Plan:=⟨67,1,20,21,3,8,2,9,12,0xbf8a3f630fb346c090c2822f230c5742109104443ea68f7ca4741536725c608e1cd4d73135fa5b8d1ad0437b551d55,0x489b32559ae20a519d45665192aa54201b6431c40f87a3c074357095e611b441d8824b431c147485204832943c11d04a055d11d23618c8654d514311870458ae8d006309accc00,0x4a65e97734631f2d34ab59f1c7920a89750928e5a153395cc824551b5a362ca12c64323b1203c66e038234d072f60b031e509101c304ca101820200,0xa49a399e49a78788507d272a6c965b60457e49e4223d13a43262a821617515c000,0x1495015a056087604076041688843b0211b0418500605750405650358010558349180641c249b9080463ababa90f6082ee3fd01de25014a5200a8241ae904b04acf993318959f326f2c03dba98a5416db3e64d085b67cc9925ec516c3972b0a5898784316946ee18733770c39bd00414a4d60d0ef210ee043a1d20604c52e2bae3191841b188521688081ae39e279f30340379415f5f9ed4c0209ac188998d8cc08ec38e3b5611b0e143de190837b7e50005614104027a7c9cd4877808362281f5edf9448009b40ad0fb03026072948cd8624000007787907608916e0916e5c0e90302629707d6f626a360c545de63b160a02820026b0687790877029a93bca81bcca5021002809ac38080ab810003743f0993d0cc3d04fc00014a44210880818134040c09a020604d010302680818134040c09a0206045010302680818134040c09a020604d0103026⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
lemma rq67:q67.Right:=⟨by decide,by decide,by unfold Atlas.conic;decide,by decide +kernel,by decide,by decide +kernel⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
def q71:Plan:=⟨71,4,14,18,4,6,9,9,12,0x410d0843a2ff01b03a316b975004fda18da1547bd0408309b900ee56285ad1a650b57782637b4d8ad,0x15504782cd145503905d4ca8a9cc646a0aa08b2b74b88db4796244c621a32b544098013ac88f85340068600da0570563c4598224483648ae205c29eca0,0x62a88a3427511a82edcaf8c2cdbe8eb548f6a9c5027e986a574541937a789452ece1375d10cc3801de36567dc0e64d182c02a12202c24e1828143101820200,0xbe3bc5b86aeaaa4a0686676672068459b56953e4913d52b7127069000,0x402082411cf68d50b79548001ac02af861180d41ec59b14557209211800187169ecc3b068c018100a5248673041c107041c1a3064015d008b60c405428026e640aeaaa7080f04107820e082080cb93a80228e103df00fb0ba60820825d6042d10ab8d820880d7b1447b0e1d50080155480a008b28df3ce7000f05ec07102083c1041e083c08a3c1041820571b041c4551b0c169dc08000908237cf39c0e083820e083b8223c1041e0820f115119b0090d64906010e0a80f04107820e083a26220f6005c0041e083b8a87a08104200114aad8d540603ac0a00767b464ec30975380836862d820000aab00875538ca60b00f041c107041d147101c10ec090837a88c2a25d3db38807820e08382091960656c008a3e0820e0d600504106ada329d863aa008c2aac6c1834195538d219f041041401fc1041041f820820f82083d144847c1041072ab06a60820a7a18a7618bb0008abb0c2110ac6630331508b0188820e083820e083a2103df306091aa4397c308d4977954c821906a2800c⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
lemma rq71:q71.Right:=⟨by decide,by decide,by unfold Atlas.conic;decide,by decide +kernel,by decide,by decide +kernel⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
def q73:Plan:=⟨73,0,27,23,4,9,4,9,13,0xc5784f0c9ad0845085334a3d2a190815c729b0284828532d22f06174726448530083e9c177985d3a977e24fea1b00037add1d37,0x69329866b0085896211b214a08a150002de45b63a6da8920200c32507cb113497680ddc08a3d514e23175212404923452262962bc0b2793b506610a82a1866e85c59566b95b582aaa254a994359,0x1057289ebe5e8e30e4c46cd57f36c512e78b45851ceb12a059937704ca56d5283a65321ad4e2554906ae4441f006bc42a5c2e684982c509101f3860a101820200,0x828bedde82edd71ab5a99f0c525cbac291b48573a198b8b8a51f2068e1c6ac33d13208a42f2000,0x4f61f203961b074b101045b0e798c20812492c3dde4f20a2bde0f0409fb0d838c4104fa1f60384da1c1820e4c04a082b689af6280b609c5b0e4802190180840004120181560c2ee83c2820ec025037316c386130782048110f80c046149ac0849ac384481bf9f6501c92548ac120810f61c881b42362c841b9a000f77abec615176daa948bb6d54a27c65c6521ed83de24924f145178a2eae6ee92ac11de248106b008451701030502250a8384b16f02d817403739837848773987789877a98b7a02010180842402030108480406021010080c0421488040602140203010a010180850080c04280406021402030108c7bb8df697037f3eca050e6084800184b4ca6e329a6537194d329b8ca12081d94e492212a4a26babc5141141f8a28048040a4dd6db552b63197195b18cb8cad8c65c657922124926085015c5fc0145145403737c515d704820530ef320884bd5f630a5560270680c04a100304af699a1d832ad866e48048396061a45429528048a852a578dc1e1a9124930ab021e1015b00452058c1bc39228b097db8d2821815d304007a8000492498a0205748125010c88488914aa84a48a554252452aa12b911b86c1d224927e08228a2fc9145604c1201e4984b8806e690f76ad860106f4f77abec600c0000200f57d850f74934a3fba50651fdd28328fee941946785d8192492492870c0ae14bac28114515faec7c05841bc3148200005005⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
lemma rq73:q73.Right:=⟨by decide,by decide,by unfold Atlas.conic;decide,by decide +kernel,by decide,by decide +kernel⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
def q79:Plan:=⟨79,4,33,22,5,12,5,9,12,0x40fd939382ff598ddd64f34d89d54815b31e394758d8d5ec19364022998876e2fc396b664f0393cd654a94fab83d15886f6,0x2765670c0e330435055222254895b4d590d59628b94351a607219e904b8aba1ea4b9011ec8d48a2501e0cb1aa60286318be18ee82bcc9e63a621a52c12108a94b118441c8e7205ce1cc51,0x445da89aceea9daf067423c1e486253dfba2c547834c8d4d45b1591b1b44fb702d89c3a0666bd046a62e4ace4395ef90c46301e1170d18271cb140a481501c302ca101820200,0xf1ce86dafd57cd7c87c14b0ca3694f92891a7fc70261a60c5dc55a3c32eb20c0ea000,0x800815d300af6daa912184080bf18240001226123be002041c28c98f837c270c142a360c3e242091220400083048f61c0b609281b80c00100020564835801311d38a658601802024020faf2bc1861180122401c85081d823900025ff603601c3098037f87ec150247616101200f0b02b15f8c618285103686a1ee2106c59012242097808158509162f7e73e19fc601e01c105f1300100900228480122600dfb1fe0540e20126b0200eb009c2c0ae31c57860b46c39c480123048c81818589003022449641ae0402ae9c288a91b256330c000055a7b0a7608e1d833c48c1800480083080981280a8071443020718b260103f0a142a361843b06380380780d0c306090025ff5fe1fb0504c0c098c28548f794037147b06508000097f77f57fb0c2420c9f53b08300000908af6912daa182d1b0630024000122415b0365fba01e028500c081040efadc30020487caac3842850ad1f1fb82a182bfbbfabfa825037a53b0ce8d813e24489123048851820570850a007b0617b4e6906e11ec18401012ffb00f01a1848810106d356c1148379c45b90b608860001012ff6fea180090000009116c0537ee80a8071403020718500b4f0a142b47e0ac7e860afeefeafea0bf122448900244100574c04589cfbdf867f1807807041691ef3c4c00400c020a1240489⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
lemma rq79:q79.Right:=⟨by decide,by decide,by unfold Atlas.conic;decide,by decide +kernel,by decide,by decide +kernel⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
def q89:Plan:=⟨89,0,34,26,4,8,5,9,13,0x2f0b96b7a21b88872e40f88f4424431d1fef6bf0996fb4d9516b54273ed7b1a318011753554eca955228a177ae4d6f1136f6cd69a9d43f91939a6,0x27736c82e96a6084a11e7846032c061902229eb031425d20000585614f441de24a4268168e8e5518e4e0d82b38070a69d65266685b2c460aa721d4a6d9255d242994b0865246b831f00c8a3506b343ac51227698a5863117,0x10574a6296cc8510d667d727859048f7cda931a65d7c69d789434afc9dd0346fcd478648eab070396b71591767a7d9940ec4b2ac9bc7a8b684c7b2154480f133832d182c3aa12203860a101820200,0x4a7628d0f183dbcd5c1cd796aa32e183eb00564212cff26d535498d8b7052d27d107c7ce34612a8690170000,0x1560420602060428081810a02060428081810852202060428081810a02060428081810a02060428081810884b030008316a10430c1afafcfc709820e80a243b00d8089a8a54cce050292ad8ead7924e0838a2af618a93b8c60de441dc5bb0e521dc6a26e2ad8220126180004800ad80b4c4de90101444c84cb5e492493e082083081aea7145174ec59520dc0850924860c61083040ac83ebac09c40aa11841b539a68081b13090e14526b0a820856baa5394d20dcb45177757b19170c2ab16932d0ab015a96e8e03a28bbbdba8c888a09112e04042409c401c107201ae2897b7b390232271a4e105140f1ec3a0b6083cd35134d16c107181811800606dda863f78088c1f67235aaa9fa808c6b6c756bc181970798620218828492480493e0f6064e183df5e0f600782082082002082083c102b0dfe5815c228a28a28a28a07c07bc38b61ce6124924804ac3b80760cc1c0c084400c855ba0ee84d81388404fc0b5e492212490077c3e083040ac98b130f0270b87604a49a613130f081098a411820e0d6010290ef090e17249140cb01280838984870852346c184524906d020401aea000635037316c19a2880880a3067451514444118e0820d002ba68135d314014017d1b0603b062810480428a006a7a0847c0c08d0029606481061835c22c1bac09c0041b1701c34d357139a4212c8999906bc924927c1041f13030e73028a90764b4f61e01a492a418a806f29e8269e8201d806106c42d83310000440d056c050bf908a0a4c1a020a20884067c81c106d6f0d830f451409454511920e7235ac927041c5161b5e360051420483878d188109⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
lemma rq89:q89.Right:=⟨by decide,by decide,by unfold Atlas.conic;decide,by decide +kernel,by decide,by decide +kernel⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
def q101:Plan:=⟨101,0,10,29,4,9,5,9,12,0xf784210d90098410d9906b4fe58a9cf4c058f4b62753d7438441dca3434fed8fdd05d21104825adf12fa44ca61136b6b290fe686430d974f21058878231579777e,0x1c77076cac0e107439ee4a0292bcced0671096ca8c81a5c64389c360a5385d0221a80a02842099185ba96c427ad4a30d6d1228cb31b52e88ce2686a108f08cd5e6b62348640803ab441f3781ab05d24558b2eec33a0aa14f44512a53495e02678892,0x105657a70f34ab16103ab49eb6278badb26ef0aa75a92d995fc52b1ed0d2f46c8ed64ccad455e6e8c67dcc2c8c6f9b8c9919153817bb9e9ee2e7b0cb58ad06a5066fa64888adb406ef1c3460b1425420d2203860a101820200,0xfeff7bec5e54d6ed29c60c2cb90adaa109a68ec89e7ee7916e66896555cc4fd41039334b2d421017d118112000,0x3f61b075a0c1920d749a06c81039010e23618a83bc841b5841b18c1bcb360ce000038032e404815c05564d202fa1da47dc40650bdad9903522ee11b04820da11b0c13b0cc3b02941dc020d89901c00000a26b8981ec3380cc10f7ac4d2cb3b1c63041b8a360d30837116c3000fd82428665962cb90382428684bd5f6b19820e0c102ba4d015b04700065912471c56c395a7781877846c1150b798b61c400000006406445b054dc78c1e0e16083820c802baaa4041a689a76383d965978c0602b11820e0839b00071900206b89002b80e0cb790c031853b0c460dcdd9004659104614b18a7608f640719642b418090eb834004707d0ef8b60cd002c6483286406504b36a0c2d8208f61938c805135d4038eec5d00640370756c5132fa7dbe060196606fe7f2ca102d866e232cb225952070a820dc5162d88188822d87316c1ad901c65cb19176c05002081bbdf61704107820825d6040e69081bec80c90cb2c50fd77bec2e083820c102ba40d6017110358361d810a7608f6590197197bbd5f6b2183066f01d833a0432cb865f966d41aad866032443e26f54b2ce3760dbf61504180659289aea26b02840c7bc6602951008240561104836b7f6596590ab06962b2a3900f0c5837853d043b2060cb24815d202156cc81b6607208200212fb7aac249097abd42f041041f041070ab0209a6a80186f46c31083637659000659⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
lemma rq101:q101.Right:=⟨by decide,by decide,by unfold Atlas.conic;decide,by decide +kernel,by decide,by decide +kernel⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
def q103:Plan:=⟨103,2,43,31,3,9,5,9,12,0x842a204b0c57a5de697ab46a650d57b36cf464ab193ecf48239facfa7221009042232250a64528014e24b5642d6e3a36115ad0a724ecfb3a560f4c90c54a74a0555ecb1aa0c,0xaa52f04e8b15d6e76bb194c9902f409e6c23997b3266f6189d220ac8b24c8084025aaf88a0f09a4cc941836c6e936c54715852b94053d5d06ae210aa390892059dd95828893c82f4e4b8d53018bf218cd0916d0d6871883051e798d16a7a97bba3856ab23c1485055,0xcdaaf0ff2cc9aec747c6d032aea983af8d5cf146dbcaddf315667ac70b3efd9e8b495a5588d70c34cdd2d884e966c3b4e8970a6a6c982e359d62a494a9dcd08d31e97911192f86fc8c078e1a300c1d6284880e182a24a101820200,0xeb9eb9e69e37e1dccaa94a3d9e392a90c84f8207516ed6c35eb5eb5c15524f73f739d39d37f3551fe1760a60a6028000,0x90ee2ad8a308421024081da0d00d1b0a22d80008203012e1f1e643bd4486375e460e17607327b0795204a7dad6b609e86318378420da508369606b508434581b7460db0166f749b218f343ac1a0a3689d0c084b14b8666ae3f10303512c148fe10842140421c203b0ff0bb03aa5208252963129ffed6b5ad6b5b8760123d862fb5b06b48d4ec3056c1a7ec1e1aa2038bd8221d820a16f2c0318003dd8a5c31e6b1433610e94ed6e1d8300120d81c0602a63598663187d2fdf0a2401b4f5374a42ac047201b86d60de5f0835b06c0e0f0d5630004025987bbb184a7a3c9ba6074a7241ad483b18c1bc3800d681a26d80b20b0327b038529dadda081c1e1aa42054b01233f884294c0492150d307e94a53ed4371ec115a0041ad83ddf6f55308558fc40d0d36d5b0cc3b04c8d2110b49b21a1a6d4a379b1ac601012c4b5a511f50224ec719ba529289aea80aae894157430368dc3d045b5ad6ac5bc2c5bc0f608c0002408000000021e30180aa84312c4cacda391952212486c28c1fa5294a65135c596457409ac08c4d604506b0095ad221ad083687ed6b6bad13a1a1a41b408206e2d83288528d0424db034916547232a6e4361460f49129c2ac0a7681bc20d88d6b60053749a1a6d8b60ca81b9b484200000000000000⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
lemma rq103:q103.Right:=⟨by decide,by decide,by unfold Atlas.conic;decide,by decide +kernel,by decide,by decide +kernel⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
def q109:Plan:=⟨109,0,33,30,4,9,4,9,13,0x6cbe17b02229893fca2a784bcb82286133725d448b8f8481fd6b62361dca9415e0e0bfd24bec96ed86cd08a037299dc810221bc9a9983e0489d614739d55c737aad1d2b,0x32308cb300d544990a128c3a5995e6f8ba344f5550a80016597320a68224d4033595e2acad68a2ab8ac4bbe2120884038b6aad2ad3ec77326d18081214d5ed64567e0ae9571419185974774210a6d2ad1d52a219ddd5e2fa1cc5d403852c4ba981c561705d8,0x1051536766d7d76ee5498fbe2fcfa32b519755ca2d6b6e43d9c96a6e88132f47114b674afa6ae94be3c3522deef1e78b1e0bfae7b65b94eab315389196d09f24fc3741e0b962a509920aa18901c9d12dde1a70d182c509101c305080d1820200,0x5fdeeeb6e1b37d722a23430998455e1af02f7acbc918d6c03589ab2942e94647ba2750647ea3bd1c44b4c4e01b20618130000,0x1115ef047a94f7823d4aeaaaa98c3063026588820121778490bbc092335017c002aac024b02ba02ac0805038340602100a9215b5811ed659c246c3856d39c3a1c4c024115615201ef964aef9004c8145e2d87290ef2418a80ab0e2a0110560d00815c403ddf6f508fe6e6405b36288760153b0c55105300540a49f7b00aac18a156044f77ac10a0057bbd608501f083680ec0a555558608608472c0c981bbdf6540ddefb2a06ef7d950377beca2206ef7d85fcfe210a28924924927e3ac3a1040ae3020575306b01860534d340c3b009e02aaaaa9941030933e28a69a6fe7b0e0a8002a008156041005313b0611d0e3a81b9436acc0020aaa8320f781804bac9a24d60170d64d028028007c07ebf9f612a02ac2b0976308a8ba1506025c881bbdf6540ddefb28481bbdf6540ddefb2a06ef7d950377beca00c81bbdf6142ec0c3f800ef342ec0c324024924c24900990057421035c52ab0684906b83e1035c40d60149a69a69a29a69bff507782aaaaaaaabd1f70729e8fb839588608a98a91d818a8061560201560201035c4280306d2306d282ef3a85b830200aaa042584ec2a2a4bb9c0541ac008906da0001c5acb384ad8b02d824ee3001082aa956930920570820574bf61b070a6d7ccb84251b0e714055581c3088a106c77ebf9f612ac3e97ef828906ba6289aaab024197ef82b14841087604f55511e30180850836a90591eefb7a85483784ec504ec50144010a04a1cd083684037080a90440f183c1ca78c1e0e53c60f0729e307839423c60f070bf26551f94144924932c9ae8f9a2a840869a69bff5556155618fb83942431f70728446c3156c110ec1916c11f00801521527b07901b8e967158a2e9d8b220ef23d83290ef2106c50080bf8654080405fc3010080bf8680405fc3110080bf8670006065c0140a5c381bedde540df6ef2a06fb7794240df6ef28081bedde17f24910910c24927e0815c6ed155c320d40d34534800dfd00dc7d555555556010786950083c34a7ec1e1a108240365610922dcfd3b0cf01855515801530bac2a200a670e87131ef321c608704544015⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
lemma rq109:q109.Right:=⟨by decide,by decide,by unfold Atlas.conic;decide,by decide +kernel,by decide,by decide +kernel⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
def q127:Plan:=⟨127,2,54,36,5,8,10,10,13,0x6a82939e053184dbb32362087985dda8f43029ba4812a3c581d2493d3e152232e3c86e5926864c90a5ae284be835fe4a5f96cda9b6407186542a07230587497a1a15f21363a503d0549cda6c84b3a048c8,0x749a87559740c184e85660cc25e0c5020a628463524e7854906e4e31ad452e8f520c748862a8c52a494f921cb22a0a7004c1329741c62b890d444959091c37edb584498681d97599142416089c97d4586153084c9a6dd413ac6762d3614901069957dc2072cd1561177a9e5100892d0f35411b354355816b82605805625a4347a44478a344812b,0x41895b797622658d73813d365d3559163b6e377556054a698a8b47530b314f2a71152e7d672b868c017732627f7a87637e291a3e6d7b85235288556f842127807c3a06077819617274437046390d510942450a576c5a661b68642f3f605c5849544b254e1d334d26504c174844403c11382d34302c2824201c1814100c080400,0x19bbc78e176f6f758b3dd6aaa4343a9f4cefe68f2bd8e9c232002f1971e3615980c1d56927fd2c68d23fb1c7cbec5cd2b491287802c70f004ec078000,0x245ddac3b8236182361c27618283b8283bc0760c9c007000000912a72655606456046355d06d7b04e0001110e0c6040e206981a1d81290ee01e827e500040044897581400840050a1130002007d786c243027020702070207020702070207031a906e2306e300008a45580504945439201810381038103818181818d102d8258c0846b65aac121013644005c103be00c6ca18230c7ef0aa042b41812ac18e3020000406bebdba8a583737f221089422453d0cd3b0c51b0e4014000020418006204a999c5581038d20306f380404421469810326b06184085068df91224488022524013373203030303030312487df28103941a40690f9422448942244a1881818181817a456304338190202e0f6073810200081fc255740d1a34c0d1a03e106c6c891224489110c4de90ab0207402ae91a3407004489c238503020826b89cd2a8285e04081e106c1bdba8a08606f46c30e44891225015c40d60405560c45560d41560d2008002090763e008912200a11787279bd215702040c2b41831a3468ce306f32844880222445ba10cc68a0806142e040e346c361c70d870106c4008880836258f7216c1916c0926c3a0830404000080c00eee4e44846040e040e040e040e040e06041ac08c2ac18c1ac0808ac0a6006c5b066500113020000084490aba0802ba400020113d04d5837187601aae8e722448800044c055835035801855830802912f70e28079122448a9d5cb0211850b8106b0288d081e823802211810c081040ae1840562c80800506801ab0ef2d40dc5f2244891084422ac02a656121090801c08103c081c081c081c081c081c081c6c8e140c082ae34a72aa017810204402057048ac1a600ab8b901a120dd5ec50d87609bc89122447b0e000c181206106a7a0807a0860001130eee4e44866040e040e040e040e060606306a83bc521de521eec5b042102110000008304462cc081c6841a8d8b22d831c00c280089139030303030322265c9020302066035d31a208001b881b5b9428448912270a044f451a43b88760c8c3bc241bc0b6088f62d241b904304401800502044002dd1adab960598170204271a346f503793844235c242120883810207810207810381038103810381039005719158300d1a039181031a430000891⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
lemma rq127:q127.Right:=⟨by decide,by decide,by unfold Atlas.conic;decide,by decide +kernel,by decide,by decide +kernel⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
def q131:Plan:=⟨131,1,28,36,5,6,4,10,13,0x2047845921ab65230d2d848840c4fc69c8d9123614bd923661cbcd3c660cbf237a94db336d8b0e7d93d37881445bba864996a7f8bcca323f92f7a5adf9eb986c031177d1942c86ba3c53083c65b9e0bc58,0x740a829cea5d6111147082d847858b8d060268b554d5879583620224a03452df55896a51df186ce45cd1520dab72c566c63126c654c2296557b85ce024c698d5bb71450169b570d3688d9b424d4409230a43728dd82910a414d006815300816a51765d328ac360812a44c89694c9050131020a1d4b05655610c7a815fb591413ec063c8f83d400,0x313e73234f538e66398d6f83170f1d5a6e524312875f8f8c4b794e41751a8b7281633f25714586676b82896a5e2a09657f468a2d357d16885b3b116d857e61845969154a27068062497c4278194d747056556c68291b515d641f2247605c570b5854504c0e4807023d3a212b44401e0d3c26381334302c280a2405201c1814100c080400,0x1546a1050827032d496a49463d31238513dc9d4ce296cb3289786a9552426b92a490d4681d28e946df36f9980c5259c27f11f480033e1590504258000,0x8829729000c08119d7cf95c910b442857cf95cc346c3169e820f156f0a83b8868d1a3468d21031cf68609cc1c42846ab609fc80d1a3468d30baad8606b00a06b00a94425059cf358760131a0068d21dce79aee73cd10e106e0801a408001ac140b39eba106f3841a408041aa2aa8a2bb0b39c03841a8420ba0df1ec10808219050d1a346a4d61e576b0f2ba106e38400340081a10c4a03bccaec1e008c461843002eb063c8ac2a340846a1490ec0ad1b0e61d8248d1a342001a3420cc6a1114b7f9aa5bfcd08d1b061c5b0425068d1a3460d1a6239ed0d42935e615ca2916e0e5068d1a1d605202f8433480ef350371881a408140034b07bc0014d10e15c8469070d12221c2b95b0c70daf0fe1068d1a340001a35408cb07de0081fbb6d35ddb69a423108ca7a187ab629a3468d1a3468b05364533e028014e2176d50c04081f8d88850843881084fe306e48d834bd8e18d1a406801a902604090e850e1068d764cc54098c821503748371c68d1836379e14350632495c206f1a404002034442ac024680c688208d860906e6000008f390534c3ec0e8081102007c1ac0610a1081108d80035a7b1c5b0e11b0478b608a206d41d804a06e23400d1a3468d1a0060cc68d4ec39c20de400d000001039880207a1426108760cf90003468d2106b02342031a309ec1ce100e510a1c5b0e15ec301a3068d2bb2710fb03a00400742346ac1b87083468d2830903be8010c6d01dc47b1653b144680005319249a1b483732ec51400d204040d58338c1ef902040742710a1d21dc14ec10207b8a346801a0184204025135d4101595c0214287c6841a369c271410803bcf30004012c8ae922b02026d0ab282ae80ab068f0001e001a850fe1d8050836a1a3468d1a3480d2010204821841410c20a086105043082821841410c20a086105043082821841410c20a086105043082⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
lemma rq131:q131.Right:=⟨by decide,by decide,by unfold Atlas.conic;decide,by decide +kernel,by decide,by decide +kernel⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
def q137:Plan:=⟨137,0,37,37,4,13,8,10,13,0xfb28402798a5113bc1b2de5e12103b850b7120371b7dc8704185dd394a65aad1d9b30b709d752d7a8a98313b28f7fc28cdc86b83d06139a8266dda97e7ba4136884d8a8f46432f29d237123704bfc23671b67c,0x1695924081ca05e04186d57158b24e5cb19ce365db08e481324860843a51402024142651440c150000b140b84dc69395c111152868f4680fb755237ed440cc284690524d410a43674d297d6025e4a51e58688188898738a075609a43ccf87ddd14adca398624d8b11656a91963109588508420cc82917082c9a411138d5936e2306e596794d2364d6345e9,0x20549762e460973651e228f8912923f564279722d66164a85577f27870f23615a5f433919013b3d15593e826e550e3a6790511d775e5d6d6f8b7d2b8e811b7e1a8a4f8d4b0a268c88715335834d29522a8684626375807c311378744e171f705b6c36690337686460215c580d4554504c47484441403c382f2534302c2824201c11180b14100c080400,0x3af14e2a6452ba7b72a68d1465a2f90717b6bd85dead996a732ed96ac0c5f0ae614c49e34ad9fccd0461f2e59714b144491cb8b6c3da15e09983c40ce000,0x282f78281f7807b00207b002601f78602f780200100180095000800c004a1200100180095000800c004a1200100180095000800c004a0200100180095000800c004a1008004006002540020030012a00100180095000800c004a0200100180095000800c004a0008004006002540020030012a00100180095000800c004a1048004006002540020030012a00100180095000800c004a8004006002564055c62eb010020564080aba05815c022b0207fc8ac0804035c6201ae80358040806b80456040e08158606b0024102b800815c0e081586c1ac0085d6044040ae07ffe082082082082082082082082082083a81b9bd5b041d40de0106c646c187483782b60d020d8dfeaaaaaaab1000800c00465555555502de100837000483060c00e0270040b041c5828041b859b16461de6e00480038ac1060c17fec04e0081480997060800f642ef8642ef01455e2da9aeae121e0820e916e73093153228e60b60d055226539c942c106106f556c3855ffaffe7fd84010abff5ffcffb0986043311551cc107041c107052c040041038a28affd7fdbfbc2955831f04106b46e392012013009802401c6633e26eac4164120d3b041bfea00300109c5551047fd400600212a001a718fb470c2920570820682aaa1000800c0112304818f820820f820820f82083c1041e28aff77fabfd42e0820ab608f120eb06d80384000612556052045b0495800201ec0a0e0d4c39c8840608316c388002a000ab0981de2401924889e8629d862e02affd800c00429150ab02902c2a23fde0090071b249d523b033020190018008d47747524ec2e4828243b853b06731ffaffb7ff04ffd7fdbff8254855500c07bce3666265ff850691ef1230aa00169e4652050a0d3b0c157febe55f121400018045a53ff5ffcffe48801cf041041f04104180b743c02600f010081041f0410782077c0a28a07820e4984804286608311ac0e341070402d8504188012e520838a290ffd7f7bfec291583183ac029920d7420820a7a08f40924c264104804be3df1e1082002482632aa2339d0a603aaab0c1822ba9927a084054103b08e0d391a61846006184706b02002056120d60400ab02065935c0082082043b025e430a88c2a44183060130078080583c84d34a6aa10b820e208a92e169e40b23209040cf06b013041d24dc557febe25f2a1114104585c501060c17fec04e0081410197020838a2e08890ef38061282062b0f3a07e7b82829177030ee0a16e7304028550ac9800ab04001ff6ff51a489aa831820e083820e0822714517822020f92482077cc03e00f0070a0841b4c9⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
lemma rq137:q137.Right:=⟨by decide,by decide,by unfold Atlas.conic;decide,by decide +kernel,by decide,by decide +kernel⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
def q139:Plan:=⟨139,1,50,39,4,6,5,10,14,0xc86c2efc91da55ed5139364d8f8b8fa6cdc8b99448d15339c50bb0b5fc6cbe8cbdc3226955e57b9f1b2cc474448d345ddc974241a054e1d920231ebac1ac347d944e579aa1213b71e8145d4f0f7243c6b154f537b851d61,0x114e01691d602e2065cdfb1687610d12665158a224882602a4a62c5699188494e580d90056021764f4361268c63849cd128a682942774cfa2549286030429568ecd64805b1187350de951012065342dd639218730db8801797d54052de520659959a919dc1550324204a1dc5345d1066090864973d5d00a1b13298672864689b7301886a9c6182037e9763a006384eb39800,0x4d391d773f0a994a5e17557e966f895f858e110b3393168d950f27454235057d7261430d8281536e98157691495192756979124b97947163410e7f3b2b625d2573838f6a901a5a6d8c88478413807c1e6b4652785b2d745607023a59706c68315732652636643e193d2a062e60295c5854504c481f094437403c38342f302c212824201b1c1814100c080400,0x88d219c83a5fef7ec5e9e7509ca271f5b996dadafc67d1992638d86d5e757255ad16535761539520144b51153614c1927e49911bb4458ff83ecced63af0e0c3684d3c2bc4000,0xfb0322cc54213409250483bbf41041440d34d8fcb422ab01026b0a8804a41b5a3d82356c501a62001b83b266364921760639662a10a63b26616c855c19248aada722d826e01a0206c04641041a6902111e720d264925f64f38028b1e720427c5249405155b0e5e61de586c18cd34d340410348a299f01b92493c4205145a67c0223ec935c08055d38a49241248000bf8b60c31037a413b94d50d504354360fe10880c1ae1c0255d4c45b0e21d80740010d358aedaa51b4e1c8426498212bd862a0ef2106d6106c71ec3966c19e00001a01a6b8210a31e69a693581400926e301036955b28c40020e9ea6b772c443249018e023be31451792413d3b0cc20de45b0611b1c0c34c00c240ae9040ac90ab061000cd35483262955830855830cc000244a7a09c3b0279a69a8175931144d7114157408008479a01b62f3e036493b6477c8a290bcf805e48828bd02dcaad86081a698c035d0a002d872906f3817c309421a0d6042055b0603b04103401140104329ea6b249c5924620821a683d805005015d3009c801034d400200caa9da92a28a78a20a2f924a020760cf8080869a2c55bb202f84e364c8ec06c55f09c2c40d75491720d344414a81b8a81a6a0a46630d66138a2d3ce01155930920574c102b8f00900927e69b01069a2498b244a03b8cd41001034c8219128f619902dcd16c3110d350310003b060041cc927164835d2481a760ca76088b6190869a400003580480611016f10836898379c800000d20000034080b768092481df3005040ae0040ae9c902ba0102b80102ba40240d3b146906e035840d7230ef201ac00020011043224624bbca761823a1c23a1c7483714ec588837900034d0004041334d30eaa76b212c448249138a2c8ac0824ac7b9c03440041105de63d8a60086d2daa5080280815c020186c185046184a50da5249aa08204900f7ce0f6070040eca04077c0103b08101de4240ef0600a28a2bbe5a165015c606b0180205610a02ba80d6040f3092493041094037270ec13543dc43b009e69a01869a2814b922414b9222581922e582922410c27410c271104309d04309c4410c27410c270904309d04309c8410c27410c270104309d04309c0410c27410c272104309d04309c00104309d04309c2410c27410c270904309d04309c20904309d04309d04309d04309c41104309d04309d04309d04309d04309d97d8180103b20401df007b00b1007780803bc1ff07b00a11d8380103b20503df023b03315d8193a0077c01ec0080f6004040ec305d81801ec0c1ff07b00226077c0103b0c0f6004040ef30207793fffffc51451451451451451451451451451451451451451451451458358058202b204015d022b063782056424075d006b00a48ac189caac08c0815d006b0021158150102b80556044ff82057409ac08c4d605006b00213581109ac081fff92492492492492492492492492492ad8a2bd8305ec10201b82906e148f70ab628a361c15b040806e0e1d804f0ec027fc034d34036086108d34d34d⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
lemma rq139:q139.Right:=⟨by decide,by decide,by unfold Atlas.conic;decide,by decide +kernel,by decide,by decide +kernel⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
def q149:Plan:=⟨149,0,44,41,4,9,6,10,13,0x1b32c32f31b08a1a15cf50a5f8e17b3e6c061306a49a942c7f412a8a03f3306142861f6988a9e12218813e69981b626185ccb8ba7a098d87f116e17aa632168486048f5c8d207a00089da53cfd1ff332218fd54115b04f183f5d138d4,0x1ab3552262187580a152044100a95100306404a1072225f28a454788e87941102007749d9914507ea25118a35299a4d55321871a2d59651333290644c567c22b6cc690de44741db818b29a2039a4b72da60829b00e066189b80d170720952007ba14f83dc2025d727292b351a2785ea390cb459034a1a534d3b5559070d7b25968611833ec243c108454c08da319e2339e6349421995e1196e54,0x2056e19127d8d6b3623472a964e1f22898e4937737f0f11660d55568a6a79525e35091b324fa39515612f9901759b2167593e4b9a2e5f71279da165768f775733a27ea0911e7a7b82399c6d8b2d621769984163435d2b831a9751726f454a319490428c88532685810384807c7874704d1d0e6c466864605c5854293f504c3d164844403c383430132c282524201c1814100c080400,0x2cc35aca9953167dd32694cc33609cf8177336c5a84ccc61e2f71734af9563a90942c90a454a004f6272a37f19e4ba457f27112d882e3e91db8d2051a2330f58674234000,0x57646005826006b8f2500092420da18b60c734d01034d280ada8f321ded00e520dc740d358017b0447b0e480002000201018204f77abd427bbd5ea13ddeaf509eef57a84f77abd420ec027c034d35faf8761ca6083820ecb2156023a8492a0ef0d20dc100d40d40902b2c3ac08400248ce749d8b60c269a6a0075803303763e0e03041c10731c660d60520d602797583013007f4042803fa021124c01fd01080e916f21d8263d86118772e6a06b868060069aeb82410e23060d46730c309f00d34d349ac281eef57a84f77abd427bbd5ea13ddeaf50a2d826ea1a69af7793c8e63041c107659e6d1c8cb44c1cd50d3612f2791c260838341906b018d026b8c1ac061951c8c9c012480e010ec0b420da03b00be68069b1e643bda7140dc420dab00000d34102b2cb02b8c8728d8230056082052fb231c0013a02124d1b0e500dadd434d20d0eb023c3c422693361cc0005b6526569302714452082056c184a13f88429a021e823e8206a001a6881760f4249b06a24d71c0c00ad863d43de1041400d3405102dc0040c1206ef7d850377bec281bbdf6140ddefb0a06ef7d85841b1041b839a6c0dfcfe08d34ab41a27f0a881c4241b8661a883de1400556143924184d00dc5d3b04069ac1869aa48fa7c2fdae806e2680456042a009e8a29d831407704000515c4049351040d102ac18c02080ec09841b1681069001a01b15be4dd25c255a2919040ceef84ba41b5314814515006b80f31089a4068082960d70035805960d70c2584ec38c004f350410345d0c40104022b37be24b868a5525206f83ba5a41b9e28a00a2be97ef83a6a8803de0049886c99094f4135753018379c021400d20a02ba6012c188428e174388f618b3618e01068081a6b0156030d69447da40770886c023719ce96b9a69a038990ef38413a069a6811283c28e8306cd041027c000d3400001108306ce06fb7785037dbbc281bedde113037dbbc24037070837a60adc934011000d40d⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
lemma rq149:q149.Right:=⟨by decide,by decide,by unfold Atlas.conic;decide,by decide +kernel,by decide,by decide +kernel⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
def q151:Plan:=⟨151,5,27,41,4,5,2,10,12,0x1e56e210b1d24d5de71ace418634f4504bf9135d4570b5046826875686e13cb938f421c91369c61d355b3d5eb615f256b2c19a5d7173567f63d32175102f07133702d75845ce6a6e16eb4638b486f030bc06ac55dd194fad5ad808100,0x274685aa36cd4201fb5dc43862176405132934705ba2d9278c8293045a4dc8835cd02ddb37209905223710b36eda568a7850d1b1d53530c580c0a90dc3628039385eb1986438de98a01724979115f126226045fa11972780ea195461c11a9120362a0760a4886d94840fa55c0241103a2501a210661a4082e58952505a26774959010f08d8214addb999615007a4516b75660028f654e300ad25,0x4f39715f155e7b2e55310e616a456243951aa1373585690a093d9159999d1f2563864232725a8d7e826b730d7f27063383a0779a520b6f1b028f9b0565264d6d3e93367a8a89574e9c768e2d513f9298948190214b8b8c16875d5b4a88467d758480121979417c1303537874496e3a7001566c6864601d5c5807545047174c483b44403c382f34302c291128240f1e201c1814100c080400,0xb2cb07b07ac7ab5aa9a4b95592390586d79877e7326cd65f65f5f65c15895554a84a24603ed38635b2f42d625b2241ff1f91e71e11b617714b0a7083013000,0x420006a00243b80f62881000410010208d8946118d00de43b0626806944d75020561820561135855362519b128c036251969ecbc037ee71481a69a906d40080082186206185564d00815d20006288d83349779e01b20069a1560d20d600538946027128c00938946e106e6e6a01738a50d34d8ed384104101de700035035880f788c428a708370c01b99a69a619c760caf62ca41bca8e1aa1a010057085583088001c020434d00c1340db0a250820ef2c20800200440e21650821a1035c5056152820221503704ec3108363734010d40d404af619a86a851280040ae21331b8d98dc6cc6e37a069a1035d41d60c71855d005000d404a04086a8810dd8e346c3056c5800d2003002080082081ec1050378a83b8c43b90002068001559308134410012a2881a01021860008158404d3081ec38802186b060ba1888208e144d7507581400a51b1605b0653d0ce68080000869800121064030ee34f4381ec080088594680039344⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
lemma rq151:q151.Right:=⟨by decide,by decide,by unfold Atlas.conic;decide,by decide +kernel,by decide,by decide +kernel⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
def q173:Plan:=⟨173,0,80,47,5,8,4,10,12,0x4f425eb41166b2d988906a3ad0c2f776a920cbf628c758a770b2a5a36a787a926a96c1713fdc331087a8a31821eee265bdcc51213c59945b5880c29832034136d45f71207a982b0db94a2f12954eb7b910fb744c0f18e1b28f6ceaf7205a1784e121784b7e23479b5fe,0x1c1aa5c61ec74b8253962654205540c150000b8aac5386039ed368de30b650941850659829252510dba24a9a796893d1139925196ae81dc704de728286b559f061a4166a8a450f32cd7a51aa1729c5ac1a975db312924561f6184270c0d88a4e6b0a064ce7a245eaa55475ccba200a959e91265e67e8655400400c196d92112d1a3d680b24e5888b55c148594822ac223643564e4861d63220a5b56338e037080db759a0ae5d3ae1a5850c3320c730218,0x2059361294da26b6f57137db267b3259d794ab15ab5095652554995a1a66235ae156e973e31b92f659947121e8e738a5bb89f85118d8292238f0eaf752e837b1a22a737a5b47a45395dad0d5e3d8bb001897253ac9e910a816a3f33a90332a851a30f96a4717e2d4e1b66196da0469c7f9894634321908c412a88427659843b80692b7c7736787470271d6c4f6864605f5c1f582654500b4c4b3a4844403c3834302c2824201c1814100c080400,0xfecf8cf2cf03e8ee5ddd6d57cddc55c32bf4b66a93a62a3994d87d81680179175a6f06e26bf69c62b5d15295064bb4a64314313ce3ce3973112a325b21e1e714307c06e030030000,0x5ec11183793800e1c0010e0477757b0d030860a840820208083620040214077815d839bbbdba8601819c2a000000000204001066142e057b0c2be8362d82200a8010105809700008c2f40e0280c0c01c38552019600104836f7b0d850a2381039518907628d8602e862a0ee03060c003060018a004850a2b605a4d56c0b49a132c04800420dedbc370a170206916e52a10080962448096cc03d40c08ac285c081d1b0c02202a100183081c2c204164c98013d0c402030225828001f5edbc3657a1f01406055b0615b062002083900c2fa8ae862b12eaea1a16055b041bb1445d0c05b062120dbcfc3380000e082a80ef0014087799ab34a702d268c2830b0f66b06f2ae870008207d7884349d8301020810020e361c340c20c0054e38cfd29a4911c0c1001c3020c103006025c30106f6fc2b0a17032a90c1c4821f5bcfc33d43bf1a20806e12d8b030235c9de86b39f9f0c11e148378843441040184121de45b0448006870a0c101023ebdbf0ac2c0d5b4e904de4a8000316e6106f4521a1df8d1c385061de4e0400f0e27a098760100a1515d0c200282831e00011d830502007d3f6f0cf4fd0e688041b1803001f611e0d3bbabd8681802a7121de000008d1a100f7847c0c0860023810387608151070c08106042b6080ba18c7cfd29a8f9fa53460000011f3f4a68047cfd29a18b2b5a604d56b4c09a1741b0140000⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
lemma rq173:q173.Right:=⟨by decide,by decide,by unfold Atlas.conic;decide,by decide +kernel,by decide,by decide +kernel⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
def q179:Plan:=⟨179,1,78,48,4,6,6,10,13,0x6a9317b205ae01a97c205b1d555242e91049796013f485e9d89094147a0eb214cec889fc5dcc16afc554553d12194e51d1530a68de555f981e50e1ea205e5540fa1c2bb377f54c791944de2147bb8029616cad887a67b9b9622d7c621c9531eb697b6c0be8442743160977a2,0xb025869963260a6bedc584ae43c6db94ecb6950366c470ecc498a092d0b30a695149b2ae46706df5041e444d1849d42565b11a2b629161268e474dd82e8b58001a055f09a4c70c0758c2aa72616bcdd1768e569e51b266a0dcc09ccd84d08a5d623119924292152157ac9b9191061099ab48f8b9565248a8a98718e2446058a22e265c17989c82b86da3d1369c4da0a057a429b15023559414a2371caa97851945afa85dc04c27b3518560a48a2806a0e89a1000,0x7da322a6abb917b206bda7152a87276b8e42366aadbf2e89963fae8a6d35b59f99b10586639aaa0e8d8b91564bba3d4e0dbe7981b79d2b67af8f1f395b499ea926096ea1b3250fbc5e855abb652d5995b6b8475d1b4a469b6f4f77a5b4a2b075aca8a4330702a0629c727641553171984d97215f327394906619698c29531d881e370a61433e5145841216807c7874706c6852641a0b605c575854504c4844403c382f112334302c282413201c1814100c080400,0x12f1975c94a4991f68ba45ba11505e7adbbf9d70ea06ec35c9a8cd466633319980c466032f0168caa350826f92cc9004442000f9c7ce3c81d40d8863b2fa94b099e41c20410207dc35110806802e8000,0x208d4338cd4339c2d867c5b0cc3b064002055510c22b0605e17865e178ed510302b8e68671a6867393b06301554821811021a8614b82083c517041c2ac185404100433d1b0e3215555018558553b044c00c110eb038c08cc60a314f041078a40bc10416c9ae8e0020891ec39a43b8ea80aaaaa21570802d82310c0041245521eec20de9401450071ca28b1554e210e5035d0041a43b98ba180b608d41de4900c0082404ec3108371187710007000000120dc9c704817b0605b0e13b14520dc4c300000000008764cce214e0820c60de7309304100245b04d04dc40220011b0623b16040043041036946c335037116c1100060400001cd6490ac107145c1060d6013043b0405b04eab0c09198c158316085581040055b0e34002045555a7781877810000c30c10903be4103bc0082106d3263ce4384c10461de3023861089a61786a6178ec5b0e13b045530c54007b03023b0b3b1554e03041c970430825c0ec1a6009006141dc0820c4042004ec1116c110000005d248a83160955934c006806e354401861511d6de4b041c517060894ec1388a80200a841bc883bc00820410556046bc2f0c02f0bc71146c0b43d04420da90ec025501c5442ab1690121de6c30438c00ab8d60f180646dbc97041c517041c1634ec50015615200120c946c33117c2738c63820ab69cc20d8c1d812a0600408492c46c185198b016e8a082099132e47005145f0410790088082420210806e00ec08748f70fd571555580eaa72b041c517060a43ddc05402ec504004105ec705ec7348b7016c0950b7016c0a821842020861080821842821842821842821842821842821842821842821842⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
lemma rq179:q179.Right:=⟨by decide,by decide,by unfold Atlas.conic;decide,by decide +kernel,by decide,by decide +kernel⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
def q181:Plan:=⟨181,0,19,50,4,11,4,10,13,0x56d6cc2867ac41ee525d29884a0451c47aa04e4793f086d7c187774833d07b8793c8e49b1f5c0bf6628f3d4edb4d7f9e2002ef099d51795a9ad805a1a98451186dc90a8234418d5b6298df1c840ea20dd1805452f685b788a61b64e6d26e15f7484b703f6f9012e48c9dcc8719fad236b,0x2805043152489935560225348461ab94721e589311c3ae5a738164204d9165d6800a4441eb655b16eac7a0afa8c0bb5d5c961cc29942396692b66956d5b2665da810512c23b5d901aa0f61c07bb91e2464a50865b99c6252247c1042125f45403a11841c20e8ad5a35d0b28e5e7281189e6759c6a3428f50640400cc871d817c43b55467909493ada4ac96222cd784e184d6d1a66963d103aa8619214798c2995c33565f52571126a08155d2bce8bb1af6b0e8a4a9258852989522,0x2050a95a711736fad4a471da23a36911b2526012a2986b10b6a2d538d5abe5f2b5dbd2ea6c57e89c1354d1a7b75b9422f1ea5a30f397f6b879a328f0e76b563aac423b2af27923d51c09d3377bf3e5bbc9bb356b8aeb496a916555713b00d83218e09529941599372173f85826231a14622abac7a61a881a49765a07d9c69983b9490126d5e198c158871843780797c78741f706e4b6c436864605c5854504c4945034844403c3834302c2824201c1814100c080400,0x74679dbc9ddf26de7653ae0ce4e47b1b57e1b7dda06c0f4c7a13d00a65d28f8f84546179061810bf65deee8f71b3859b68ce5652afb1708b4f548242cf1260a2ca9584aaa4321dd0c8c56e1d507a836c1aa000,0x2098001a6800815d25015d20019a6808044b81049e5bdd0a4c5515b0c6bd8735077900d00834007b03102a0aa09e81a69081a420c075d21815c7a09a06a10b615c160a2138b00d4595ee7d05a2209c46093a21b69413e8346c38211c4623a9c17e082082083f92492493049f63e34a093ec7c696826e2826f069aff606c071923dc183082103143147eefc9f90d85d8180924906d84802bab014178b608a36289a68001a028800a075804855830c202b20c0001405ec3156c111837916c11f8080069a6829602101056024041b309c4145e69a5135c401164047cd1201c0481431a6964f7834c5b6758212199767f0101025fabf50a5815c2f7fafedff040820830836a7a04930122184bee81501c6a04e4561c24560d22e0039e01a41a6f101c354702ac0a40908411b0c2b0ee69d8718b60cd3b0e0000d01050d35010103b2080201c0180231168347005179081a01044158090106400ef8929da4d60815d5b00005f34d41febec7f0309c9249fa0a2f2204bfb7ea31a81a25860548bb8e00de201a228680fe9fc3fb18d2082bb032c02716106f0e1a610411e80001a69a2d870906f2916e60108144d754206ba89ac38480ab848805104af62ce91ef39a69a8206a06c0678af8c2441ef1804e28ba069758100806ff60240a18d6020d88c10206b881ac008922b8c40334d081aea200aea7dcfb1f1a443ee7d8f8d20ec027807036038c69ac44405e21a21aa1aa40c7bafc92818f75f9246247dda03b80c1b83c000834d11c800f69faa54ec11cd40040d324c54ec1988690032e03ee81501c603249c8c05168d833c04083403503440bd0710bb07001f8c0780e139aa8b8b0282056137e8f75f92443f47bafc92041055b0e501de7f01fec0d80e31a692012493d81c95e89c0103e03c070a33545c58101f031eebf24a063dd7e49020831ec300c3b9ba8bb8cc807036038c69a498492481ee0181d94176040d30eb2db080866fe0bb05025fabf50a0815970ab010c17faff9fd840820ad3bcfc024900900c254a08c3b0655b0e15b0e281a680c1a906f2906e003041103fa78af8c2401ef0200ef2d375bda001004f7f5006008408ab06e1a76184010024001034902b84aac0a5cc00f00e0240a18d01c7a70ae0b05924e20b16c33a7628a068001a00b6090c3b8a41b8806000202002184144d7170564d0400e0ae010836862d821d440d20d7f4fedfc0c41ac3ee7baf2c277d006008523b00964924f145157b067841b98023069ac319a6801560c215605015605015604003004127c6fb12d1b0c734d00034d⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
lemma rq181:q181.Right:=⟨by decide,by decide,by unfold Atlas.conic;decide,by decide +kernel,by decide,by decide +kernel⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
def q193:Plan:=⟨193,0,81,54,4,11,5,10,13,0x315b9778e4e811e24c041704eba210796dea837ee26bc450a4cc5420fd8817c6a971ee5a2ef28f49e8298d20a91156990893914c0d3c35f4d62436394d68944db91a3546524d3f9e0bd8cb6743644d45bc5b8b8b65229c4c42ac1e9d139ae7c7b1eef4674ad912932570fea45a1c829234bff8871681e350d8d,0xd2745d04cb310206a4b7348e9a154105002025019a10646915d4731ceb1572c466c7049465a906f9918759c8ab8d0904e8739e0a5524e5a0714ccf387ccfab52314ec95a87296108a21e207c2db3d48b890820d6915a0db2d9a06e04770aa4607280c169a5289514e10000b055ea65462b9a1016119d5512a55600e469659e115e13ba4d869cb10a4c5309f53c2daa898bc995574d7a5417b75933266359c0a91dc6a79991729b410ef192a455cdda55256c0259411039a451866e781203ae601ae206486c949ac14a925,0x205a65a56b94b516a225dc9ca0d9f962b275f959dd1cd73aaba120e6ea3cf91ce1f5e2fd5537f7e49c57682c165d4adb59e3381b72117ab32873fd061bb3e35928575b609a13a8d8fa9376d52428a1b7b01cc792dcb7257bd5b43c84dc471c0bca5864e7a772eb893a7b47d2a39b16603b067ac97a83da26913112962a4554f9931a025169c466f980f6b94838e2390638c88471984807c781a74701e453b6c6864594a605c585441504c48443640263c381534302c2824201d1c1814100c080400,0x7b1fc3dd35e83f24b8a3bb5dad6b6b3fb9a4c72e18afb174bb5f5a6ac5d55ea1ec9a64311ab88dc0cdee2ee0722b725b48d13683b07d592a7d50127091e08b54549f10e505f82b493b88943b517a0b3448818c05d017c0a6000,0x5329bf5802bf780f04027ef01e0804812fde03c1008aac980ffc1078412b61843b009fbc1080e13f782101c224c7ef042038424116c139263eb7eafb02c037defec227c19409c0481ed590c058049290776b0ee01d8221d820ad8221d832e00e00000b16e4306f400100e0241308902b8009198af64f01748b71249240008a00f7982d9dfdc2b0a456055540353d0e29d830a3608a2004b2432156050040f430d582c0309116c0d802f9624c49085c107115c410046063f57ea1126294098a2e083aaa998b608443081092402508b064035c4a980521dcd924bfd7bad706420c40197245140e083aaaa7a08e028a12483036ec812628b820e62aaa43ddf00c240240000400402ac1a53d2c071e13007309249330c6383307c217041c1ac0a1554008362e0010c21bc9718901102cbd9742f8c2177fb0360e04083ca06ba63ab354601104aaa810836246c33fa249249262300200c011a0040180234008030046801006008d00200c011a0040180234008030042801006008d00200c011a0040180234008030046801006008c626808604188aa1d92594ec184ec18806f75ae0c4102004212652132c0921eec5b06690ee2804004904c6982700428215a0c7a52ddd36052d2f3c19095d3b0628d0880490429431032c00a140c10755561fbbf57ea1660de3156f1b8480e32445835507eefd5fa858760c87609d4240019522c10ab06180ae01315dc4bb0188800d7de88c4015d21015c200156c33c84802084c84d6040049872ecde88506ab2b5aaa40213a762892892038408ff60e40d0b3234b4445413fd430d34230926bd8638f61c3928128924902c04d8182b0f62a842e091055fabec081f40c553eccda3011881282bab608a816f3c3b02b924808a2492409c769c584926180594367484cb02a01b8a01bc40300240248ac1a9802106d1242ec1c807ef06608059333d40ae40841094f411083627c425130985af2db88536cb0a000f60150020fc0108a06b861560d24bf180f01c28760cc36acc9000660782eb5f48506156052aa87fe0e44f080f24944c8130420c844816c01560d29855d301432b4712130de5962390800094f4107cc7bcf24944024972e2bc56101453b9241bd57b442a18480222e2e8ada80885ec18c3b040031130024c8b06ad21dc420d89c2c4c8aa312200f421bc97183b02563de51b1e11d0e1febdd6b8300000000e19172c0408a00bc1041eaaac61d82230f63509009000109129d820488981de004818b704c2cd353b0c522dcf119052c04302088d9e15bfb0a4da057aa028691f00c25901912fde1bc5b085c190aa760ced06f0106c40224911ee264551805122eed3b0c0001fec048261000175810d74a3d364273249⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
lemma rq193:q193.Right:=⟨by decide,by decide,by unfold Atlas.conic;decide,by decide +kernel,by decide,by decide +kernel⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
def q197:Plan:=⟨197,0,14,52,5,9,4,10,13,0x804ecf4622a6b4f7166bf8a0d95109b98a0912d71007650c18107432221015a12350483c2fb59423c65a247aae716ec86902e699cba374b4c96952b1ecbc5a40e41a988272250a9a68e3945a8748ecee54436850a4872fbc83e281cbd6b087870907745df6899bb698f1e20e124184c2623719b6a6,0xa8849c14b2960b544df859cfbade4074caaa12a7c0048a5982c61b152e75218818a21a15ac17c16b45d26548eb1cc39098fa916b220e29211ab4d631c1040aacc570dc8b62e5246cb850504206764010028051d8230e1d52828a4259518985a471b1c0290da029ab342dcb0964e74895a501ba9d9e65cefbb205784c99b52e15def37a9e3be976705ca3109ab9ad37428b294150000b8e5a74c59919901ae6463c5398d5a358d1b7d120560e59d1426e3176069981260cea01cee65c90d1368d534b28,0x205c5a64e1646622fcd5aafbf5f01bd731723591ab3127f86252a7a1e3651baad757b19ce5ea3a2c1561d928347a10bc3cf0f2d459e8991bb663a43651f93ccb6550ea75b6e4b6b76373fb1b2818d3b3e6ac99f293db9b7c6ab9b72be27c2aa5257c70a877d69b511c879a999c4c09aae9d2bbcb82139b48eb04aac711ba8497742a5a4858f4d9563a09c1553989490416f220d2682097e6d8c88618480677c784f74706c2e68645d605c581354504c4844403c3835310334302c2824201c1814100c080400,0x1d46da6eb5f52b9cac72e2df05b803bc45c9ad3559faa5540294d37b920c77a29f10a84940bde56ef272cb90db2ec7261c2e6148aa024e1a66513a8884019fb0f1270435b99e8bce4e82080c7c6201d209582c4162000,0xcb0120c4b05200303000c0c69c5a563bf608ef8812244a113830891000706b02a7f408ae3644a952a54a952a548d05dc6206d2fe2d8733200c99320001938d395cac734e572b1d407709c3264e28919521c3a9d990910a14e44c0823e568ae37a8e10804151054ad69dc3fcc99326443e98ae31d8106b0290ab0698c080088c5ec1347b04fcc841000c99325206442664ca04db18358148358058008030ec104c9932505b06a30c94081021ce9d8739932810190864e19712c1c3010306b0292203326624dd658e812ab26980084746c1a4c993210102b081ac084bac08c9ac080102b081ac084102b242ac18040801cc803210ca41d4a2fe9b1ec5819320090ab80018d3b1e0c84296ec3351373086420440120282043c88428448ec835d40d6004e54a804054ae9077690777d5b14664e190090c993200c829600c3c48306161f787802244891602ae041ac023b015702567ee96e8e2a54ae2d834e64c99324042b6180b60cb00700003200c40c2042310ef1c20de40083800ca850004121571982823993264e53978294c32bd863843264ca00011048caac3bc8c1b8c0000000c9409126eb2c7722040cbac5878caae92a0088041ab61cb8b608193200c803200e0c082d8139c32676976b38681c060e4900dab1080e190010e043262650140d7018100039468386d9d0c74ec5132100190064004687021cf912244c1140448ac3850c0ac80605643f2a5461546c39420de39938002083264c18881b4a64a1926d121040acb200ae12ab2200082449703664c8881bedf649420413f7c06833d02ece4c2e8662d8201d811107718f618841b98c3d979c38002003264000327021439e6421c3264e541dc4c8c180160840371803291a716958ec881855834ca80224141de76ec385a77a16c33600e193864219327041c87d261a3a1f49868e5ec18600c804000004119931232ab06e08d871080022032d395cac734e572b1cd395cac773864c9c78d261a3ac0c902091824bb823629800800aac0a40541dc45b0447b0613b0c4ca448002141d75155831955810100060000e2d82300ef0806f1483799932640000064019040ae9008145204cbf4c106f22be06e8d833c20dcc640193264c99265dace9863f60307241e836806e4bda611037966c51c00400640000070c98991041f4e3628e58e100841fa60f78c1ec0ce4408122448fe548912a54af841b1664e193264400327044b050c03b9bacb1d81039c2244c7a83bc19326401091099015b5840d751501a01b8190072470fa4c34743e930d1c561f49868ed20dcf3264c99⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
lemma rq197:q197.Right:=⟨by decide,by decide,by unfold Atlas.conic;decide,by decide +kernel,by decide,by decide +kernel⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
def q199:Plan:=⟨199,4,88,55,5,9,3,10,13,0x64f3666e4bc6e13a4129a05006900de50c49c32110ac1a7122e7005e413854da64a1928de22217b84bf3e114c1b5ea52f8c108850928fb881e9e089c888f213cb64f0f883826e6099aa93f50187e97c7084f5841ba97e785c75880685a2617b80035a0c2d6517a04282724cc907a70a055ea35474c7af06e569e1fa,0xb5785eab1680a2df6044880aed4acd29359d11ac04bc252d6255705098d3446474bb9161166288922056c97807303a4c4280abc16a3aa1440ea74a46443cda9cd4c13a046107682660754545a86aa9ea970c128750d3451734e0da75521b8458592b8b5c2084c7985015201fad9042125774c11870a3b418c5383398547086995d0f48bec071818698b1b908f969d65146e895e50d655a810920aab6b4660c6584c85b8c9813229f46c32ac963072505c10a22a6416a0f6a0a89b1039a5a73798b17a5809a315be865009714e916,0x9a5e13cdd10a51363aaec75683a7117a86ab25ce7baf32d5b75d59b1bd696db6d95bcb57d8210363ba65d40147413ec6c1120d1a39c9d3496a9f8e5f93a39b3fd2b58fcf1d999287a1077eb9d04ba29d624e9781374615a573235aca72774379cc058d8576963dc5bf9e0ea6c8beadaa09224ac42dbb9591c0bcb8b44fb0827fac02a96ba8a40f453b894d71a027339c2998319475908c0688847d26807c787470426c355568616416605c2b1b580b54504c4844403c173834302a2c282420191c1814100c080400,0xdb0ed874fba22ca7e43afc7732b06567a97f4089bbca2e4b519d8ba43721150677e53af9d36d40621b0f17eaba95c6aa5d492a144afa2bd1007a63c21b68b1e52924f10ec6d42f416c0a844d01ea0f507702000cf0420110044000,0xf60041f60e002246141020a6ddaa14837a49b0e440de9982a54a982a4230824882467e54a952a5480c20ee83c2810869f8d1a2468d5ec135a37016c397c0152a54a8728d07051a132a6020422b0202eb0288358010358014255b1400d282000400106ab6093c3b009f2a54a952a54aa84f413a76088760c87a09a763d0b60d15102040830002ec0c182bbc0000820574820575155811b76835c690b01000000368d860fe54a952a54a952eb0202801c203b8f0054c20005512bbe52047ebb1f008024f92157406891a369d86630ef3ca802a54a9c3903763e011c1073f1a2448d4f431f3054c153870a9518118301033f203468d1a37f2a546152a60a9428eb8241010205741358147000060d1a2420dc358370f0054a802a54aaca41b80c2a60b02ba0b26ba0000984024c20122e830fe54a952a60a95090380c04500bf224b808bac0811a7060de348b79180020a9506b02848033010e152a1020000000041bdf2440b203420d5ec11f083720054a950054c183010c44a0f0a0463fc64db406890824484123420eeead861fc0150054c182a5540c00106320f7836077c04183000008b1608e0acba24d6451f040ac88d1a0068d1a3400df40371f952a54a802a54c154c0ef11972d4df0170680c051041370684af609a9e863cf6ac32a008152a54020791a916e74810c1c2a45605250010e54c002a0001020c17c06815204cbf05c0dfcfb458068d5ec100ec106a06e1840010a953000ab48b60c0e180810a9c301121009e60a95649ae0240ae126b06126b0290002c23a1dd22deb0054a8c70138d1aa0ee0307710ec19a3628002060a952060007604a76080828532eb02932b2692c2ae916b0a912240480000048ff2a54a952a560101820e1023937c9102ea080d302068d876083f1854a9538549ec3cd64bc148200209b418722d0689158318358098039037f3ed1081a00480ff16c112a54a95007043ca862a18c61de79c2a54c002a1090ad8caac98600218121087e54a952a542ec0e9903bc0046cc0c2a00605e81805e81880500022826d06bf801a3468d1bf952a40a950054bac88000840a38b60c4c002a54015387000008378286021029e4a341c146ca841d4a2fe0a3602b60807a0c6002042a54408609f7123b0734001eef27902e104141a344d02943fe54e153054a956140371305400c1b8415bca40810000181316c192a60a804137318020101820e⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
lemma rq199:q199.Right:=⟨by decide,by decide,by unfold Atlas.conic;decide,by decide +kernel,by decide,by decide +kernel⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
lemma listed:∀ q ∈ [13,17,19,31,37,47,53,59,61,67,71,73,79,89,101,103,109,127,131,137,139,149,151,173,179,181,193,197,199],∃ P:Plan,P.q=q∧P.Right:=by
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨⟨q13,rfl,rq13⟩,⟨q17,rfl,rq17⟩,⟨q19,rfl,rq19⟩,⟨q31,rfl,rq31⟩,⟨q37,rfl,rq37⟩,⟨q47,rfl,rq47⟩,⟨q53,rfl,rq53⟩,⟨q59,rfl,rq59⟩,⟨q61,rfl,rq61⟩,⟨q67,rfl,rq67⟩,⟨q71,rfl,rq71⟩,⟨q73,rfl,rq73⟩,⟨q79,rfl,rq79⟩,⟨q89,rfl,rq89⟩,⟨q101,rfl,rq101⟩,⟨q103,rfl,rq103⟩,⟨q109,rfl,rq109⟩,⟨q127,rfl,rq127⟩,⟨q131,rfl,rq131⟩,⟨q137,rfl,rq137⟩,⟨q139,rfl,rq139⟩,⟨q149,rfl,rq149⟩,⟨q151,rfl,rq151⟩,⟨q173,rfl,rq173⟩,⟨q179,rfl,rq179⟩,⟨q181,rfl,rq181⟩,⟨q193,rfl,rq193⟩,⟨q197,rfl,rq197⟩,⟨q199,rfl,rq199⟩⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 80000000 in
lemma middle (three:Three) (D:ℕ) (u:ℤ) (s:UseD D u) (a:10000000≤D)
    (g:∃ q ∈ [5,13,17,19,31,37,47,53,59,61,67,71,73,79,89,101,103,109,127,131,137,139,149,151,173,179,181,193,197,199],q≠5∧∃ d:ℕ,(d^2+D)%q=0):Grit D u:=by
  obtain ⟨q,b,c,d,e⟩:=g
  obtain ⟨P,rfl,p⟩:=listed _ ((List.mem_cons.mp b).resolve_left c)
  exact wins three p s a e
end Fan.Beam.Plan
end PowerEight
open PowerEight PowerEight.Fan.Beam
theorem OMA.solution:OMA.R_oeis_a284343_R2.H3:=by
  intro n h t ht
  have L:Three:=OMAmo302465R1H1Legendre.legendre_three_squares
  by_cases sp:Wide.Five (6*(n:ℤ)-t^2)
  · rcases sp with p|p
    · exact shifted_ram L h ht p
    · exact shifted_five L h ht p
  have H:PendingE:=by
    intro D u a b _ d
    exact Plan.middle L D u a b d
  rcases ht with rfl|rfl|rfl
  · have y:6*(n:ℤ)-1^2=↑(6*n-1:ℕ):=by omega
    rw [y] at sp
    obtain ⟨a,b,e,⟨p,q,r,s⟩,f⟩:=grit (D:=6*n-1) (u:=1) H (by unfold UseD;omega) sp
    exact cone_of_angle (by omega) (by decide) ⟨p.trans y.symm,q,r,s⟩ f
  · by_cases u:n=26
    · subst n
      exact ⟨1,0,5,by decide,by decide,by decide,by decide,by decide⟩
    have y:6*(n:ℤ)-(2*1)^2=4*(((6*n-4)/4:ℕ):ℤ):=by norm_num;omega
    exact twiceOK (t:=1) (by omega) (by decide) y
      (grit H (by unfold UseD;omega) (div4 y sp))
  · have y:6*(n:ℤ)-(2*2)^2=4*(((6*n-16)/4:ℕ):ℤ):=by norm_num;omega
    exact twiceOK (t:=2) (by omega) (by decide) y
      (grit H (by unfold UseD;omega) (div4 y sp))
