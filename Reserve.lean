import Abundant
import Pal
open Finset
namespace PowerEight.Fan.Ham.Rows
open Real A004432PrimeMass
variable {D : ℕ}

namespace Reserve

/-- Certified lower bounds on the logarithms of the small primes. -/
def base : List (ℕ × ℕ) :=
  [(5,9),(7,11),(11,13),(13,14),(17,16),(19,16),(23,18),(29,19),(31,19),(37,20),(41,21),(43,21),(47,22),(53,22),(59,23),(61,23),(67,24),(71,24),(73,24),(79,25),(83,25),(89,25),(97,26),(101,26),(103,26),(107,26),(109,27),(113,27),(127,27),(131,28),(137,28),(139,28),(149,28),(151,28),(157,29),(163,29),(167,29)]

def tab : Finset (ℕ × ℕ) := base.toFinset
def low (x : ℕ × ℕ) : ℕ := 690*x.2/(4*x.1)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem tested :
    (∀ x ∈ tab, x.1.Prime ∧ 3<x.1 ∧ x.1<173 ∧ 2^x.2 ≤ x.1^4) ∧
    (∀ x ∈ tab, ∀ y ∈ tab, x.1=y.1 → x=y) ∧
    3000 ≤ ∑ x∈tab, low x := by decide +kernel

lemma low_le (x : ℕ × ℕ) (h : x ∈ tab) :
    (low x:ℝ) ≤ 1000 * A004432PrimeMass.weight x.1 := by
  obtain ⟨hp,_,_,e⟩ := tested.1 x h
  have q : (2:ℝ)^x.2 ≤ (x.1:ℝ)^4 := by exact_mod_cast e
  have g := log_le_log (by positivity) q
  rw [log_pow,log_pow] at g
  have t : (low x : ℝ)*(4*x.1) ≤ 690*x.2 := by
    exact_mod_cast Nat.div_mul_le_self (690*x.2) (4*x.1)
  have xp : 0 < (x.1:ℝ) := by exact_mod_cast hp.pos
  unfold A004432PrimeMass.weight
  rw [←mul_div_assoc,le_div_iff₀ xp]
  push_cast at g
  linarith [mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) x.2)]

def small := tab.image Prod.fst

lemma checked : 3 ≤ ∑ p∈small, A004432PrimeMass.weight p := by
  have a : (3000:ℝ) ≤ ∑ x∈tab, (low x:ℝ) := by exact_mod_cast tested.2.2
  have b := a.trans (sum_le_sum low_le)
  rw [← mul_sum] at b
  unfold small
  rw [sum_image (show Set.InjOn Prod.fst (tab:Set (ℕ × ℕ)) from
    fun x hx y hy => tested.2.1 x hx y hy)]
  linarith

lemma has_small (d : Mirror.Dry D 173) {p : ℕ} (h : p∈small) :
    p.Prime ∧ p<173 ∧ Inert D p := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  obtain ⟨a,b,c,_⟩ := tested.1 x hx
  refine ⟨a,c,?_⟩
  intro r g
  apply d x.1 a b c r
  rw [g,zero_mul,add_zero,Int.cast_natCast,neg_add_cancel]

#print axioms has_small
#print axioms checked

open A004432PrimeMass
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a004432.R1.H1.R1.H4.lean (via LTS Wiki)
-- As in A004432PrimeMass.factor_log_le, use the product of distinct prime factors.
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


lemma weigh_primes {n L R : ℕ} (d : Mirror.Dry n 173) (hn : 0<n) (hl : 1000≤L) (hr : L≤R) :
    A004432PrimeMass.total R + 3 ≤ A004432PrimeMass.total L+
      inertMass n R + splitInterval n L R + log n/1000 := by
  classical
  have W (p : ℕ) : 0≤A004432PrimeMass.weight p := div_nonneg (log_natCast_nonneg _) (by positivity)
  let F := (Ioc L R).filter Nat.Prime
  let I := F.filter (Inert n)
  let S := F.filter (Split n)
  let H := F.filter (fun p => ¬Inert n p ∧ ¬Split n p)
  have hI : I ⊆ (Nat.primesLE R).filter (Inert n) := by
    intro p hp
    obtain ⟨a,b⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(mem_Ioc.mp (mem_filter.mp a).1).2,
      (mem_filter.mp a).2⟩,b⟩
  have hS : S ⊆ (Ioc L R).filter (Split n) := by
    intro p hp
    obtain ⟨a,b⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_filter.mp a).1,b⟩
  have hH : H ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨a,b,d⟩ := mem_filter.mp hp
    obtain ⟨e,f⟩ := mem_filter.mp a
    have g := (mem_Ioc.mp e).1
    exact Nat.mem_primeFactors.mpr ⟨f,(split_or_dvd f (by omega) b).resolve_left d,hn.ne'⟩
  have H0 : ∑ p∈H, A004432PrimeMass.weight p ≤ log n/1000 := by
    apply le_trans _ (div_le_div_of_nonneg_right (factor_log_le hn) (by norm_num : (0:ℝ)≤1000))
    have e := Finset.sum_le_sum_of_subset_of_nonneg hH (f:=fun p : ℕ => log (p:ℝ))
      (fun p _ _ => log_natCast_nonneg p)
    apply le_trans _ (div_le_div_of_nonneg_right e (by norm_num : (0:ℝ)≤1000))
    rw [Finset.sum_div]
    refine Finset.sum_le_sum (fun p hp => ?_)
    have k := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
    exact div_le_div_of_nonneg_left (log_natCast_nonneg _) (by norm_num)
      (by exact_mod_cast (show 1000≤p by omega))
  have hsmall : small ⊆ (Nat.primesLE R).filter (Inert n) := by
    intro p ep
    obtain ⟨a,b,c⟩ := has_small d ep
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,a⟩,c⟩
  have dis : Disjoint I small := by
    rw [disjoint_left]
    intro p i s
    have a := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp i).1).1).1
    have b := (has_small d s).2.1
    omega
  have I0 : ∑ p∈I, A004432PrimeMass.weight p +
      ∑ p∈small, A004432PrimeMass.weight p ≤ inertMass n R := by
    rw [← sum_union dis]
    exact sum_le_sum_of_subset_of_nonneg (union_subset hI hsmall) (fun p _ _ => W p)
  have S0 : ∑ p∈S, A004432PrimeMass.weight p ≤ splitInterval n L R :=
    (sum_le_sum_of_subset_of_nonneg hS (fun p _ _ => W p)).trans_eq (split_interval_filter n L R).symm
  have all : ∑ p∈F, A004432PrimeMass.weight p ≤ ∑ p∈I, A004432PrimeMass.weight p + ∑ p∈S, A004432PrimeMass.weight p + ∑ p∈H, A004432PrimeMass.weight p := by
    unfold I S H
    simp only [sum_filter,←sum_add_distrib]
    apply sum_le_sum
    intro p _
    by_cases i : Inert n p <;> by_cases j : Split n p <;> simp [i,j,W]
  have e : ∑ p∈F, A004432PrimeMass.weight p = A004432PrimeMass.total R - A004432PrimeMass.total L :=
    interval_total_eq hr
  linarith only [all,e,I0,S0,H0,checked]

abbrev determinant_errors {R S I : ℝ} (hR : 1000000 ≤ R) (hS : R ≤ 16*S)
    (hI : I ≤ Real.log R + 3/2) :
    I/(2*S) + 6*Real.log R/R ≤ 1/20 := by
  have hR₀ : 0 < R := by linarith
  have hS₀ : 0 < 2*S := by linarith
  have hlog : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have hs₀ := Real.sqrt_pos.mpr hR₀
  have hsq := Real.sq_sqrt hR₀.le
  have hs : 1000 ≤ Real.sqrt R := Real.le_sqrt_of_sq_le (by norm_num; exact hR)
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
    _ ≤ 1/20 := by
      rw [← add_div, div_le_iff₀ hR₀]
      have hr := mul_le_mul_of_nonneg_right hs hs₀.le
      nlinarith only [hy, hs, hsq, hr]


lemma first_gap {t S : ℝ} (ht : 33≤t)
    (hi : (4/5*t)*S ≤ 3/32*(21/50*(5*t)^2+235-(4*t)^2/5)) :
    S < t-7/3-3/2 := by
  apply lt_of_mul_lt_mul_left _ (by linarith : 0≤t)
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (by linarith : 0≤t)]

lemma last_gap {t y S : ℝ} (ht : 33≤t) (lo : 4*t≤y) (up : y≤5*t)
    (hi : (4/5*t)*S ≤ 3/32*(21/50*y^2+235)) :
    S+27/5+(501/1000+25/96)*t < 7/16*y := by
  have h0 : 0≤t := by linarith
  have q : y^2 ≤ 9*t*y-20*t^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr up)]
  apply lt_of_mul_lt_mul_left _ h0
  linarith only [ht,hi,q,mul_le_mul_of_nonneg_left lo h0,mul_le_mul_of_nonneg_left up h0,mul_le_mul_of_nonneg_left ht h0]

lemma det_bound {n R : ℕ} (hn : 8192≤n)
    (hRp : R.Prime) (hi : Inert n R) (lo : (4*n)^4<R) (up : R≤(4*n)^5) :
    inertMass n R ≤ 9/16*log R + 25/96*log (4*n:ℕ) + 79/18 + 25/24*log 2 + 1/20 := by
  have hmass : A004432Det.Iinert (4*n) R = inertMass n R := by
    change inertMass ((4*n)/4) R = inertMass n R
    rw [show 4*n/4=n by omega]
  have bound := A004432Det.inert_weight_bound hn hRp hi lo up
  rw [hmass] at bound
  have hR : 1000000≤R := by have : (4*n)^2≤(4*n)^4 := Nat.pow_le_pow_right (by omega) (by decide);have g : 1000000≤(4*n)^2 := le_trans (by decide : 1000000≤(1000:ℕ)^2) (Nat.pow_le_pow_left (by omega) 2);omega
  have hwidth : (R:ℝ) ≤ 16*((R/12:ℕ):ℝ) := by
    exact_mod_cast (show R ≤ 16*(R/12) by omega)
  have pr := A004432Det.Primes.lemmaTwoA R (by omega)
  have err := determinant_errors (show (1000000:ℝ) ≤ R by exact_mod_cast hR)
    hwidth ((inert_le_total n R).trans pr.2.le)
  unfold A004432Det.Sof at bound
  linarith only [bound,err]

theorem impossible {n : ℕ} (d : Mirror.Dry n 173) (hn : 1000000≤n)
    (ht : 33≤log (4*n:ℕ)) (h : Moderated n (4/5*log (4*n:ℕ))) : False := by
  classical
  let q := 4*n
  let t := log (q:ℝ)
  let s := √(n:ℝ)
  have hn0 : 0<n := by omega
  have hnR : (0:ℝ)<n := by exact_mod_cast hn0
  have hnq : n≤q := by unfold q;omega
  have hq4 : q≤q^4 := Nat.le_pow (by decide)
  have hq45 : q^4≤q^5 := Nat.pow_le_pow_right (hn0.trans_le hnq) (by decide)
  have hsN : s ≤ n := Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast hn0))
  have ht' : 33≤t := ht
  have hlogpow (j : ℕ) : log ((q^j:ℕ):ℝ)=j*t := by rw [Nat.cast_pow,Real.log_pow]
  have hlog4 : log ((q^4:ℕ):ℝ)=4*t := by simpa using hlogpow 4
  have hlog5 : log ((q^5:ℕ):ℝ)=5*t := by simpa using hlogpow 5
  have hs4 : s ≤ ((q^4:ℕ):ℝ) := hsN.trans (by exact_mod_cast hnq.trans hq4)
  have h4 : 2 ≤ q^4 := by omega
  obtain ⟨R,hRp,hRi,hRlo,hRhi⟩ :
      ∃ R, R.Prime ∧ Inert n R ∧ q^4<R ∧ R≤q^5 := by
    by_contra b
    have hfull := full_interval_of_no_inert hn0 (hnq.trans hq4) h4 b
    have e := hfull.symm.trans (interval_total_eq hq45)
    have aux := h (j:=4*t) hq45 (by change s≤_;linarith)
      (.inr ⟨by linarith, hlog4.ge⟩)
    rw [hlog5] at aux
    have g := first_gap ht' aux
    have a1 := (A004432Det.Primes.lemmaTwoA (q^5) (by omega)).1
    have a2 := (A004432Det.Primes.lemmaTwoA (q^4) h4).2
    rw [hlog5] at a1
    rw [hlog4] at a2
    linarith! only [e,g,a1,a2]
  let L := ⌊s⌋₊
  have hl : 1000≤L := Nat.le_floor (Real.le_sqrt_of_sq_le (by norm_num;exact_mod_cast hn))
  have hs : 0 ≤ s := by unfold s;positivity
  have lr : L≤R := by
    apply le_trans _ (hRlo.le)
    exact_mod_cast (Nat.floor_le hs).trans hs4
  have l0 : 0<(L:ℝ) := by exact_mod_cast (by omega : 0<L)
  have ln : log n ≤ t := Real.log_le_log hnR (by exact_mod_cast hnq)
  have a := (A004432Det.Primes.lemmaTwoA L (by omega)).2
  have b : log (L:ℝ) ≤ log n/2 := (log_le_log l0 (Nat.floor_le hs)).trans_eq (log_sqrt hnR.le)
  have bound := weigh_primes d hn0 hl lr
  have z := h (j:=0) lr (by exact (Nat.lt_floor_add_one s).le) (Or.inl rfl)
  rw [zero_pow (by decide : 2≠0),zero_div,sub_zero] at z
  have low : 4*t≤log R := hlog4.ge.trans (log_le_log (by positivity) (by exact_mod_cast hRlo.le))
  have up : log R≤5*t := (log_le_log (by exact_mod_cast hRp.pos : (0:ℝ)<R) (by exact_mod_cast hRhi :
      (R:ℝ)≤(↑(q^5:ℕ):ℝ))).trans_eq hlog5
  have v := last_gap ht' low up z
  have det := det_bound (by omega : 8192≤n) hRp hRi hRlo hRhi
  have bottom := (A004432Det.Primes.lemmaTwoA R hRp.two_le).1
  change inertMass n R ≤ 9/16*log R + 25/96*t + 79/18 + 25/24*log 2 + 1/20 at det
  have ln2 : t=2*log 2+log n := by
    unfold t q
    push_cast
    rw [log_mul (by norm_num) hnR.ne', show (4:ℝ)=2^2 by norm_num,log_pow]
    norm_num
  linarith! only [ln,ln2,a,b,bound,v,det,bottom,Real.log_two_gt_d9,Real.log_two_lt_d9]

#print axioms impossible

/-- Lower bound for the number of oriented representations on the normalized sphere. -/
theorem abundant (d : Mirror.Dry D 173) (Lft : Lift) {v : Vec} (hv : N v=D) (hd : 1000000≤D)
    (hs : Squarefree (D:ℤ)) (hm : D%3=2) (hr : D%8=3 ∨ D%8=6)
    {t m k : ℤ} (ht : t%3≠0) (hmm : m%3=2)
    (hscale : m=k^2*D) (hk : k≠0)
    {B : ℕ} (cap : ∀ X : Finset Vec, (∀ v ∈ X, Fr m t v) → X.card≤B)
    (hl : 33 ≤ log (4*D:ℕ)) :
    √(D:ℝ) < 16/5*B*log (4*D:ℕ) := by
  by_contra! h
  exact impossible d hd hl (moderate Lft hv (by omega) hs hm hr ht hmm hscale hk cap (by linarith) (by linarith))

#print axioms abundant
end Reserve
end PowerEight.Fan.Ham.Rows
