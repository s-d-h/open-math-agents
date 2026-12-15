import Abundant
import AllOdd
open Finset
namespace PowerEight.Fan.Ham
namespace Rows

open Bound.Kraft Real

lemma tier_gain (r : ℕ) (hr : 65≤r) :
    4*9480294*4*9*(r+7)*9^r ≤ 4*221*12^r := by
  induction r,hr using Nat.le_induction with
  | base => decide +kernel
  | succ r hr ih =>
    have e : 4*9480294*4*9*(r+1+7)*9^r*9 ≤ 4*9480294*4*9*(r+7)*9^r*12 := by
      rw [mul_right_comm _ (9^r),mul_right_comm _ (9^r)]
      exact Nat.mul_le_mul_right _ (by omega)
    rw [pow_succ 9,pow_succ 12,← mul_assoc,← mul_assoc]
    exact e.trans (Nat.mul_le_mul_right _ ih)

lemma tier_limit (r : ℕ) (hr : 65≤r) :
    4*limit r*9*(r+7) ≤ 4*221*3^r := by
  apply Nat.le_of_mul_le_mul_right _ (show 0<4^r by positivity)
  unfold limit
  rw [show 3^(2*r)=(9:ℕ)^r by rw [pow_mul]; rfl,show 2^(2*r)=(4:ℕ)^r by rw [pow_mul]; rfl]
  have h := Nat.div_mul_le_self (9^r*4) (4^r)
  calc
    _ = 4*9480294*9*(r+7)*(9^r*4/4^r*4^r) := by ring
    _ ≤ 4*9480294*9*(r+7)*(9^r*4) := Nat.mul_le_mul_left _ h
    _ = 4*9480294*4*9*(r+7)*9^r := by ring
    _ ≤ 4*221*12^r := tier_gain r hr
    _ = _ := by rw [mul_assoc (4*221),← mul_pow]; rfl

lemma tier_locate {n : ℕ} (hn : 49152*9^65≤n) :
    ∃ r : ℕ, 65≤r ∧ 49152*9^r≤n ∧ n<49152*9^(r+1) := by
  let r := Nat.log 9 (n/49152)
  have h : n/49152<9^(r+1) := Nat.lt_pow_succ_log_self (by decide) _
  have g : 9^r≤n/49152 := Nat.pow_log_le_self _ (by omega)
  have e : 65≤r := by
    by_contra! b
    have := Nat.pow_le_pow_right (show 0<9 by decide) (show r+1≤65 by omega)
    omega
  exact ⟨r,e,by omega,by omega⟩

lemma tier_log_lo {n : ℕ} (hn : 49152*9^65≤n) : 60≤log (4*(n:ℝ)) := by
  have n0 : 2^120≤4*n := by omega
  have l := Real.log_le_log (show (0:ℝ)<2^120 by positivity)
    (show (2:ℝ)^120≤4*n by exact_mod_cast n0)
  have b := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
  rw [Real.log_inv] at b
  rw [log_pow] at l
  norm_num at l b
  linarith

lemma tier_root (ln : log 3 ≤ 9/8) {n r : ℕ} (hr : 65≤r) (lo : 49152*9^r≤n)
    (hi : n<49152*9^(r+1)) :
    4*(limit r:ℝ)*log (4*(n:ℝ)) ≤ √(n:ℝ) := by
  have b : (221:ℝ)*3^r ≤ √(n:ℝ) := by
    have e : ((221:ℝ)*3^r)^2≤(√(n:ℝ))^2 := by
      rw [mul_pow,← pow_mul,mul_comm r 2,pow_mul,Real.sq_sqrt (by positivity)]
      exact_mod_cast (show 221^2*(3^2)^r≤n by norm_num;omega)
    exact le_of_sq_le_sq e (by positivity)
  have t : 4*(limit r:ℝ)*9*(r+7)≤4*221*3^r := by exact_mod_cast tier_limit r hr
  have a : 4*n ≤ 3^(2*(r+7)) := by
    rw [pow_mul,show (3:ℕ)^2=9 by rfl,pow_add]
    rw [pow_succ] at hi
    omega
  have npos : 0<n := lt_of_lt_of_le (by positivity) lo
  have e := log_le_log (show (0:ℝ)<4*n by positivity)
    (show (4:ℝ)*n≤3^(2*(r+7)) by exact_mod_cast a)
  rw [log_pow] at e
  push_cast at e
  have high := e.trans (mul_le_mul_of_nonneg_left ln (by positivity))
  refine (mul_le_mul_of_nonneg_left high (by positivity : (0:ℝ)≤4*(limit r:ℝ))).trans ?_
  linarith only [b,t]

theorem tier_normalize {n : ℕ} (hn : n%16=10) {t : ℤ} (ht : Shift t)
    (large : 49152*9^65 ≤ n) :
    ∃ (r : ℕ) (k : ℤ), (k=1 ∨ k=2) ∧ 6*(n:ℤ)-t^2=k^2*r ∧ (r%8=3 ∨ r%8=6) ∧
      49152*9^65 ≤ r := by
  rcases ht with rfl|rfl|rfl
  · exact ⟨6*n-1,1,.inl rfl,by norm_num;omega,by omega,by omega⟩
  · exact ⟨3*(n/2)-1,2,.inr rfl,by norm_num;omega,by omega,by omega⟩
  · exact ⟨3*(n/2)-4,2,.inr rfl,by norm_num;omega,by omega,by omega⟩


theorem tier_cone {n : ℕ} (hn : n%16=10) {t : ℤ} (ht : Shift t)
    (large : 49152*9^65 ≤ n)
    (hs : ∀ p : ℕ, p%2=1 → p≠1 → ¬(p:ℤ)^2∣6*(n:ℤ)-t^2) :
    Cone n t := by
  by_contra no
  obtain ⟨D,k,hk,h,hr,hb⟩ := tier_normalize hn ht large
  have hf : ¬4∣D := by omega
  have sf := no_square h hf hs
  obtain ⟨v,hv⟩ := norm_three OMAmo302465R1H1Legendre.legendre_three_squares D hr
  have hm : t%3≠0 ∧ (6*(n:ℤ)-t^2)%3=2 := by
    rcases ht with rfl|rfl|rfl <;> norm_num <;> omega
  have hd : D%3=2 := by
    rcases hk with rfl|rfl <;> norm_num at h <;> omega
  obtain ⟨r,a,b,c⟩ := tier_locate hb
  have g : 6*(n:ℤ)-t^2 < 3*256^2*((3:ℤ)^(r+1))^2 := by
    have y : (D:ℤ)<49152*9^(r+1) := by exact_mod_cast c
    rw [← pow_mul,mul_comm (r+1),pow_mul]
    rcases hk with rfl|rfl <;> norm_num at h ⊢ <;> omega
  have upper := Bound.Kraft.count Bound.Kraft.surveyed hm.1 (all_bad hn ht no) g
  have l : 30≤log (4*D:ℕ) := by
    push_cast
    linarith [tier_log_lo hb]
  have f := abundant A004432Congruence.exists_norm_lift hv (by omega) sf hd hr hm.1 hm.2 h
    (by omega) upper l
  push_cast at f
  exact (not_lt_of_ge (tier_root (by linarith [Real.log_three_lt_d9]) a b c)) f

theorem small_enough {m c : ℕ} (hc : Coeff c) (e : EvenRemainder m c)
    (no : ¬ Cone m (required c)) : m<49152*9^65 := by
  have ht : Shift (required c) := by
    rcases hc with rfl|rfl|rfl <;> unfold required Shift <;> decide
  exact lt_of_not_ge fun u => no (tier_cone e.2.1 ht u e.2.2.2.2.2.1)

theorem restricted : Target ↔ ∀ m c : ℕ, Coeff c → EvenRemainder m c →
    m<49152*9^65 → Cone m (required c) := by
  rw [only_even_left]
  refine ⟨fun h m c f e _ => h m c f e,?_⟩
  intro h m c f e
  by_contra b
  exact b (h m c f e (small_enough f e b))

#print axioms tier_cone
#print axioms restricted
end Rows
end PowerEight.Fan.Ham
