import Tall
namespace PowerEight

namespace Bits

def lo (a k : ℕ) := band (fun j => 1 <<< (3*j^2+a*j)) k
def pair (a b c K : ℕ) := band (fun k => lo a (k+1) <<< (2*k^2+b*k+c)) K

def window (P i : ℕ) : ℕ := Nat.rec P (fun j s => P ||| (s >>> (2*j+1))) i

def valid (P i : ℕ) :=
  let m := block (2*i+1)
  ((window P i ||| (spread 64511 12 >>> (i^2%16))) &&& m) == m

def tiles (P R : ℕ) : Bool := Nat.rec true (fun i s => s && valid P i) R

lemma window_hit {P i n : ℕ} (h : (window P i).testBit n=true) :
    ∃ w b, P.testBit b=true ∧ i^2+n=w^2+b := by
  induction i generalizing n with
  | zero => exact ⟨0,n,h,rfl⟩
  | succ i ih =>
    change (P ||| (window P i >>> (2*i+1))).testBit n=true at h
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at h
    rcases h with h|h
    · exact ⟨i+1,n,h,rfl⟩
    obtain ⟨w,b,g,e⟩ := ih h
    exact ⟨w,b,g,by nlinarith⟩

lemma each_valid {P R : ℕ} (h : tiles P R=true) {i : ℕ} (hi : i<R) :
    valid P i=true := by
  induction R with
  | zero => omega
  | succ R ih =>
    change (tiles P R && valid P R)=true at h
    rw [Bool.and_eq_true] at h
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with g|rfl
    · exact ih h.1 g
    · exact h.2

lemma solve_tile {P R : ℕ} (h : tiles P R=true) {n : ℕ} (hn : n<R^2)
    (h10 : n%16=10) : ∃ w b, P.testBit b=true ∧ n=w^2+b := by
  let i := n.sqrt
  have l : i^2≤n := by rw [sq];exact Nat.sqrt_le _
  have g : n<(i+1)^2 := by rw [sq];exact Nat.lt_succ_sqrt _
  have hi : i<R := by nlinarith
  have e := each_valid h hi
  simp only [valid,beq_iff_eq] at e
  have y := block_hit e (show n-i^2<2*i+1 by rw [show (i+1)^2=i^2+2*i+1 by ring] at g;omega)
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at y
  rcases y with y|y
  · obtain ⟨w,b,q,t⟩ := window_hit y
    exact ⟨w,b,q,by omega⟩
  · have r := spread_hit (by decide) y
    have d : ((i^2%16)+(n-i^2))%16=10 := by omega
    rw [d] at r
    contradiction

end Bits

namespace Bits

theorem finite_shift {R n a b c K : ℕ} {t : ℤ}
    (check : tiles (pair a b c K) R=true) (hn : n<R^2) (h10 : n%16=10)
    (h : (t=1 ∧ a=4 ∧ b=2 ∧ c=2) ∨ (t=2 ∧ a=2 ∧ b=0 ∧ c=1) ∨
      (t=4 ∧ a=4 ∧ b=0 ∧ c=4)) : Rep n t := by
  obtain ⟨w,u,hw,he⟩ := solve_tile check hn h10
  obtain ⟨k,_,hk⟩ := hit hw
  obtain ⟨l,hk⟩ := moved hk
  obtain ⟨j,hj,g⟩ := hit hk
  have e := singleton_hit g
  have m : n=w^2+(3*j^2+a*j+(2*k^2+b*k+c)) := by omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show j≤k by omega)
  rw [m]
  rcases h with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · exact ⟨j+1,d,2*j+d+1,w,by omega,by ring,by omega⟩
  · exact ⟨j+1,d,2*j+d,w,by omega,by ring,by omega⟩
  · exact ⟨j+2,d,2*j+d,w,by omega,by ring,by omega⟩

end Bits

namespace Bits
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
set_option Elab.async false

theorem region1 : tiles (pair 4 2 2 448) 5000=true := by decide +kernel
theorem region2 : tiles (pair 2 0 1 448) 5000=true := by decide +kernel
theorem region4 : tiles (pair 4 0 4 576) 5000=true := by decide +kernel

theorem small_shift {n : ℕ} {t : ℤ} (ht : Shift t) (hn : n<25000000) (h : n%16=10) :
    Rep n t := by
  rcases ht with rfl|rfl|rfl
  · exact finite_shift region1 hn h (by decide)
  · exact finite_shift region2 hn h (by decide)
  · exact finite_shift region4 hn h (by decide)

#print axioms small_shift
end Bits

namespace Bits

def roll (P J i : ℕ) : ℕ := Nat.rec P (fun j s => P ||| (s >>> (2*(J+j)+1))) i

def odd_row (J i : ℕ) :=
  let m := block (2*(J+i)+1)
  ((roll (pair 0 0 0 768) J i ||| (spread 21845 12 >>> ((J+i)%2))) &&& m) == m

def rows (J R : ℕ) : Bool := Nat.rec true (fun i s => s && odd_row J (i+256)) R

lemma roll_hit {P J i n : ℕ} (h : (roll P J i).testBit n=true) :
    ∃ w b, P.testBit b=true ∧ (J+i)^2+n=w^2+b := by
  induction i generalizing n with
  | zero => exact ⟨J,n,h,rfl⟩
  | succ i ih =>
    change (P ||| (roll P J i >>> (2*(J+i)+1))).testBit n=true at h
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at h
    rcases h with h|h
    · exact ⟨J+(i+1),n,h,rfl⟩
    obtain ⟨w,b,g,e⟩ := ih h
    exact ⟨w,b,g,by nlinarith⟩

lemma odd_holds {J R : ℕ} (h : rows J R=true) {i : ℕ} (hi : i<R) :
    odd_row J (i+256)=true := by
  induction R with
  | zero => omega
  | succ R ih =>
    change (rows J R && odd_row J (R+256))=true at h
    rw [Bool.and_eq_true] at h
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with g|rfl
    · exact ih h.1 g
    · exact h.2

lemma odd_wins {J n : ℕ} (ok : rows J 900=true) (hn : n%2=1)
    (a : J+256 ≤ n.sqrt) (b : n.sqrt<J+1156) :
    ∃ u v w : ℕ, u≤v ∧ n=w^2+2*v^2+3*u^2 := by
  let t := n.sqrt-J-256
  let i := t+256
  have e := odd_holds ok (show t<900 by unfold t;omega)
  change odd_row J i=true at e
  have h : J+i=n.sqrt := by unfold i t;omega
  have l : (J+i)^2≤n := by rw [h,sq];exact Nat.sqrt_le _
  have g : n<(J+i+1)^2 := by rw [h,sq];exact Nat.lt_succ_sqrt _
  simp only [odd_row,beq_iff_eq] at e
  have y := block_hit e (show n-(J+i)^2<2*(J+i)+1 by
    rw [show (J+i+1)^2=(J+i)^2+2*(J+i)+1 by ring] at g;omega)
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at y
  rcases y with y|y
  · obtain ⟨w,d,q,o⟩ := roll_hit y
    obtain ⟨v,_,p⟩ := hit q
    obtain ⟨f,z⟩ := moved p
    obtain ⟨u,c,r⟩ := hit z
    have m := singleton_hit r
    simp only [zero_mul,add_zero] at m f
    exact ⟨u,v,w,by omega,by omega⟩
  · have r := spread_hit (by decide) y
    have d : ∀ j : Fin 16, (21845:ℕ).testBit j.val=true → j.val%2=0 := by decide +kernel
    have m := d ⟨_,Nat.mod_lt _ (by decide)⟩ r
    dsimp only at m
    have p : (J+i)^2%2=(J+i)%2 := by
      rw [Nat.pow_mod]
      rcases Nat.mod_two_eq_zero_or_one (J+i) with e|e <;> rw [e]
    omega

end Bits

namespace Bits
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option Elab.async false
theorem batch4 : rows 3856 900=true := by decide +kernel
theorem batch3 : rows 2956 900=true := by decide +kernel
theorem batch2 : rows 2056 900=true := by decide +kernel
theorem batch1 : rows 1156 900=true := by decide +kernel
theorem batch0 : rows 256 900=true := by decide +kernel

theorem all_odd {n : ℕ} (ho : n%2=1) (lo : 830123≤n) (hi : n<25000000) :
    ∃ u v w : ℕ, u≤v ∧ n=w^2+2*v^2+3*u^2 := by
  have e : n<(n.sqrt+1)^2 := by rw [sq];exact Nat.lt_succ_sqrt _
  have g : n.sqrt^2≤n := by rw [sq];exact Nat.sqrt_le _
  have a : 512≤n.sqrt := by nlinarith
  have b : n.sqrt<5000 := by nlinarith
  by_cases h : n.sqrt<1412
  · exact odd_wins batch0 ho (by omega) (by omega)
  by_cases h : n.sqrt<2312
  · exact odd_wins batch1 ho (by omega) (by omega)
  by_cases h : n.sqrt<3212
  · exact odd_wins batch2 ho (by omega) (by omega)
  by_cases h : n.sqrt<4112
  · exact odd_wins batch3 ho (by omega) (by omega)
  exact odd_wins batch4 ho (by omega) (by omega)

#print axioms all_odd
end Bits

theorem verified25 {n : ℕ} (hi : n<25000000) {c : ℕ} (hc : Coeff c) : Good n c := by
  induction n using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    by_cases h0 : n=0
    · exact good_of_rep (s:=0) ⟨0,0,0,0,by decide,by simp [h0],by decide⟩ (Or.inl (mul_zero _))
    by_cases hd : 4 ∣ n
    · obtain ⟨m,rfl⟩ := hd
      have hm : m < 4*m := by omega
      have h (d : ℕ) (g : Coeff d) := ih m hm (by omega) g
      rcases hc with rfl|rfl|rfl
      · exact scale_two 1 2 0 (by decide) (h 2 (by unfold Coeff;decide))
      · exact scale_two 2 4 0 (by decide) (h 4 (by unfold Coeff;decide))
      · exact scale_two 4 1 1 (by decide) (h 1 (by unfold Coeff;decide))
    by_cases h : n%16=10
    · exact good_req hc (Bits.small_shift (by unfold required Shift;split_ifs <;> simp) hi h)
    by_cases s : Special n
    · exact sporadic s hc
    have go (e : Ordered n) : Good n c := good_of_rep (zero_iff.mpr e) (Or.inl (mul_zero _))
    rcases lt_or_ge n 830123 with z|z
    · exact go (smallOrdered n z hd h s)
    by_cases even : n%4=2
    · exact Wide.largeEven OMAmo302465R1H1Legendre.legendre_three_squares even h hc z
    exact go (Bits.all_odd (by omega) z hi)

def Odd25 := ∀ n : ℕ, n%2=1 → ¬3 ∣ n → 25000000≤n → ∀ c : ℕ, Coeff c → Good n c

def Gap25 := ∀ n : ℕ, n%16=10 → 25000000≤n → n<729^164 → ∀ c : ℕ, Coeff c →
  ¬Wide.Five (6*(n:ℤ)-(required c)^2) →
  ¬Fan.P11.Split (6*(n:ℤ)-(required c)^2) →
  (∀ p : ℕ, p%2=1 → p≠1 → ¬(p:ℤ)^2 ∣ 6*(n:ℤ)-(required c)^2) → Cone n (required c)

theorem partial6 (ho : Odd25) (hh : Gap25) : Target ∧ CubeTarget := by
  apply partial5
  · intro n hn h3 _ c hc
    rcases lt_or_ge n 25000000 with e|e
    · exact verified25 e hc
    · exact ho n hn h3 e c hc
  intro n h high c hc h5 h11 hsq
  rcases lt_or_ge n 25000000 with e|e
  · exact (shifted_iff h hc).mp (verified25 e hc)
  · exact hh n h e high c hc h5 h11 hsq

#print axioms verified25
#print axioms partial6
end PowerEight
