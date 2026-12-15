import Def12a
import Def10c
import Def11P7
import Def11P13
import Def11P17
import Def11P19
import Def11P23
namespace PowerEight

def EarlierShift (n : ℕ) (t : ℤ) : Prop :=
  (25 ∣ 6*(n:ℤ)-t^2 ∧ 70401*t^2 < 6*(n:ℤ)) ∨
  (Fan.Lane.Grid.Split5 (6*(n:ℤ)-t^2) ∧
   Fan.Lane.Grid.Split11 (6*(n:ℤ)-t^2) ∧ 11265*t^2 < 6*(n:ℤ))

theorem early_odd {n c : ℕ} (odd : n%2=1) (hc : Coeff c) (j : ℕ)
    (h : EarlierShift n (required c * 8^j)) : Good n c := by
  have three : Three := OMAmo302465R1H1Legendre.legendre_three_squares
  let t := required c*8^j
  have ht : 0<t := by
    have w : 0<required c := by unfold required;split_ifs <;> decide
    unfold t;positivity
  have h3 : t%3≠0 := by
    have aux (l : ℕ) : (8:ℤ)^l%3=1 ∨ (8:ℤ)^l%3=2 := by
      induction l with
      | zero => decide
      | succ j ih => rw [pow_succ];omega
    have w := aux j
    unfold t required;split_ifs <;> omega
  have ok : Cone n t := by
    rcases h with ⟨sq,k⟩|⟨s,l,k⟩
    · exact Fan.Lane.square5 three odd ht h3 sq k
    · exact Fan.Lane.Grid.State.two_primes ⟨Fan.Lane.Grid.State.zones,Fan.Lane.Grid.State.shields⟩
        (Fan.Lane.Grid.State.supply three) odd ht h3 s l k
  apply good_of_rep (s:=t) (rep_of_cone ht.le ok)
  right
  have q : (c:ℤ)*required c=1 ∨ (c:ℤ)*required c=8 := by
    rcases hc with rfl|rfl|rfl <;> decide
  unfold t
  rw [← mul_assoc]
  rcases q with q|q
  · exact ⟨j,by rw [q,one_mul]⟩
  · exact ⟨j+1,by rw [q,pow_succ']⟩

#print axioms early_odd
end PowerEight

namespace PowerEight

def PrimeCase (M : ℤ) : Prop :=
  Fan.Sieve.P7.Split M ∨ Fan.Sieve.P13.Split M ∨ Fan.Sieve.P17.Split M ∨ Fan.Sieve.P19.Split M ∨ Fan.Sieve.P23.Split M

theorem more_primes {m c : ℕ} (ten : m%16=10) (hc : Coeff c) (large : 25000000 ≤ m)
    (sp : PrimeCase (6*(m:ℤ)-(required c)^2)) : Good m c := by
  apply (shifted_iff ten hc).mpr
  have three : Three := OMAmo302465R1H1Legendre.legendre_three_squares
  have ht : Shift (required c) := by unfold required Shift;split_ifs <;> simp
  rcases sp with s|s|s|s|s
  · exact Fan.Sieve.P7.cone three ten ht large s
  · exact Fan.Sieve.P13.cone three ten ht large s
  · exact Fan.Sieve.P17.cone three ten ht large s
  · exact Fan.Sieve.P19.cone three ten ht large s
  · exact Fan.Sieve.P23.cone three ten ht large s

def Pending (m c : ℕ) : Prop := OpenSet10 m c ∧
    (m%16=10 → ¬ PrimeCase (6*(m:ℤ)-(required c)^2)) ∧
    (m%2=1 → ∀ j : ℕ, ¬ EarlierShift m (required c*8^j))

theorem descent11 {n c : ℕ} (hc : Coeff c) (no : ¬Good n c) :
    ∃ a m d : ℕ, n=4^a*m ∧ Coeff d ∧ ¬Good m d ∧ Pending m d := by
  obtain ⟨a,m,d,e,hd,k,l⟩ := descent10 hc no
  exact ⟨a,m,d,e,hd,k,l,fun ten s => k (more_primes ten hd l.1 s),
    fun odd j s => k (early_odd odd hd j s)⟩

theorem finite_test11 : Target ↔ ∀ m c : ℕ, Coeff c → Pending m c → Good m c := by
  constructor
  · exact fun t m c hc _ => t c hc m
  · intro h c hc n
    by_contra e
    obtain ⟨_,m,d,_,hd,bad,k⟩ := descent11 hc e
    exact bad (h m d hd k)

theorem both11 (h : ∀ m c : ℕ, Coeff c → Pending m c → Good m c) :
    Target ∧ CubeTarget :=
  ⟨finite_test11.mpr h,cubes_of_powers (finite_test11.mpr h)⟩

#print axioms more_primes
#print axioms descent11
#print axioms finite_test11
#print axioms both11
end PowerEight
namespace PowerEight
namespace Bits

def line100 (P mask J i : ℕ) :=
  let m := block (2*(J+i)+1)
  ((roll P J i ||| (spread mask 12 >>> ((J+i)^2%16))) &&& m) == m

def test100 (P mask J R : ℕ) : Bool :=
  Nat.rec true (fun i s => s && line100 P mask J (i+384)) R

lemma holds100 {P mask J R : ℕ} (h : test100 P mask J R=true) {i : ℕ} (hi : i<R) :
    line100 P mask J (i+384)=true := by
  induction R with
  | zero => omega
  | succ R ih =>
    change (test100 P mask J R && line100 P mask J (R+384))=true at h
    rw [Bool.and_eq_true] at h
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with g|rfl
    · exact ih h.1 g
    · exact h.2

lemma tile100 {P mask J n : ℕ} (ok : test100 P mask J 1000=true)
    (hm : mask < 2^16) (hn : mask.testBit (n%16)=false)
    (a : J+384 ≤ n.sqrt) (b : n.sqrt<J+1384) :
    ∃ w d, P.testBit d=true ∧ n=w^2+d := by
  let t := n.sqrt-J-384
  let i := t+384
  have e := holds100 ok (show t<1000 by unfold t;omega)
  change line100 P mask J i=true at e
  have h : J+i=n.sqrt := by unfold i t;omega
  have l : (J+i)^2≤n := by rw [h,sq];exact Nat.sqrt_le _
  have g : n<(J+i+1)^2 := by rw [h,sq];exact Nat.lt_succ_sqrt _
  simp only [line100,beq_iff_eq] at e
  have y := block_hit e (show n-(J+i)^2<2*(J+i)+1 by
    rw [show (J+i+1)^2=(J+i)^2+2*(J+i)+1 by ring] at g;omega)
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at y
  rcases y with y|y
  · obtain ⟨w,d,q,o⟩ := roll_hit y
    exact ⟨w,d,q,by omega⟩
  · have r := spread_hit hm y
    rw [show ((J+i)^2%16+(n-(J+i)^2))%16=n%16 by omega,hn] at r
    exact (Bool.false_ne_true r).elim

def Batch100 (P mask : ℕ) := ∀ n : ℕ, 25000000≤n → n<100000000 →
    mask.testBit (n%16)=false → ∃ w d, P.testBit d=true ∧ n=w^2+d

lemma group100 {P mask : ℕ} (hm : mask < 2^16)
    (a : test100 P mask 4616 1000=true)
    (b : test100 P mask 5616 1000=true)
    (c : test100 P mask 6616 1000=true)
    (d : test100 P mask 7616 1000=true)
    (e : test100 P mask 8616 1000=true) : Batch100 P mask := by
  intro n lo hi k
  have l : 5000≤n.sqrt := Nat.le_sqrt.mpr lo
  have h : ¬10000≤n.sqrt := fun x => hi.not_ge (Nat.le_sqrt.mp x)
  by_cases u : n.sqrt<6000
  · exact tile100 a hm k (by omega) (by omega)
  by_cases v : n.sqrt<7000
  · exact tile100 b hm k (by omega) (by omega)
  by_cases w : n.sqrt<8000
  · exact tile100 c hm k (by omega) (by omega)
  by_cases z : n.sqrt<9000
  · exact tile100 d hm k (by omega) (by omega)
  exact tile100 e hm k (by omega) (by omega)

lemma rerun {n a b c K : ℕ} {t : ℤ}
    (check : Batch100 (pair a b c K) 64511) (lo : 25000000≤n) (hi : n<100000000)
    (h10 : n%16=10)
    (h : (t=1 ∧ a=4 ∧ b=2 ∧ c=2) ∨ (t=2 ∧ a=2 ∧ b=0 ∧ c=1) ∨
      (t=4 ∧ a=4 ∧ b=0 ∧ c=4)) : Rep n t := by
  obtain ⟨w,u,hw,he⟩ := check n lo hi (by rw [h10];decide)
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


lemma odd100 {n K : ℕ} (check : Batch100 (pair 0 0 0 K) 21845)
    (lo : 25000000≤n) (hi : n<100000000) (ho : n%2=1) : Ordered n := by
  have d : ∀ j : Fin 16, j.val%2=1 → (21845:ℕ).testBit j.val=false := by decide +kernel
  obtain ⟨w,b,g,o⟩ := check n lo hi (d ⟨_,Nat.mod_lt _ (by decide)⟩ (by dsimp;omega))
  obtain ⟨v,_,p⟩ := hit g
  obtain ⟨f,z⟩ := moved p
  obtain ⟨u,c,r⟩ := hit z
  have m := singleton_hit r
  simp only [zero_mul,add_zero] at m f
  exact ⟨u,v,w,by omega,by omega⟩

lemma pairEq : pair = Num12.pair := by rfl
lemma testEq : test100 = Num12.test100 := by rfl
theorem group0 : Batch100 (pair 4 2 2 680) 64511 := by
  refine group100 (by decide) ?_ ?_ ?_ ?_ ?_
  · rw [testEq,pairEq];exact Num12.row0_0
  · rw [testEq,pairEq];exact Num12.row0_1
  · rw [testEq,pairEq];exact Num12.row0_2
  · rw [testEq,pairEq];exact Num12.row0_3
  · rw [testEq,pairEq];exact Num12.row0_4
theorem group1 : Batch100 (pair 2 0 1 784) 64511 := by
  refine group100 (by decide) ?_ ?_ ?_ ?_ ?_
  · rw [testEq,pairEq];exact Num12.row1_0
  · rw [testEq,pairEq];exact Num12.row1_1
  · rw [testEq,pairEq];exact Num12.row1_2
  · rw [testEq,pairEq];exact Num12.row1_3
  · rw [testEq,pairEq];exact Num12.row1_4
theorem group2 : Batch100 (pair 4 0 4 960) 64511 := by
  refine group100 (by decide) ?_ ?_ ?_ ?_ ?_
  · rw [testEq,pairEq];exact Num12.row2_0
  · rw [testEq,pairEq];exact Num12.row2_1
  · rw [testEq,pairEq];exact Num12.row2_2
  · rw [testEq,pairEq];exact Num12.row2_3
  · rw [testEq,pairEq];exact Num12.row2_4
theorem group3 : Batch100 (pair 0 0 0 1216) 21845 := by
  refine group100 (by decide) ?_ ?_ ?_ ?_ ?_
  · rw [testEq,pairEq];exact Num12.row3_0
  · rw [testEq,pairEq];exact Num12.row3_1
  · rw [testEq,pairEq];exact Num12.row3_2
  · rw [testEq,pairEq];exact Num12.row3_3
  · rw [testEq,pairEq];exact Num12.row3_4


theorem small100 {n : ℕ} {t : ℤ} (ht : Shift t) (lo : 25000000≤n) (hi : n<100000000)
    (h : n%16=10) : Rep n t := by
  rcases ht with rfl|rfl|rfl
  · exact rerun group0 lo hi h (by decide)
  · exact rerun group1 lo hi h (by decide)
  · exact rerun group2 lo hi h (by decide)

end Bits
theorem verified100 {n : ℕ} (hi : n<100000000) {c : ℕ} (hc : Coeff c) : Good n c := by
  induction n using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    by_cases lt : n<25000000
    · exact verified25 lt hc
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
    · exact good_req hc (Bits.small100 (by unfold required Shift;split_ifs <;> simp) (by omega) hi h)
    by_cases s : Special n
    · exact sporadic s hc
    have go (e : Ordered n) : Good n c := good_of_rep (zero_iff.mpr e) (Or.inl (mul_zero _))
    rcases lt_or_ge n 830123 with z|z
    · exact go (smallOrdered n z hd h s)
    by_cases even : n%4=2
    · exact Wide.largeEven OMAmo302465R1H1Legendre.legendre_three_squares even h hc z
    exact go (Bits.odd100 Bits.group3 (by omega) hi (by omega))

#print axioms verified100
end PowerEight

namespace PowerEight

def Left100 (n c : ℕ) := 100000000 ≤ n ∧ Pending n c

theorem test100 : Target ↔ ∀ n c : ℕ, Coeff c → Left100 n c → Good n c := by
  constructor
  · exact fun t n c hc _ => t c hc n
  intro h
  apply finite_test11.mpr
  intro n c hc g
  rcases lt_or_ge n 100000000 with l|l
  · exact verified100 l hc
  · exact h n c hc ⟨l,g⟩

theorem both100 (h : ∀ n c : ℕ, Coeff c → Left100 n c → Good n c) :
    Target ∧ CubeTarget := ⟨test100.mpr h,cubes_of_powers (test100.mpr h)⟩

#print axioms test100
#print axioms both100
end PowerEight
