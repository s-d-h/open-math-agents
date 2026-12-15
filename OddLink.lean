import SplitOdd
import RamOdd
import ZeroOdd
import Cut

namespace PowerEight.Fan.Lane.Shore.Scan
variable {n r S i j q b w z : ℕ}

def Avoid (n : ℕ) := ∀ q ∈ primes, ¬Split q n
lemma pos {q : ℕ} (h : q ∈ primes) : 1<q := by
  have a : ∀ k ∈ primes, 1<k := by
    simp only [primes,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
    norm_num
  exact a q h

lemma restore (hq : q ∈ primes) (hi : S*b%q=1) (e : n=r+S*i) :
    S*((r*b%q+i)%q) ≡ n [MOD q] := by
  have a := (Nat.mod_modEq (r*b%q+i) q).trans ((Nat.mod_modEq (r*b) q).add_right i)
  have h1 : S*b ≡ 1 [MOD q] := Nat.ModEq.symm
    (by unfold Nat.ModEq;rw [Nat.mod_eq_of_lt (pos hq),hi])
  calc
    _ ≡ S*(r*b+i) [MOD q] := a.mul_left _
    _ = (S*b)*r+S*i := by ring
    _ ≡ 1*r+S*i [MOD q] := (h1.mul_right _).add_right _
    _ = n := by rw [one_mul,e]

lemma no_square (a : Avoid n) (hq : q ∈ primes) (e : S*j ≡ n [MOD q]) (d : ℕ) :
    (d^2+6*(S*j))%q≠0 := by
  intro h
  have E := (e.mul_left 6).add_left (d^2)
  unfold Nat.ModEq at E
  exact a q hq ⟨d, Nat.dvd_of_mod_eq_zero (E.symm.trans h)⟩

lemma restore_digit (hq : 0<q) (a i : ℕ) :
    ((a%q+i)%q+q-a%q)%q=i%q := by
  let u := (a%q+i)%q
  have h : u+q-a%q+a%q=u+q := Nat.sub_add_cancel (by have := Nat.mod_lt a hq;omega)
  apply Nat.ModEq.add_right_cancel' (a%q)
  change (u+q-a%q+a%q)%q=(i+a%q)%q
  rw [h,Nat.add_mod_right,add_comm i]
  exact Nat.mod_mod _ _

lemma advance (a : Avoid n) (e : n=r+S*i) {m : Jump} (h : jumpValid S m=true) :
    ∃ d, d < m.count ∧ ∀ k, n=r+S*offset m r (d+m.count*k)+S*m.q*(i/m.q) := by
  simp only [jumpValid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hq,hi,hc⟩,allv⟩ := h
  have hp : 0 < m.q := Nat.zero_lt_of_lt (pos hq)
  let u := (r*m.inv%m.q+i)%m.q
  have t := each allv (show u < m.q from Nat.mod_lt _ hp)
  simp only [decide_eq_true_eq] at t
  obtain ⟨small,ok⟩ := t.resolve_left (no_square a hq (restore hq hi e) _)
  refine ⟨_,small,?_⟩
  intro k
  rw [offset,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small,ok]
  unfold u
  rw [restore_digit hp,e]
  have t := congrArg (fun j => S*j) (Nat.mod_add_div i m.q)
  linarith only [t]

lemma path (a : Avoid n) (e : n=r+S*i) {ms : List Jump} (h : jumpsValid S ms=true) :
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
end PowerEight.Fan.Lane.Shore.Scan

namespace PowerEight.Fan.Lane.Shore.Scan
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

lemma keep_at (a : Avoid n) (e : n=r+S*i) (hi : i<w)
    {m : Mask} (h : maskValid S w m=true) : (keep m r).testBit i=true := by
  simp only [maskValid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hq,hb,hw⟩,hv⟩ := h
  have hp : 0 < m.q := Nat.zero_lt_of_lt (pos hq)
  have l := Nat.mod_lt (r*m.inv) hp
  rw [keep,Nat.testBit_shiftRight]
  apply spread_at (by omega)
  have g := each hv (Nat.mod_lt (r*m.inv%m.q+i) hp)
  simp only [Bool.or_eq_true,decide_eq_true_eq] at g
  exact g.resolve_right (no_square a hq (restore hq hb e) _)

lemma sieve_at (a : Avoid n) (e : n=r+S*i) (hi : i<w)
    {L : List Mask} (h : L.all (maskValid S w)=true) {x : ℕ} (hx : x.testBit i=true) :
    (sieve r L x).testBit i=true := by
  induction L generalizing x with
  | nil => exact hx
  | cons m ms ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    have h0 : x≠0 := by intro k;rw [k,Nat.zero_testBit] at hx;contradiction
    rw [sieve,if_neg h0]
    apply ih h.2
    rw [Nat.testBit_and,hx,keep_at a e hi h.1];rfl

lemma safe_at (e : n=r+S*i) {x : ℕ} (h : safe S r w x=true) (hx : x.testBit i=true) :
    n=outlier := by
  have h0 : x≠0 := by intro k;rw [k,Nat.zero_testBit] at hx;contradiction
  rw [safe,if_neg h0] at h
  simp only [decide_eq_true_eq] at h
  obtain ⟨_,g,f⟩ := h
  rw [f,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at hx
  rw [e,← hx,g]

theorem single (a : Avoid n) (e : n%1650=r) (l : n≤b) (h : Clear r b) :
    n=outlier := by
  obtain ⟨p,u,v,t⟩ := h
  simp only [good,Bool.and_eq_true] at u
  have eq : n=r+1650*(n/1650) := by rw [← e,Nat.mod_add_div]
  obtain ⟨j,c,k,g⟩ := path a eq u.1
  have y := t j c
  rw [zero_add,line] at y
  have hh : k<p.width := Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt
    (Nat.le_add_left _ (base 1650 p.jumps r j)) (by rw [← g];exact l.trans_lt v))
  apply safe_at g y
  apply sieve_at a g hh u.2
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  exact hh

theorem exceptional : Ordered outlier := by
  exact ⟨8541,10431,6561374,by decide,by decide +kernel⟩

#print axioms single
#print axioms exceptional
end PowerEight.Fan.Lane.Shore.Scan

namespace PowerEight.Fan.Lane.Shore.Scan
open Grid
variable {n c r b : ℕ}

lemma cap_entry (L : List (ℕ × ℕ)) (h : 100000000≤n) (hb : n≤cap r L) :
    (r,cap r L) ∈ L := by
  induction L with
  | nil => simp [cap] at hb;omega
  | cons a L ih =>
    obtain ⟨x,y⟩ := a
    rw [cap] at hb ⊢
    split_ifs at hb ⊢ with e
    · subst r;exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hb)

def RamCase : Prop := ∀ {n : ℕ} {t : ℤ}, n%2=1 → 0<t → t%3≠0 →
    5 ∣ 6*(n:ℤ)-t^2 → Split11 (6*(n:ℤ)-t^2) →
    100000000≤n → 100*t^2 < 6*(n:ℤ) → Cone n t

lemma enough (ram : RamCase) (hc : Coeff c) (ho : n%2=1) (hn : 100000000≤n)
    (hr : n%1650=r) (hb : b<n) {j : ℕ} (ok : hit r c b j=true) : Good n c := by
  let t := required c*8^j
  change decide (0<t ∧ t%3≠0 ∧
    ((25∣6*(r:ℤ)-t^2 ∧ 70401*t^2<6*((b:ℤ)+1)) ∨
      (5∣6*(r:ℤ)-t^2 ∧ ((6*(r:ℤ)-t^2)%11=2 ∨ (6*(r:ℤ)-t^2)%11=6 ∨
        (6*(r:ℤ)-t^2)%11=7 ∨ (6*(r:ℤ)-t^2)%11=8 ∨ (6*(r:ℤ)-t^2)%11=10) ∧
        100*t^2<6*((b:ℤ)+1))))=true at ok
  obtain ⟨ht,h3,h⟩ := of_decide_eq_true ok
  rcases h with ⟨e,f⟩|⟨e,f,g⟩
  · apply early_odd ho hc j
    left
    change 25 ∣ 6*(n:ℤ)-t^2 ∧ 70401*t^2<6*(n:ℤ)
    omega
  · apply Weave.shift hc j
    apply ram (t:=t) ho ht h3 (by omega) _ hn (by omega)
    unfold Split11;omega

def TableCase := ∀ t ∈ cutTable, Clear t.1 t.2

lemma reduced (ram : RamCase) (tab : TableCase) (ho : n%2=1) (hc : Coeff c)
    (hn : 100000000≤n) (h3 : ¬3∣n) (h5 : n%5=1 ∨ n%5=4) (a : Avoid n) :
    Good n c := by
  let r := n%1650
  have hr : n%1650=r := rfl
  have ok := each rowCheck (show r<1650 from Nat.mod_lt _ (by decide))
  simp only [rowPass,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,List.all_eq_true] at ok
  rcases ok with (z|⟨d,_,e⟩)|y
  · omega
  · exact False.elim (a 11 (by simp [primes]) ⟨d,by omega⟩)
  obtain ⟨j,_,f⟩ := y c (by simpa [Coeff] using hc)
  by_cases l : cap r cutTable<n
  · exact enough ram hc ho hn hr l f
  have le := le_of_not_gt l
  have z := single a hr le (tab _ (cap_entry _ hn le))
  rw [z]
  exact good_of_rep (zero_iff.mpr exceptional) (Or.inl (mul_zero _))

def ZeroCase := ∀ {q n : ℕ}, q ∈ primes →
  n%2=1 → 100000000≤n → (n%5=1 ∨ n%5=4) → Split q n → Ordered n

def SplitCase := ∀ {n c : ℕ}, n%2=1 → Coeff c → n%5≠1 → n%5≠4 → Good n c

theorem combine (sp : SplitCase) (ram : RamCase) (zero : ZeroCase) (tab : TableCase)
    {n c : ℕ} (ho : n%2=1) (hc : Coeff c) : Good n c := by
  rcases lt_or_ge n 100000000 with l|l
  · exact verified100 l hc
  by_cases h : n%5=1 ∨ n%5=4
  · by_contra e
    have h3 : ¬3∣n := by
      rcases (restrict10 (by omega) hc e).2 with z|z
      · exact z.2.1
      · have := z.1;omega
    apply e
    apply reduced ram tab ho hc l h3 h
    intro q hq hs
    exact e (good_of_rep (zero_iff.mpr (zero hq ho l h hs)) (Or.inl (mul_zero _)))
  exact sp ho hc (by omega) (by omega)

#print axioms combine
end PowerEight.Fan.Lane.Shore.Scan

namespace PowerEight
open Fan.Lane.Shore
/-- All inputs to the rotation argument are discharged. The remaining
    premise records the finite coverage of the 82 progressions. -/
lemma odd_of_table (tab : Scan.TableCase) {n c : ℕ} (ho : n%2=1) (hc : Coeff c) :
    Good n c := Scan.combine odd_split5 odd_ram11 zero_split tab ho hc
#print axioms odd_of_table
end PowerEight
