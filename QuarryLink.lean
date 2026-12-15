import Residual
import Quarry

namespace PowerEight.Fan.FanPrime.Quarry
variable {n r S i j q b w z : ℕ}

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

lemma member (hq : q ∈ primes) : q=5 ∨ q ∈ tables ∧ q≠107 ∧ q≠113 := by
  have g : ∀ j ∈ primes, j=5 ∨ j ∈ tables ∧ j≠107 ∧ j≠113 := by decide +kernel
  exact g q hq

lemma no_square (a : Sieved n) (hq : q ∈ primes) (e : S*j ≡ n [MOD q]) (d : ℕ) :
    ¬((q=5 ∨ (0<d ∧ d<q)) ∧ (d^2+S*j)%q=0) := by
  rintro ⟨g,h⟩
  have E := e.add_left (d^2)
  unfold Nat.ModEq at E
  have p : ((d:ZMod q)^2+(n:ZMod q))=0 := by
    rw [← Nat.cast_pow,← Nat.cast_add,ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_of_mod_eq_zero (E.symm.trans h)
  rcases member hq with rfl|⟨l,x,y⟩
  · exact a.1 _ p
  have t := a.2 q l x y _ p
  rw [ZMod.natCast_eq_zero_iff] at t
  rcases g with rfl|⟨u,v⟩
  · exact (by decide : 5∉tables) l
  exact (not_le.mpr v) (Nat.le_of_dvd u t)

lemma restore_digit (hq : 0<q) (a i : ℕ) :
    ((a%q+i)%q+q-a%q)%q=i%q := by
  let u := (a%q+i)%q
  have h : u+q-a%q+a%q=u+q := Nat.sub_add_cancel (by have := Nat.mod_lt a hq;omega)
  apply Nat.ModEq.add_right_cancel' (a%q)
  change (u+q-a%q+a%q)%q=(i+a%q)%q
  rw [h,Nat.add_mod_right,add_comm i]
  exact Nat.mod_mod _ _

lemma advance (a : Sieved n) (e : n=r+S*i) {m : Jump} (h : jumpValid S m=true) :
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

lemma path (a : Sieved n) (e : n=r+S*i) {ms : List Jump} (h : jumpsValid S ms=true) :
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
end PowerEight.Fan.FanPrime.Quarry

namespace PowerEight.Fan.FanPrime.Quarry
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

lemma keep_at (a : Sieved n) (e : n=r+S*i) (hi : i<w)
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

lemma sieve_at (a : Sieved n) (e : n=r+S*i) (hi : i<w)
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
    n∈rare := by
  have h0 : x≠0 := by intro k;rw [k,Nat.zero_testBit] at hx;contradiction
  rw [safe,if_neg h0] at h
  obtain ⟨k,hk,a⟩ := List.any_eq_true.mp h
  simp only [decide_eq_true_eq] at a
  obtain ⟨_,g,f⟩ := a
  rw [f,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at hx
  rw [e,← hx,g]
  exact hk

theorem single (a : Sieved n) (e : n%24=r) (l : n≤b) (h : Clear r b) :
    n∈rare := by
  obtain ⟨p,u,v,t⟩ := h
  simp only [good,Bool.and_eq_true] at u
  have eq : n=r+24*(n/24) := by rw [← e,Nat.mod_add_div]
  obtain ⟨j,c,k,g⟩ := path a eq u.1
  have y := t j c
  rw [zero_add,line] at y
  have hh : k<p.width := Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt
    (Nat.le_add_left _ (base 24 p.jumps r j)) (by rw [← g];exact l.trans_lt v))
  apply safe_at g y
  apply sieve_at a g hh u.2
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  exact hh

#print axioms single

def Hit (n : ℕ) (r : ℤ) := ∃ v, Fr n r v ∧ Angle v.x v.y v.z

lemma exhibits {n : ℕ} {r : ℤ} (x y z : ℤ) (f : x^2+y^2+z^2=↑n ∧ x%3=r%3 ∧
    y%3=r%3 ∧ z%3=0 ∧ Angle x y z) : Hit n r :=
  ⟨⟨x,y,z⟩,⟨f.1,f.2.1,f.2.2.1,f.2.2.2.1⟩,f.2.2.2.2⟩

set_option maxHeartbeats 1500000 in
theorem hits (a : n∈rare) : Hit n 1 ∧ Hit n 2 := by
  simp only [rare,List.mem_cons,List.not_mem_nil,or_false] at a
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨exhibits (5977) (-12953) (4273263) (by unfold Angle Pass; decide +kernel),
      exhibits (2381) (9761) (4273275) (by unfold Angle Pass; decide +kernel)⟩
  · exact ⟨exhibits (13291) (-6599) (6365625) (by unfold Angle Pass; decide +kernel),
      exhibits (2969) (-14539) (6365625) (by unfold Angle Pass; decide +kernel)⟩
  · exact ⟨exhibits (3529) (-8465) (6675891) (by unfold Angle Pass; decide +kernel),
      exhibits (8465) (-3529) (6675891) (by unfold Angle Pass; decide +kernel)⟩
  · exact ⟨exhibits (13381) (-2846) (6716019) (by unfold Angle Pass; decide +kernel),
      exhibits (2846) (-13381) (6716019) (by unfold Angle Pass; decide +kernel)⟩
  · exact ⟨exhibits (6535) (-10118) (6768333) (by unfold Angle Pass; decide +kernel),
      exhibits (5282) (-10825) (6768333) (by unfold Angle Pass; decide +kernel)⟩
  · exact ⟨exhibits (3646) (8431) (8631495) (by unfold Angle Pass; decide +kernel),
      exhibits (1598) (-19813) (8631477) (by unfold Angle Pass; decide +kernel)⟩
  · exact ⟨exhibits (5194) (22921) (8973381) (by unfold Angle Pass; decide +kernel),
      exhibits (5135) (29138) (8973363) (by unfold Angle Pass; decide +kernel)⟩
  · exact ⟨exhibits (4807) (-22658) (10483587) (by unfold Angle Pass; decide +kernel),
      exhibits (22658) (-4807) (10483587) (by unfold Angle Pass; decide +kernel)⟩
  · exact ⟨exhibits (17422) (-13037) (10673097) (by unfold Angle Pass; decide +kernel),
      exhibits (4355) (16199) (10673106) (by unfold Angle Pass; decide +kernel)⟩
  · exact ⟨exhibits (1921) (-1109) (11007729) (by unfold Angle Pass; decide +kernel),
      exhibits (1109) (-1921) (11007729) (by unfold Angle Pass; decide +kernel)⟩
  · exact ⟨exhibits (10651) (-14651) (12186885) (by unfold Angle Pass; decide +kernel),
      exhibits (14651) (-10651) (12186885) (by unfold Angle Pass; decide +kernel)⟩
  · exact ⟨exhibits (19270) (-43223) (13405887) (by unfold Angle Pass; decide +kernel),
      exhibits (3905) (29273) (13405938) (by unfold Angle Pass; decide +kernel)⟩
  · exact ⟨exhibits (31621) (-13379) (13719489) (by unfold Angle Pass; decide +kernel),
      exhibits (8753) (21065) (13719513) (by unfold Angle Pass; decide +kernel)⟩
  · exact ⟨exhibits (24313) (-5777) (13748085) (by unfold Angle Pass; decide +kernel),
      exhibits (5777) (-24313) (13748085) (by unfold Angle Pass; decide +kernel)⟩
  · exact ⟨exhibits (11143) (-8543) (14064405) (by unfold Angle Pass; decide +kernel),
      exhibits (8543) (-11143) (14064405) (by unfold Angle Pass; decide +kernel)⟩
  · exact ⟨exhibits (14185) (-18149) (14508201) (by unfold Angle Pass; decide +kernel),
      exhibits (18149) (-14185) (14508201) (by unfold Angle Pass; decide +kernel)⟩
  · exact ⟨exhibits (43081) (-17429) (14539695) (by unfold Angle Pass; decide +kernel),
      exhibits (17429) (-43081) (14539695) (by unfold Angle Pass; decide +kernel)⟩
  · exact ⟨exhibits (4321) (-815) (15054894) (by unfold Angle Pass; decide +kernel),
      exhibits (815) (-4321) (15054894) (by unfold Angle Pass; decide +kernel)⟩
  · exact ⟨exhibits (39955) (-15221) (15303231) (by unfold Angle Pass; decide +kernel),
      exhibits (15221) (-39955) (15303231) (by unfold Angle Pass; decide +kernel)⟩
  · exact ⟨exhibits (15649) (-44099) (15575769) (by unfold Angle Pass; decide +kernel),
      exhibits (44099) (-15649) (15575769) (by unfold Angle Pass; decide +kernel)⟩

lemma reject {t : ℤ} (c : Case n t) (a : n∈rare) : False := by
  have j : Hit n (t%3) := by
    have ht := c.ht
    rcases (show t%3=1 ∨ t%3=2 by omega) with h|h
    · rw [h];exact (hits a).1
    rw [h];exact (hits a).2
  obtain ⟨v,f,g⟩ := j
  have b := f.a3
  have d := f.b3
  exact (c.bad v ⟨f.norm,by omega,by omega,f.e3⟩).1 g

theorem short_goal (u : Clear 11 250000000000000) (v : Clear 14 250000000000000) :
    ShortGoal := by
  intro D t c _ l g
  have b := c.hm
  have e := c.hr
  apply reject c
  rcases (show D%24=11 ∨ D%24=14 by omega) with a|a
  · exact single g a l.le u
  exact single g a l.le v
#print axioms short_goal
end PowerEight.Fan.FanPrime.Quarry
