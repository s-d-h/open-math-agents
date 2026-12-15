import Def9
import Def10p
namespace PowerEight

namespace Fan.Bound.Kraft

def rate : ℕ → Vec → ℤ → ℕ → ℕ × ℕ
  | 0,v,h,n => (if loose v h then 4 else 0,n/2)
  | k+1,v,h,n =>
    if n%2=0 then (if loose v h then 4*3^(k+1) else 0,n/2) else
      let A := rate k (pulse v 0) (3*h) (n/2)
      let B := rate k (pulse v 1) (3*h) A.2
      let C := rate k (pulse v 2) (3*h) B.2
      (max (3^(k+1)) (2*(A.1+B.1+C.1)),C.2)

lemma fee_eq (k : ℕ) {v : Vec} {x y z h c : ℕ}
    (hx : v.x=x-(c:ℤ)) (hy : v.y=y-(c:ℤ)) (hz : v.z=z-(c:ℤ))
    (ax : x≤2*c) (ay : y≤2*c) (az : z≤2*c) (n : ℕ) :
    fee k x y z h c n=rate k v h n := by
  induction k generalizing v x y z h c n with
  | zero => rw [fee,rate,tick,gateN_ok hx hy hz]
  | succ k ih =>
    rw [fee,rate,show 3*(h:ℤ)=((3*h:ℕ):ℤ) by omega]
    split
    · rw [tick,gateN_ok hx hy hz]
    · dsimp only
      have u (m : ℕ) :
          fee k (x+2*y+4*c-2*z) (2*x+y+2*z) (2*x+6*c-2*y-z) (3*h) (5*c) m=
          rate k (pulse v 0) (3*h:ℕ) m := by apply ih <;> norm_num [pulse] <;> omega
      have w (m : ℕ) :
          fee k (10*c-(2*x+6*c-2*y-z)) (10*c-(x+2*y+4*c-2*z)) (2*x+y+2*z) (3*h) (5*c) m=
          rate k (pulse v 1) (3*h:ℕ) m := by apply ih <;> norm_num [pulse] <;> omega
      have z' (m : ℕ) :
          fee k (10*c-(2*x+y+2*z)) (2*x+6*c-2*y-z) (10*c-(x+2*y+4*c-2*z)) (3*h) (5*c) m=
          rate k (pulse v 2) (3*h:ℕ) m := by apply ih <;> norm_num [pulse] <;> omega
      rw [u,w,z']

def OK (v : Vec) (h : ℤ) (n : ℕ) :=
    (n%2=0 → (rate 13 v h n).1=0) ∧ (rate 13 v h n).1≤4*3^13

lemma settle_ok {v : Vec} {x y z h : ℕ}
    (hx : v.x=x-(256:ℤ)) (hy : v.y=y-(256:ℤ)) (hz : v.z=z-(256:ℤ))
    (ax : x≤512) (ay : y≤512) (az : z≤512) (n : ℕ) (e : settle x y z h n≠0) :
    OK v h n := by
  unfold settle at e
  simp only [fee_eq 13 hx hy hz ax ay az] at e
  unfold OK
  split at e <;> omega

lemma sampled {i a b r n : ℕ} (ha : a≤512) (hb : b≤512) (e : sample i a b r n≠0) :
    OK (face i (a-256) (b-256)) (2*r+2) n := by
  rw [show 2*(r:ℤ)+2=↑(2*r+2:ℕ) by omega]
  unfold sample at e
  dsimp only at e
  simp only [face]
  split_ifs at e ⊢ <;> first | omega | (apply settle_ok _ _ _ _ _ _ _ e <;> (try dsimp) <;> omega)

end Fan.Bound.Kraft

namespace Fan.Bound.Kraft

lemma sample_zero (i a b r : ℕ) : sample i a b r 0=0 := by
  have aux (x y z h : ℕ) : settle x y z h 0=0 := by
    unfold settle;dsimp only;split
    · rfl
    · rfl
  simp only [sample,aux,ite_self]

lemma exam_zero (i k a b r : ℕ) : examine i k a b r 0=0 := by
  cases k <;> simp [examine,sample_zero]

lemma follow (i k a b r n : ℕ) (x y A : ℤ)
    (er : r=2^k) (la : r≤a) (lb : r≤b) (ha : a+r≤512) (hb : b+r≤512)
    (hx : InBand A x a r) (hy : InBand A y b r) (ok : examine i k a b r n≠0) :
    ∃ a b r t : ℕ, InBand A x a r ∧ InBand A y b r ∧
      OK (face i (a-256) (b-256)) (2*r+2) t := by
  induction k generalizing a b r n with
  | zero => exact ⟨a,b,r,n/2,hx,hy,sampled (by omega) (by omega) ok⟩
  | succ k ih =>
    rw [examine] at ok
    split at ok
    · exact ⟨a,b,r,n/2,hx,hy,sampled (by omega) (by omega) ok⟩
    dsimp only at ok
    let e := 2^k
    have he : r=2*e := er.trans (pow_succ' _ _)
    have hd : r/2=e := by omega
    rw [hd] at ok
    have prv {s a b : ℕ} (h : examine i k a b e s ≠ 0) : s ≠ 0 :=
      fun r => h (by rw [r,exam_zero])
    rw [he] at hx hy
    rcases bisect (by omega) hx with g|g <;>
      rcases bisect (by omega) hy with h|h
    · exact ih _ _ e _ rfl (by omega) (by omega) (by omega) (by omega) g h (prv (prv (prv ok)))
    · exact ih _ _ e _ rfl (by omega) (by omega) (by omega) (by omega) g h (prv (prv ok))
    · exact ih _ _ e _ rfl (by omega) (by omega) (by omega) (by omega) g h (prv ok)
    · exact ih _ _ e _ rfl (by omega) (by omega) (by omega) (by omega) g h ok

end Fan.Bound.Kraft

namespace Fan.Bound.Kraft
open Flow

variable {m t : ℤ} (F : Flow m t)

def CapAt (i : ℕ) := ∀ S : Finset Vec, Cluster m t S → F.Sep i S →
    2^i*S.card≤3^i*4

lemma down {i : ℕ} {S : Finset Vec} (s : F.Sep (i+1) S) (a : Fin 3) :
    F.Sep i (F.part a S) := by
  apply F.subsep
  intro u hu w hw e
  exact s _ hu _ hw (F.take e (by omega))

lemma accumulate {i j a b c : ℕ} {S : Finset Vec} (cl : Cluster m t S)
    (u : 2^i * 3^j * (F.part 0 S).card ≤ 3^i * a)
    (v : 2^i * 3^j * (F.part 1 S).card ≤ 3^i * b)
    (w : 2^i * 3^j * (F.part 2 S).card ≤ 3^i * c) :
    2^(i+1) * 3^(j+1) * S.card ≤ 3^(i+1)*(2*(a+b+c)) := by
  have g := Nat.mul_le_mul_left (2^i * 3^j) (F.split_card cl)
  simp only [pow_succ]
  linarith only [u,v,w,g]

lemma charge (no : AllBad m t) (k j : ℕ)
    (prior : ∀ i, i<j → CapAt F i)
    {S : Finset Vec} (cl : Cluster m t S) (s : F.Sep j S)
    {p A h : ℤ} {v : Vec} (hp : 0<p) (ha : 0<A) (hh : 0≤h) (g : Near S p A v h)
    (n : ℕ) (stop : (k=0 ∨ n%2=0) → 2^j*S.card≤3^j*4) :
    2^j * 3^k * S.card ≤ 3^j*(rate k v h n).1 := by
  induction k generalizing S p v h j n with
  | zero =>
    rcases S.eq_empty_or_nonempty with e|⟨u,hu⟩
    · simp [e]
    have b := loose_of_near hp ha hh (no _ (cl.1 _ hu)) (g _ hu)
    simpa only [rate,b,if_true,pow_zero,mul_one] using stop (Or.inl rfl)
  | succ k ih =>
    rcases S.eq_empty_or_nonempty with e|⟨u,hu⟩
    · simp [e]
    rw [rate]
    split
    · rename_i e
      have b := loose_of_near hp ha hh (no _ (cl.1 _ hu)) (g _ hu)
      rw [if_pos b]
      simp only
      rw [mul_right_comm]
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (stop (Or.inr e))
    · dsimp only
      obtain _|j := j
      · have h : S.card ≤ 1 := by
          rw [Finset.card_le_one]
          exact fun _ a _ b => s _ a _ b trivial
        simp only [pow_zero,one_mul]
        exact (Nat.mul_le_mul_left _ h).trans (by rw [mul_one];exact le_max_left _ _)
      apply le_trans _ (Nat.mul_le_mul_left _ (le_max_right _ _))
      have child (a : Fin 3) (r : ℕ) :
          2^j*3^k*(F.part a S).card ≤ 3^j * (rate k (pulse v a.val) (3*h) r).1 :=
        ih j (fun i l => prior i (by omega)) (F.subcluster a cl)
          (down F s a) (by omega) (by omega) (F.subnear a cl g) r
          (fun _ => prior j (by omega) _ (F.subcluster a cl) (down F s a))
      exact accumulate F cl (child 0 _) (child 1 _) (child 2 _)

lemma master (su : Survey) (ht : t%3≠0) (no : AllBad m t) (j : ℕ) : CapAt F j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro S c s
    rcases S.eq_empty_or_nonempty with e|⟨v,hv⟩
    · simp [e]
    obtain ⟨i,A,x,y,ha,hm,hx,hy,e⟩ := rim _ ht (c.1 _ hv)
    obtain ⟨mark,ok⟩ := su i
    have init {z : ℤ} (ez : |z|≤A) : InBand A (256*z) 256 256 := by
      norm_num [InBand,abs_mul];omega
    obtain ⟨a,b,r,n,hx',hy',p,q⟩ := follow i.val 8 256 256 256 mark _ _ A rfl
      (by decide) (by decide) (by decide) (by decide) (init hx) (init hy) ok
    let z := face i.val (a-256) (b-256)
    have h : Near S 256 A z (2*r+2) := by
      intro w hw
      apply join_box (box_cluster ha hm (c.2 _ hw _ hv))
      rw [e];exact box_of_band i ha hx' hy'
    have r' : n%2≠0 := by
      intro l
      have B := loose_of_near (by decide) ha (by omega) (no _ (c.1 _ hv)) (h _ hv)
      have P := p l
      change (rate 13 z _ n).1=0 at P
      rw [rate,if_pos l,if_pos B] at P
      exact absurd (show 4*(3:ℕ)^13=0 from P) (by decide)
    have R := charge F no 13 j ih c s (by decide) ha (by omega) h n (by intro e;omega)
    have H := R.trans (Nat.mul_le_mul_left (3^j) q)
    rw [mul_right_comm,← mul_assoc] at H
    exact Nat.le_of_mul_le_mul_right H (by decide)

#print axioms master
end Fan.Bound.Kraft

namespace Fan.Bound.Kraft

abbrev Cell := Fin 6 × Fin 1257 × Fin 1257

def Band (i : Fin 1257) (A x : ℤ) :=
  i.val*A≤628*(x+A) ∧ 628*(x+A)<(i.val+1:ℤ)*A

def InCell (c : Cell) (v : Vec) :=
  ∃ A x y : ℤ, 0<A ∧ v=panel c.1.val A x y ∧ Band c.2.1 A x ∧ Band c.2.2 A y

lemma band_of_le {x A : ℤ} (ha : 0<A) (hx : |x|≤A) : ∃ i, Band i A x := by
  rw [abs_le] at hx
  let k := 628*(x+A)/A
  have lo : 0≤k := Int.ediv_nonneg (by omega) ha.le
  have hi : k<1257 := (Int.ediv_lt_iff_lt_mul ha).mpr (by omega)
  refine ⟨⟨k.toNat,by omega⟩,?_⟩
  simp only [Band,Int.toNat_of_nonneg lo]
  exact ⟨(Int.le_ediv_iff_mul_le ha).mp le_rfl,
    (Int.ediv_lt_iff_lt_mul ha).mp (show k<k+1 by omega)⟩

lemma same_band {x y A B : ℤ} {i : Fin 1257} (ha : 0<A) (hb : 0<B)
    (u : Band i A x) (v : Band i B y) : 628^2*(B*x-A*y)^2 ≤ (A*B)^2 := by
  have h : -(A*B)≤628*(B*x-A*y) ∧ 628*(B*x-A*y)≤A*B := by
    constructor
    · linarith only [mul_le_mul_of_nonneg_right u.1 hb.le,mul_lt_mul_of_pos_right v.2 ha]
    · linarith only [mul_le_mul_of_nonneg_right v.1 ha.le,mul_lt_mul_of_pos_right u.2 hb]
  rw [← mul_pow]
  nlinarith only [h.1,h.2]

lemma panel_length (i : Fin 6) (A x y : ℤ) :
    N (panel i.val A x y)=A^2+x^2+y^2 := by
  fin_cases i <;> norm_num [panel,N,dot] <;> ring

lemma panel_distance (i : Fin 6) (A B x y r s : ℤ) :
    N (sub (sm B (panel i.val A x y)) (sm A (panel i.val B r s))) =
      (B*x-A*r)^2+(B*y-A*s)^2 := by
  fin_cases i <;> norm_num [panel,N,dot,sub,sm] <;> ring

lemma by_frame {m t : ℤ} {v : Vec} (hv : Fr m t v) : N v=m := by
  rw [← hv.norm]
  simp [N,dot,sq]

lemma inside {c : Cell} {m t : ℤ} {v w : Vec} (a : Fr m t v) (b : Fr m t w)
    (f : InCell c v) (g : InCell c w) : 3*256^2*N (sub v w) ≤ m := by
  obtain ⟨A,x,y,ha,u,r,s⟩ := f
  obtain ⟨B,i,j,hb,z,r',s'⟩ := g
  have hv := by_frame a
  have hw := by_frame b
  have m0 : 0≤ m := by rw [← hv,u,panel_length];positivity
  have mab : A*B≤ m := by
    have l := hv
    have k := hw
    rw [u,panel_length] at l
    rw [z,panel_length] at k
    nlinarith only [l,k,sq_nonneg (A-B),sq_nonneg x,sq_nonneg y,sq_nonneg i,sq_nonneg j]
  have id : N (sub (sm B v) (sm A w))=A*B*N (sub v w)+(B-A)^2*m := by
    calc
      _ = A*B*N (sub v w)+(B-A)*(B*N v-A*N w) := by
        simp only [N,sub,sm,dot];ring
      _ = _ := by rw [hv,hw];ring
  have l : 628^2*N (sub (sm B v) (sm A w)) ≤ 2*(A*B)^2 := by
    rw [u,z,panel_distance]
    linarith only [same_band ha hb r r',same_band ha hb s s']
  rw [id] at l
  have h := mul_pos ha hb
  apply le_of_mul_le_mul_left _ h
  linarith only [l,mul_nonneg (sq_nonneg (B-A)) m0,
    mul_le_mul_of_nonneg_left mab h.le,mul_nonneg h.le m0]

end Fan.Bound.Kraft

namespace Fan.Bound.Kraft
variable {m t : ℤ} {v w : Vec}

lemma force_eq {p : ℤ} (hp : 0 < p) (d : Dvd p (sub v w)) (h : N (sub v w)<p^2) : v=w := by
  obtain ⟨a,b,c⟩ := d
  have test {x : ℤ} (e : p∣x) (k : x*x<p^2) : x=0 := by
    by_contra g
    obtain ⟨y,rfl⟩ := e
    have : 1 ≤ y^2 := by
      have f : y≠0 := fun r => g (by simp [r])
      rcases lt_or_gt_of_ne f with z|z <;> nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg p)]
  simp only [N,dot,sub] at h a b c
  have i := test a (by nlinarith [sq_nonneg (v.y-w.y),sq_nonneg (v.z-w.z)])
  have j := test b (by nlinarith [sq_nonneg (v.x-w.x),sq_nonneg (v.z-w.z)])
  have k := test c (by nlinarith [sq_nonneg (v.x-w.x),sq_nonneg (v.y-w.y)])
  cases v;cases w;simp only [Vec.mk.injEq];exact ⟨sub_eq_zero.mp i,sub_eq_zero.mp j,sub_eq_zero.mp k⟩

lemma dist (F : Flow m t) (hv : Fr m t v) (hw : Fr m t w) (i : ℕ)
    (a : F.Agree i v w) :
    N (sub ((F.f^[i]) v) ((F.f^[i]) w))=N (sub v w) := by
  induction i generalizing v w with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,
      ih (F.full _ hv).1 (F.full _ hw).1 a.2,isometry (F.diff hv hw a.1)]

lemma confined (F : Flow m t) (ht : t%3≠0) {r : ℕ} (hm : m<3*256^2*((3:ℤ)^(r+1))^2)
    {S : Finset Vec} (c : Cluster m t S) : F.Sep (2*r) S := by
  intro x hx y hy a
  have h := c.1 _ hx
  have g := c.1 _ hy
  have cut := F.take a (show r≤2*r by omega)
  apply F.recover r h g cut
  apply force_eq (by positivity) (F.centre ht r h g a)
  rw [dist F h g r cut]
  have := c.2 x hx y hy
  omega

def limit (r : ℕ) := 9480294 * (3^(2*r)*4/2^(2*r))

theorem count (su : Survey) (ht : t%3≠0) (no : AllBad m t)
    {r : ℕ} (hm : m<3*256^2*((3:ℤ)^(r+1))^2)
    (S : Finset Vec) (all : ∀ v ∈ S, Fr m t v) : S.card ≤ limit r := by
  have ex (v : Vec) : ∃ c, v ∈ S → InCell c v := by
    by_cases u : v ∈ S
    · obtain ⟨i,A,x,y,ha,_,hx,hy,f⟩ := rim _ ht (all _ u)
      obtain ⟨a,s⟩ := band_of_le ha hx
      obtain ⟨b,p⟩ := band_of_le ha hy
      exact ⟨⟨i,a,b⟩,fun _ => ⟨A,x,y,ha,f,s,p⟩⟩
    exact ⟨⟨0,0,0⟩,fun h => (u h).elim⟩
  choose f h using ex
  let F := generate m t ht
  let B := 3^(2*r)*4/2^(2*r)
  rw [Finset.card_eq_sum_card_image f S]
  calc
    _ ≤ ∑ _ ∈ S.image f, B := by
      apply Finset.sum_le_sum
      intro l _
      let T := S.filter (fun v => f v=l)
      have hv (v) (a : v ∈ T) := all _ (Finset.mem_filter.mp a).1
      have cell (v) (a : v ∈ T) : InCell l v := by
        obtain ⟨p,rfl⟩ := Finset.mem_filter.mp a
        exact h _ p
      have c : Cluster m t T := ⟨hv,fun x a y b => inside (hv x a) (hv y b) (cell x a) (cell y b)⟩
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      rw [mul_comm]
      exact master F su ht no (2*r) T c (confined F ht hm c)
    _ ≤ limit r := by
      rw [Finset.sum_const,smul_eq_mul]
      apply Nat.mul_le_mul_right
      exact (Finset.card_le_univ _).trans (by simp [Cell])

#print axioms count
end Fan.Bound.Kraft

namespace Fan.Ham
open Real Bound.Kraft

lemma sharp_gain (r : ℕ) (hr : 86≤r) :
    128*12*9480294*4*9*(r+7)*9^r ≤ 4*221*12^r := by
  induction r,hr using Nat.le_induction with
  | base => decide +kernel
  | succ r hr ih =>
    have e : 128*12*9480294*4*9*(r+1+7)*9^r*9 ≤ 128*12*9480294*4*9*(r+7)*9^r*12 := by
      rw [mul_right_comm _ (9^r),mul_right_comm _ (9^r)]
      exact Nat.mul_le_mul_right _ (by omega)
    rw [pow_succ 9,pow_succ 12,← mul_assoc,← mul_assoc]
    exact e.trans (Nat.mul_le_mul_right _ ih)

lemma sharp_limit (r : ℕ) (hr : 86≤r) :
    128*12*limit r*9*(r+7) ≤ 4*221*3^r := by
  apply Nat.le_of_mul_le_mul_right _ (show 0<4^r by positivity)
  unfold limit
  rw [show 3^(2*r)=(9:ℕ)^r by rw [pow_mul]; rfl,show 2^(2*r)=(4:ℕ)^r by rw [pow_mul]; rfl]
  have h := Nat.div_mul_le_self (9^r*4) (4^r)
  calc
    _ = 128*12*9480294*9*(r+7)*(9^r*4/4^r*4^r) := by ring
    _ ≤ 128*12*9480294*9*(r+7)*(9^r*4) := Nat.mul_le_mul_left _ h
    _ = 128*12*9480294*4*9*(r+7)*9^r := by ring
    _ ≤ 4*221*12^r := sharp_gain r hr
    _ = _ := by rw [mul_assoc (4*221),← mul_pow]; rfl

lemma sharp_locate {n : ℕ} (hn : 49152*9^86≤n) :
    ∃ r : ℕ, 86≤r ∧ 49152*9^r≤n ∧ n<49152*9^(r+1) := by
  let r := Nat.log 9 (n/49152)
  have h : n/49152<9^(r+1) := Nat.lt_pow_succ_log_self (by decide) _
  have g : 9^r≤n/49152 := Nat.pow_log_le_self _ (by omega)
  have e : 86≤r := by
    by_contra! b
    have := Nat.pow_le_pow_right (show 0<9 by decide) (show r+1≤86 by omega)
    omega
  exact ⟨r,e,by omega,by omega⟩

lemma sharp_log_lo {n : ℕ} (hn : 49152*9^86≤n) : 60≤log (4*(n:ℝ)) := by
  have n0 : 2^120≤4*n := by omega
  have l := Real.log_le_log (show (0:ℝ)<2^120 by positivity)
    (show (2:ℝ)^120≤4*n by exact_mod_cast n0)
  have b := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
  rw [Real.log_inv] at b
  rw [log_pow] at l
  norm_num at l b
  linarith

lemma sharp_root (ln : log 3 ≤ 9/8) {n r : ℕ} (hr : 86≤r) (lo : 49152*9^r≤n)
    (hi : n<49152*9^(r+1)) :
    128*(12*(limit r:ℝ))*log (4*(n:ℝ)) ≤ √(n:ℝ) := by
  have b : (221:ℝ)*3^r ≤ √(n:ℝ) := by
    have e : ((221:ℝ)*3^r)^2≤(√(n:ℝ))^2 := by
      rw [mul_pow,← pow_mul,mul_comm r 2,pow_mul,Real.sq_sqrt (by positivity)]
      exact_mod_cast (show 221^2*(3^2)^r≤n by norm_num;omega)
    exact le_of_sq_le_sq e (by positivity)
  have t : 128*12*(limit r:ℝ)*9*(r+7)≤4*221*3^r := by exact_mod_cast sharp_limit r hr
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
  refine (mul_le_mul_of_nonneg_left high (by positivity : (0:ℝ)≤128*(12*(limit r:ℝ)))).trans ?_
  linarith only [b,t]

end Fan.Ham

namespace Fan.Ham
open A004432PrimeMass Finset Real Bound.Kraft

theorem sharp_count (ab : Affine) (main : Substantial)
    {n : ℕ} (hn : 49152*9^86≤n) (hfour : ¬4 ∣ n)
    {B : ℝ} (hb : 0≤B)
    (cap : ∀ T : ℝ, 0<T → ∀ S : Finset ℕ, (∀ p ∈ S, Split n p) →
      (∀ p ∈ S, (p:ℝ)≤T) → (S.card:ℝ)≤B*(2+4*T/√(n:ℝ))) :
    √(n:ℝ) < 128*B*log (4*(n:ℝ)) := by
  classical
  apply main (by omega) hfour hb (sharp_log_lo hn)
  intro a b ha hab
  have hI (p : ℕ) : 0 ≤ splitIndicator n p := by unfold splitIndicator;split <;> norm_num
  apply ab (splitIndicator n) hI ha hab
  intro T hT
  have ht := (exp_pos 1).trans_le (ha.trans hT.1)
  let S := (Icc 0 ⌊T⌋₊).filter (Split n)
  have e : (∑ k ∈ Icc 0 ⌊T⌋₊, splitIndicator n k)=(S.card:ℝ) := by
    unfold splitIndicator S
    rw [← Finset.sum_filter]
    simp
  rw [e]
  refine (cap T ht S (fun p h => (mem_filter.mp h).2) ?_).trans ?_
  · intro p h
    have g := (mem_Icc.mp (mem_filter.mp h).1).2
    exact le_trans (Nat.cast_le.mpr g) (Nat.floor_le ht.le)
  · have aux : 0≤ B*T/√(n:ℝ) := by positivity
    simp only [div_eq_mul_inv] at aux ⊢
    linarith only [aux]

theorem sharp_many (ln : log 3≤9/8) (ab : Affine) (main : Substantial) {n : ℕ}
    (hn : 49152*9^86≤n) (hfour : ¬4 ∣ n) (hs : Squarefree (n:ℤ))
    {v : Vec} (hv : N v=n) (gen : ∀ p, Split n p → ∃ w, N w=n ∧ Route v w p)
    {t m k : ℤ} (ht : t%3≠0) (hm : m%3=2)
    (hscale : m=k^2*n) (hk : k=1 ∨ k=2)
    (upper : ∀ r : ℕ, m<3*256^2*((3:ℤ)^(r+1))^2 →
      ∀ X : Finset Vec, (∀ u ∈ X, Fr m t u) → X.card≤limit r) : False := by

  obtain ⟨r,hr,g,h⟩ := sharp_locate hn
  have c : m<3*256^2*((3:ℤ)^(r+1))^2 := by
    have y : (n:ℤ)<49152*9^(r+1) := by exact_mod_cast h
    rw [← pow_mul,mul_comm (r+1),pow_mul]
    rcases hk with rfl|rfl <;> norm_num at hscale ⊢ <;> omega
  apply not_lt_of_ge (sharp_root ln hr g h)
  apply sharp_count ab main hn hfour (by positivity)
  intro T ht' S hS ub
  refine cover_routes hv (by omega) hs ht' ?_ S (fun p hp => ⟨(hS p hp).1,gen p (hS p hp)⟩) ub
  intro W hW
  have B := sphere_cap ht hm hscale (by omega) (upper r c) W hW
  exact_mod_cast B

end Fan.Ham

#print axioms Fan.Ham.sharp_many

namespace Fan.Ham

theorem sharp_normalize {n : ℕ} (hn : n%16=10) {t : ℤ} (ht : Shift t)
    (large : 49152*9^86 ≤ n) :
    ∃ (r : ℕ) (k : ℤ), (k=1 ∨ k=2) ∧ 6*(n:ℤ)-t^2=k^2*r ∧ (r%8=3 ∨ r%8=6) ∧
      49152*9^86 ≤ r := by
  rcases ht with rfl|rfl|rfl
  · exact ⟨6*n-1,1,.inl rfl,by norm_num;omega,by omega,by omega⟩
  · exact ⟨3*(n/2)-1,2,.inr rfl,by norm_num;omega,by omega,by omega⟩
  · exact ⟨3*(n/2)-4,2,.inr rfl,by norm_num;omega,by omega,by omega⟩

theorem sharp_norm (ln : Real.log 3≤9/8) (ab : Affine) (main : Substantial) (three : Three)
    {n : ℕ} (hn : n%16=10) {t : ℤ} (ht : Shift t)
    (large : 49152*9^86 ≤ n)
    (hs : ∀ p : ℕ, p%2=1 → p≠1 → ¬(p:ℤ)^2∣6*(n:ℤ)-t^2)
    (src : ∀ p : ℕ, p.Prime → 2<p → ∀ a : ZMod p, a≠0 →
      ∀ v : Vec, a^2+(N v:ZMod p)=0 → ∃ w, N w=N v ∧ Route v w p)
    (upper : ∀ r : ℕ, (6*(n:ℤ)-t^2)<3*256^2*((3:ℤ)^(r+1))^2 →
      ∀ X : Finset Vec, (∀ u ∈ X, Fr (6*(n:ℤ)-t^2) t u) → X.card≤Bound.Kraft.limit r) :
    False := by
  obtain ⟨r,k,hk,h,hr,hb⟩ := sharp_normalize hn ht large
  have hf : ¬4∣r := by omega
  have sf := no_square h hf hs
  obtain ⟨v,hv⟩ := norm_three three r hr
  have hm : t%3≠0 ∧ (6*(n:ℤ)-t^2)%3=2 := by
    rcases ht with rfl|rfl|rfl <;> norm_num <;> omega
  refine sharp_many ln ab main hb hf sf hv ?_ hm.1 hm.2 h hk upper
  rintro p ⟨hp,ho,a,ha,he⟩
  rw [← hv]
  exact src p hp ho a ha v (by rw [hv];simpa using he)

end Fan.Ham

#print axioms Fan.Ham.sharp_norm

theorem sharpTen {n : ℕ} (hn : n%16=10) {t : ℤ} (ht : Shift t)
    (large : 49152*9^86≤n)
    (hs : ∀ p : ℕ, p%2=1 → p≠1 → ¬(p:ℤ)^2∣6*(n:ℤ)-t^2) :
    Cone n t := by
  by_contra h
  have ht3 : t%3≠0 := by rcases ht with rfl|rfl|rfl <;> decide
  apply Fan.Ham.sharp_norm (by linarith [Real.log_three_lt_d9]) A004432Spacing.affine_weight_bound A004432PrimeMass.substantial
    OMAmo302465R1H1Legendre.legendre_three_squares hn ht large hs
  · intro p hp ho a ha v g
    exact Fan.Ham.split_source A004432Congruence.exists_norm_lift hp ho a ha g
  · intro r hr
    exact Fan.Bound.Kraft.count Fan.Bound.Kraft.surveyed ht3 (Fan.all_bad hn ht h) hr

def Tiny10 := ∀ n : ℕ, n%16=10 → 25000000≤n → n<49152*9^86 → ∀ c : ℕ, Coeff c →
  ¬Wide.Five (6*(n:ℤ)-(required c)^2) →
  ¬Fan.P11.Split (6*(n:ℤ)-(required c)^2) →
  (∀ p : ℕ, p%2=1 → p≠1 → ¬(p:ℤ)^2 ∣ 6*(n:ℤ)-(required c)^2) → Cone n (required c)


theorem partial10 (hg : SmallOddGap) (ho : OtherOdd) (he : Tiny10) : Target ∧ CubeTarget := by
  apply partial9 hg ho
  intro n hn low _ c hc h5 h11 hsq
  rcases lt_or_ge n (49152*9^86) with h|h
  · exact he n hn low h c hc h5 h11 hsq
  · exact sharpTen hn (by unfold required Shift;split_ifs <;> simp) h hsq

theorem even10 {n c : ℕ} (he : n%4=2) (hn : 49152*9^86≤n) (hc : Coeff c) :
    Good n c := by
  have three : Three := OMAmo302465R1H1Legendre.legendre_three_squares
  by_cases h : n%16=10
  · apply (shifted_iff h hc).mpr
    have ht : Shift (required c) := by unfold required Shift;split_ifs <;> simp
    by_contra bad
    apply bad
    refine sharpTen h ht hn ?_
    intro p ho hp e
    exact bad (Fan.square_factor three h ht ho hp e)
  · exact Wide.largeEven three he h hc (by unfold Wide.Large;omega)

theorem even10_cubes {n : ℕ} {c : ℤ} (he : n%4=2) (hn : 49152*9^86≤n)
    (hc : c ∈ ({1,2,4} : Finset ℤ)) :
    ∃ x y z w : ℕ, y ≤ z ∧ n = x^2 + y^2 + z^2 + w^2 ∧
      ∃ m : ℕ, c * (2 * (x:ℤ) + y - z) = (m:ℤ)^3 := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hc
  obtain ⟨x,y,z,w,le,h,g⟩ := even10 he hn (c:=c.toNat) (by unfold Coeff;omega)
  rw [Int.toNat_of_nonneg (by omega : 0≤c)] at g
  refine ⟨x,y,z,w,le,h.symm,?_⟩
  rcases g with g|⟨j,e⟩
  · exact ⟨0,by simpa using g⟩
  · refine ⟨2^j,?_⟩
    rw [e];push_cast;rw [← pow_mul,mul_comm,pow_mul];rfl

#print axioms even10
#print axioms even10_cubes

#print axioms partial10
end PowerEight
