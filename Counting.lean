import Tier65
import Separation
import Eliminate
import Tally
open Finset

namespace PowerEight.Fan.FanPrime
open PowerEight.Fan.Lane.Weave
open PowerEight.Fan.Bound
variable {F : Num.Drum} {p : ℕ} {m t : ℤ} {C : Num.Plan} {n K : ℕ}

noncomputable def price (C : Num.Plan) (K q k : ℕ) : ℝ :=
  C.cost q (min k K) * (5/3:ℝ)^(k-K)

noncomputable def total (C : Num.Plan) (K k : ℕ) (i : ℕ) : ℝ :=
  if C.shelf.has i then price C K (C.shelf.find i) k else 0

lemma total_unfold (C : Num.Plan) (K k i : ℕ) :
    total C K k i=(C.read i (min k K):ℝ)*(5/3:ℝ)^(k-K) := by
  unfold total Num.Plan.read price
  split <;> simp

lemma price_succ {q : ℕ} (a : C.shelf.item q%256≠255)
    (h : C.valid F n K q=true) (k : ℕ) :
    let j := fun d => total C K k (Num.follow F n (C.shelf.item q) d)
    j 0+j 1+j 2 ≤ price C K q (k+1) := by
  simp only [Num.Plan.valid,Bool.or_eq_true,beq_iff_eq,a,false_or,Bool.and_eq_true,
    decide_eq_true_eq] at h
  simp only [total_unfold,price,←add_mul,←Nat.cast_add]
  change (C.total F n q (min k K):ℝ)*(5/3:ℝ)^(k-K) ≤ _
  rcases lt_or_ge k K with t|t
  · rw [min_eq_left t.le,min_eq_left t,show k-K=0 by omega,show k+1-K=0 by omega]
    simp only [pow_zero,mul_one]
    exact_mod_cast (of_decide_eq_true (each h.1.2 t) : C.total F n q k ≤ C.cost q (k+1))
  rw [min_eq_right t,min_eq_right (by omega : K≤k+1),show k+1-K=(k-K)+1 by omega,
    pow_succ',←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have w : (3:ℝ)*C.total F n q K ≤ 5*C.cost q K := by exact_mod_cast h.2
  linarith

lemma price_zero {q : ℕ} (a : C.shelf.item q%256≠255)
    (h : C.valid F n K q=true) : 1 ≤ price C K q 0 := by
  simp only [Num.Plan.valid,Bool.or_eq_true,beq_iff_eq,a,false_or,Bool.and_eq_true,
    decide_eq_true_eq] at h
  simpa [price] using (show (1:ℝ)≤C.cost q 0 by exact_mod_cast h.1.1)

lemma price_sum (k : ℕ) (h : C.bound K ≤ 110000) :
    ∑ q ∈ Finset.range C.shelf.size, price C K q (K+k) ≤ 110000*(5/3:ℝ)^k := by
  have t (j : ℕ) : Nat.rec 0 (fun i (v : ℕ) => v+C.cost i K) j =
      ∑ i∈Finset.range j, C.cost i K := by
    induction j with
    | zero => simp
    | succ n ih => rw [sum_range_succ,← ih]
  unfold Num.Plan.bound at h
  rw [t] at h
  simp only [price,min_eq_right (show K≤K+k by omega),Nat.add_sub_cancel_left,← sum_mul,
    ← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
#print axioms price_succ
#print axioms price_sum

namespace Wheel.Scene
variable (A : (toWheel F).Scene p m t)

noncomputable def letter (x : A.Site) (k : ℕ) := (A.digit (A.shift^[k] x)).val
noncomputable def code (n : ℕ) (x : A.Site) := Num.digits3 n (seg A n x)
noncomputable def sig (n : ℕ) (x : A.Site) := Num.key x.i (code A n x)

lemma letter_lt (x : A.Site) (k : ℕ) : letter A x k < 3 := (A.digit _).isLt

lemma letter_succ (x : A.Site) (k : ℕ) : letter A x (k+1)=letter A (A.shift x) k := by
  simp only [letter,Function.iterate_succ_apply]

lemma code_zero (x : A.Site) : code A 0 x=0 := rfl
lemma code_step (x : A.Site) (n : ℕ) :
    code A (n+1) x=(A.digit x).val+4*code A n (A.shift x) := by
  simp only [code,Num.digits3,seg_digit,seg_shift]

lemma code_eq {x y : A.Site} (g : code A n x=code A n y) :
    ∀ i<n,letter A x i=letter A y i := by
  induction n generalizing x y with
  | zero => intro i a;omega
  | succ n ih =>
    rw [code_step,code_step] at g
    have lx := (A.digit x).isLt
    have ly := (A.digit y).isLt
    rintro (_|i) l
    · change (A.digit x).val=(A.digit y).val
      omega
    rw [letter_succ,letter_succ]
    exact ih (x:=A.shift x) (y:=A.shift y) (by omega) _ (by omega)

lemma code_append (x : A.Site) (n : ℕ) :
    code A (n+1) x=code A n x+4^n*letter A x n := by
  induction n generalizing x with
  | zero => simp [letter,code_step,code_zero]
  | succ n ih =>
    rw [code_step,ih,code_step A x n,letter_succ,pow_succ]
    ring

lemma sig_step (h : 0<n) (small : p<255) (x : A.Site) :
    Num.follow F n (sig A n x) (letter A x n)=sig A n (A.shift x) := by
  cases n with
  | zero => omega
  | succ n =>
    have q := x.label.1
    have i : sig A (n+1) x%256=x.i := by unfold sig Num.key;omega
    have j : sig A (n+1) x/256=code A (n+1) x := by unfold sig Num.key;omega
    have d := (A.digit x).isLt
    have e : code A (n+1) x%4=(A.digit x).val := by rw [code_step];omega
    have t : code A (n+1) x/4=code A n (A.shift x) := by rw [code_step];omega
    rw [Num.follow,i,j,e,t,letter_succ,Nat.add_sub_cancel,← code_append]
    rfl

structure Enclosed (A : (toWheel F).Scene p m t) (C : Num.Plan) (n K : ℕ) : Prop where
  small : p<255
  pos : 0<n
  size : 0<C.shelf.size
  found (x : A.Site) : C.shelf.has (sig A n x)=true
  valid : Num.Slice (C.valid F n K) 0 C.shelf.size
  bd : C.bound K≤110000

theorem enclose {s : Num.Shelf} (a : Found A s n) (sp : p<255)
    (np : 0<n) (z : 0<s.size) (y : 0<C.shelf.size)
    (g : Num.Slice (Num.gate n s C.shelf) 0 s.size)
    (u : Num.Slice (C.valid F n K) 0 C.shelf.size) (v : C.bound K≤110000) :
    Enclosed A C n K := by
  refine ⟨sp,np,y,?_,u,v⟩
  intro x
  have h := g _ (slot_lt A z n x)
  obtain ⟨i,j⟩ := read_slot A sp a x
  have l := x.label.1
  simp only [Num.gate,Nat.zero_add,i,j,Bool.or_eq_true,beq_iff_eq] at h
  exact h.resolve_left (by omega)
#print axioms sig_step
#print axioms enclose

def Sep (S : Finset A.Site) (L : ℕ) :=
  ∀ x ∈ S, ∀ y ∈ S, (∀ i<L, A.letter x i=A.letter y i) → x.v=y.v

lemma decode {x y : A.Site} (sp : p<255) (e : sig A n x=sig A n y) :
    x.i=y.i ∧ code A n x=code A n y := by
  have l := x.label.1
  have r := y.label.1
  unfold sig Num.key at e
  omega

lemma descend [DecidableEq A.Site] {S : Finset A.Site} {k b : ℕ}
    (sp : p<255) (np : 0<n) (h : Sep A S (n+(k+1))) (fixed : ∀ x∈S, sig A n x=b)
    (R : Finset A.Site) (rs : R ⊆ S) :
    Sep A (R.image A.shift) (n+k) := by
  intro x hx y hy e
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  apply A.next_eq
  apply h u (rs hu) v (rs hv)
  rintro (_|i) l
  · exact A.code_eq (A.decode sp ((fixed u (rs hu)).trans (fixed v (rs hv)).symm)).2 _ np
  rw [letter_succ,letter_succ]
  exact e _ (by omega)

lemma valid_here (enc : Enclosed A C n K) (x : A.Site) :
    let q := C.shelf.find (sig A n x)
    C.shelf.item q = sig A n x ∧ C.shelf.item q%256≠255 ∧
    C.valid F n K q=true := by
  have eq : C.shelf.item (C.shelf.find (sig A n x))=sig A n x := eq_of_beq (enc.found x)
  refine ⟨eq,?_,?_⟩
  · rw [eq]
    have sp := enc.small
    have l := x.label.1
    unfold sig Num.key
    omega
  simpa only [Nat.zero_add] using enc.valid (C.shelf.find (sig A n x)) (Nat.mod_lt _ enc.size)

lemma price_card (enc : Enclosed A C n K) (S : Finset A.Site) (k b : ℕ)
    (fixed : ∀ x∈S,sig A n x=b) (s : Sep A S (n+k)) :
    (S.card:ℝ) ≤ total C K k b := by
  classical
  induction k generalizing S b with
  | zero =>
    rcases S.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · simp only [card_empty,Nat.cast_zero,total_unfold];positivity
    have one : S.card≤1 := by
      apply card_le_one.mpr
      intro y hy z hz
      obtain ⟨i,c⟩ := A.decode enc.small ((fixed y hy).trans (fixed z hz).symm)
      exact Site.eq (s y hy z hz (A.code_eq c)) i
    rw [← fixed x hx,total,if_pos (enc.found x)]
    have a := A.valid_here enc x
    exact (show (S.card:ℝ)≤1 by exact_mod_cast one).trans (price_zero a.2.1 a.2.2)
  | succ k ih =>
    rcases S.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · simp only [card_empty,Nat.cast_zero,total_unfold];positivity
    let d := fun y : A.Site => letter A y n
    have inj : Set.MapsTo d (S:Set A.Site) (range 3:Finset ℕ) :=
      fun y _ => mem_range.mpr (A.letter_lt y n)
    rw [card_eq_sum_card_fiberwise inj,Nat.cast_sum]
    refine le_trans (b:=∑ j∈range 3,total C K k (Num.follow F n b j)) ?_ ?_
    · apply sum_le_sum
      intro j _
      rw [← card_image_of_injective _ A.inj]
      apply ih
      · intro y hy
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
        obtain ⟨hz,jz⟩ := mem_filter.mp hz
        rw [← fixed z hz,← jz]
        exact (A.sig_step enc.pos enc.small z).symm
      exact A.descend enc.small enc.pos s fixed _ (filter_subset _ _)
    have a := A.valid_here enc x
    have h := price_succ a.2.1 a.2.2 k
    rw [← fixed x hx,total,if_pos (enc.found x)]
    simpa only [sum_range_succ,sum_range_zero,zero_add,a.1] using h
#print axioms price_card

theorem card_sites (enc : Enclosed A C n K) (S : Finset A.Site) (k : ℕ)
    (s : Sep A S (n+(K+k))) :
    (S.card:ℝ) ≤ 110000*(5/3:ℝ)^k := by
  classical
  let f := fun x : A.Site => C.shelf.find (sig A n x)
  have sub : Set.MapsTo f (S:Set A.Site) (range C.shelf.size:Finset ℕ) :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ enc.size)
  rw [card_eq_sum_card_fiberwise sub,Nat.cast_sum]
  refine le_trans ?_ (price_sum k enc.bd)
  apply sum_le_sum
  intro q _
  let R := {x ∈ S | f x=q}
  have fixed (x) (hx : x∈R) : sig A n x=C.shelf.item q := by
    rw [←(mem_filter.mp hx).2]
    exact (A.valid_here enc x).1.symm
  have j : Sep A R (n+(K+k)) :=
    fun x hx y hy => s x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
  change (R.card:ℝ) ≤ _
  rcases R.eq_empty_or_nonempty with e|⟨x,hx⟩
  · rw [e,card_empty,Nat.cast_zero];unfold price;positivity
  have r := A.price_card enc R (K+k) _ fixed j
  rw [← fixed x hx,total,if_pos (enc.found x)] at r
  exact (mem_filter.mp hx).2 ▸ r

open Mirror

lemma itinerary {P : Walk m t} {x : A.Site} (eq : P.x 0=x.v) (k : ℕ) :
    (P.d k).val=A.letter x k := by
  have next (j : ℕ) (h : P.x j=(A.shift^[j] x).v) :
      P.d j=A.digit (A.shift^[j] x) ∧ P.x (↑j+1)=(A.shift (A.shift^[j] x)).v := by
    apply right_unique A.ht (P.fr _) (P.fr _) (A.shift _).fr (P.move _)
    rw [h];exact A.goes _
  apply congrArg Fin.val
  refine (next k ?_).1
  induction k with
  | zero => simpa using eq
  | succ k ih =>
    rw [Nat.cast_succ,Function.iterate_succ_apply']
    exact (next k ih).2

theorem separate (S : Finset A.Site) {k : ℕ} (dim : 4*m<18*3^k) :
    Sep A S k := by
  intro x _ y _ same
  obtain ⟨P,px⟩ := exists_walk A.ht x.fr
  obtain ⟨Q,qy⟩ := exists_walk A.ht y.fr
  have g : P.Same Q 0 k := by
    intro i h l
    apply Fin.ext
    rw [← Int.toNat_of_nonneg h,A.itinerary px,A.itinerary qy]
    exact same _ (by omega)
  rw [← px,← qy]
  by_contra e
  have d : Dry m 1 := by intro p _ a b;omega
  have eq := Walk.separation d A.ht g le_rfl (by omega) e
  have c : 2≤Walk.cost m := by unfold Walk.cost;split <;> decide
  have u : 18*3^k ≤ N (P.diff Q 0) := by
    have i : 18*(3:ℤ)^k ≤ 3^(k+2)*Walk.cost m := by
      rw [pow_add]
      nlinarith [show (0:ℤ)<3^k by positivity]
    simp only [sub_zero,Int.toNat_natCast,Nat.cast_one,mul_one] at eq
    rcases eq with a|⟨w,_,a⟩
    · exact i.trans a
    exact i.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by decide : (1:ℤ)≤3)
      (Nat.le_add_right _ _)) (Walk.cost_pos m).le).trans a)
  have z := (P.fr 0).norm
  have w := (Q.fr 0).norm
  simp only [Walk.diff,sub,N,dot] at u
  nlinarith [sq_nonneg ((P.x 0).x+(Q.x 0).x),sq_nonneg ((P.x 0).y+(Q.x 0).y),
    sq_nonneg ((P.x 0).z+(Q.x 0).z)]
#print axioms card_sites
#print axioms separate

end Wheel.Scene
open Real
variable {D r : ℕ}

lemma locate (h : 250000000000000 ≤ D) :
    ∃ k : ℕ, 250000000000000*3^k ≤ D ∧ D<250000000000000*3^(k+1) := by
  let r := Nat.log 3 (D/250000000000000)
  have hi : D/250000000000000 < 3^(r+1) := Nat.lt_pow_succ_log_self (by decide) _
  have lo : 3^r ≤ D/250000000000000 := Nat.pow_log_le_self _ (by omega)
  exact ⟨r,by omega,by omega⟩

lemma log_ge (h : 250000000000000 ≤ D) : 33 ≤ log ((4*D:ℕ):ℝ) := by
  have e := Real.log_le_log (show (0:ℝ)<2^49 by positivity)
    (show (2:ℝ)^49≤↑(4*D:ℕ) by exact_mod_cast (show 2^49≤4*D by omega))
  rw [log_pow] at e
  push_cast at e ⊢
  linarith [Real.log_two_gt_d9]

lemma log_up (pos : 0<D) (h : D<250000000000000*3^(r+1)) :
    log ((4*D:ℕ):ℝ) ≤ 35.8+1.1*r := by
  have c : 4*D ≤ 2^50*3^(r+1) := by omega
  have e := Real.log_le_log (show (0:ℝ)<↑(4*D:ℕ) by positivity)
    (show ((4*D:ℕ):ℝ) ≤ 2^50*3^(r+1) by exact_mod_cast c)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at e
  have v := mul_le_mul_of_nonneg_left Real.log_three_lt_d9.le (show (0:ℝ)≤↑(r+1:ℕ) by positivity)
  push_cast at e v ⊢
  linarith [Real.log_two_lt_d9]

lemma growth (r : ℕ) :
    4*(110000*(5/3:ℝ)^r)*(35.8+1.1*r) ≤ 15800000*(1.73:ℝ)^r := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    push_cast
    rw [pow_succ,pow_succ,← mul_assoc 15800000]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ)≤1.73))
    nlinarith only [show (0:ℝ)≤(5/3:ℝ)^r by positivity,
      show (0:ℝ)≤r*(5/3:ℝ)^r by positivity]

lemma limit (lo : 250000000000000*3^r ≤ D) (hi : D<250000000000000*3^(r+1)) :
    4*(110000*(5/3:ℝ)^r)*log ((4*D:ℕ):ℝ) ≤ √(D:ℝ) := by
  have d : 0<D := lt_of_lt_of_le (by positivity) lo
  refine (mul_le_mul_of_nonneg_left (log_up d hi) (by positivity)).trans ((growth r).trans ?_)
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (by positivity),mul_pow,←pow_mul,mul_comm r 2,pow_mul]
  refine le_trans ?_ (show (250000000000000:ℝ)*3^r≤D by exact_mod_cast lo)
  exact mul_le_mul (by norm_num) (pow_le_pow_left₀ (by positivity) (by norm_num) _) (by positivity) (by norm_num)
#print axioms limit

namespace Wheel.Scene
variable (A : (toWheel F).Scene p (D:ℤ) t)

theorem cap (enc : Enclosed A C n K) (lk : n+K=30)
    (h : D<250000000000000*3^(r+1)) [Fintype A.Site] :
    (Fintype.card A.Site : ℝ) ≤ 110000*(5/3:ℝ)^r := by
  rw [← card_univ]
  apply A.card_sites enc
  apply A.separate
  rw [← add_assoc,lk,pow_add]
  rw [pow_succ] at h
  have i : (D:ℤ) < 250000000000000*(3^r*3:ℤ) := by exact_mod_cast h
  norm_num;omega

theorem many (A : (toWheel F).Scene p (D:ℤ) t) [Fintype A.Site]
    (X : Finset Vec) (h : ∀ v ∈ X,Fr (D:ℤ) t v) :
    X.card ≤ Fintype.card A.Site := by
  classical
  have sub : X ⊆ (univ.image (@Site.v _ _ _ _ A)) := by
    intro v hv
    obtain ⟨x,e⟩ := A.covers (h v hv)
    exact mem_image.mpr ⟨x,mem_univ _,e⟩
  exact (card_le_card sub).trans (card_image_le.trans (card_univ.le))

theorem bounded (enc : Enclosed A C n K) (lk : n+K=30)
    (sf : Squarefree (D:ℤ)) (hm : D%3=2)
    (hr : D%8=3 ∨ D%8=6) : D<250000000000000 := by
  classical
  by_contra! hd
  let _ := Fintype.ofFinite A.Site
  obtain ⟨r,lo,hi⟩ := locate hd
  obtain ⟨v,hv⟩ := Ham.norm_three OMAmo302465R1H1Legendre.legendre_three_squares D hr
  have l := log_ge hd
  have b := Ham.Rows.abundant A004432Congruence.exists_norm_lift hv (by omega) sf hm hr
    A.ht (m:=(D:ℤ)) (by omega) (k:=1) (by simp) (by decide) A.many (by linarith)
  have u := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (A.cap enc lk hi)
    (by norm_num : (0:ℝ)≤4)) (by linarith : 0≤log ((4*D:ℕ):ℝ))
  exact (not_lt_of_ge (u.trans (limit lo hi))) b
#print axioms bounded

end Wheel.Scene

structure Case (D : ℕ) (t : ℤ) : Prop where
  big : 1000000 < D
  sf : Squarefree (D:ℤ)
  hm : D%3=2
  hr : D%8=3 ∨ D%8=6
  ht : t%3≠0
  bad : AllBad (D:ℤ) t

def AtPrime (p : ℕ) (b : Bool) :=
  ∀ {D : ℕ} {t : ℤ}, Case D t → ∀ k : ZMod p, k^2 + (D:ZMod p)=0 →
    D<250000000000000 ∧ (b=true → k=0)

theorem rule {b : Bool} (ok : (toWheel F).Sound p)
    (h : ∀ {D : ℕ} {t : ℤ} (A : (toWheel F).Scene p D t), Case D t →
      D<250000000000000 ∧ (b=true → A.k=0)) : AtPrime p b := by
  intro D t C k hk
  exact h ⟨ok,C.ht,C.bad,k,by simpa using hk⟩ C

namespace Wheel.Scene
variable (A : (toWheel F).Scene p (D:ℤ) t)

theorem by_tally (c : Case D t) {s : Num.Shelf} (a : Found A s n) (sp : p<255)
    (np : 0<n) (z : 0<s.size) (y : 0<C.shelf.size)
    (g : Num.Slice (Num.gate n s C.shelf) 0 s.size)
    (u : Num.Slice (C.valid F n K) 0 C.shelf.size) (v : C.bound K≤110000)
    (lk : n+K=30) : D<250000000000000 :=
  A.bounded (A.enclose a sp np z y g u v) lk c.sf c.hm c.hr

theorem by_guard (c : Case D t) {s : Num.Shelf} {G : Num.Guard} {b : Bool}
    (a : Found A s n) (sp : p<255) (z : 0<s.size)
    (e : Num.Slice (Num.guardTest F n s b G) 0 s.size) (sk : b=true → A.k≠0) :
    False := by
  obtain ⟨v,hv⟩ := Ham.norm_three OMAmo302465R1H1Legendre.legendre_three_squares D c.hr
  have hm := c.hm
  obtain ⟨w,fw,_⟩ := Ham.transform A.ht (by omega) hv
  obtain ⟨x,_⟩ := A.covers fw
  exact (A.test_guard sp a z sk e).squeeze c.sf (by exact_mod_cast c.big) x

end Wheel.Scene
#print axioms rule
#print axioms Wheel.Scene.by_tally
#print axioms Wheel.Scene.by_guard
end PowerEight.Fan.FanPrime
