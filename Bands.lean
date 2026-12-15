import Spin
open Finset
namespace PowerEight.Fan.Ham
namespace Rows


variable {ι : Type*} {S : Finset ι} {D r : ℕ} {P : ι → ℕ} {X Y : ι → ℤ}

/-- Coordinates relative to one quaternion of prime norm r. -/
structure Chart (S : Finset ι) (D r : ℕ) (P : ι → ℕ) (X Y : ι → ℤ) : Prop where
  prime : r.Prime
  large : 3<r
  res : D%3=2
  eqn : ∀ i∈S, X i ^ 2 + D * Y i ^ 2 = (r:ℤ) * P i
  primes : ∀ i∈S, (P i).Prime ∧ 3<P i
  unique : ∀ i∈S, ∀ j∈S, X i=X j → Y i=Y j → i=j
  stride : ∀ i∈S, ∀ j∈S, Y i=Y j → (r:ℤ) ∣ X i-X j

lemma coordinates {w v : Vec} (hv : N v=D) (hd : 0<D) (hs : Squarefree (D:ℤ))
    (hm : D%3=2) {A : ι → Q} (inj : Set.InjOn A S)
    (pv : ∀ i∈S, (P i).Prime ∧ 3<P i ∧ mag (A i) = P i ∧ spin (A i) v w)
    {b : ι} (hb : b∈S) :
    ∃ X Y, Chart S D (P b) P X Y := by
  have hD : (0:ℤ)<D := by omega
  have h (i : ι) : ∃ x y : ℤ, i∈S → mul (bar (A b)) (A i)=line v x y := by
    by_cases l : i∈S
    · obtain ⟨x,y,e⟩ := centre hv hD hs (together (back (pv _ hb).2.2.2) (pv _ l).2.2.2)
      exact ⟨x,y,fun _ => e⟩
    · exact ⟨0,0,fun g => (l g).elim⟩
  choose x y hh using h
  have hp := (pv _ hb).1
  have hr := (pv _ hb).2.2.1
  refine ⟨x,y,hp,(pv _ hb).2.1,hm,?_,fun i hi => ⟨(pv _ hi).1,(pv _ hi).2.1⟩,?_,?_⟩
  · intro i hi
    have g := factor (A b) (A i)
    rw [hh i hi,mag_line hv,hr,(pv i hi).2.2.1] at g
    exact g
  · intro i hi j hj e f
    have hq : mul (bar (A b)) (A i)=mul (bar (A b)) (A j) := by
      rw [hh i hi,hh j hj,e,f]
    have e1 := congrArg bar hq
    rw [rev,rev] at e1
    have hmag : 0 < mag (bar (bar (A b))) := by
      simp only [bar,mag,neg_neg]
      unfold mag at hr
      rw [hr]
      exact_mod_cast hp.pos
    have e2 := cancel_spin _ _ _ hmag e1
    apply inj hi hj
    have e3 := congrArg bar e2
    simpa only [bar,neg_neg] using e3
  · intro i hi j hj eq
    let subQ : Q := ⟨(A i).r-(A j).r,(A i).x-(A j).x,(A i).y-(A j).y,(A i).z-(A j).z⟩
    have eq2 : mul (bar (A b)) subQ=line v (x i-x j) 0 := by
      have q := hh i hi
      rw [eq] at q
      have g := hh j hj
      simp only [mul,line,Q.mk.injEq] at g q ⊢
      unfold subQ
      refine ⟨?_,?_,?_,?_⟩ <;> linarith
    have f := factor (A b) subQ
    rw [eq2,mag_line hv,hr] at f
    have hpr : Prime (P b:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    exact hpr.dvd_of_dvd_pow (show (P b:ℤ) ∣ (x i-x j)^2 from ⟨mag subQ,by simpa using f⟩)

lemma Chart.at_zero (c : Chart S D r P X Y) :
    (S.filter (fun i => Y i=0)).card ≤ 2 := by
  let U := S.filter (fun i => Y i=0)
  have bound : U.image X ⊆ ({(r:ℤ), -(r:ℤ)} : Finset ℤ) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,e⟩ := mem_filter.mp hi
    have g := c.eqn i hi
    rw [e,zero_pow (by decide : 2≠0),mul_zero,add_zero] at g
    have a : r=P i := by
      by_contra h
      exact prime_gap c.prime (c.primes _ hi).1 h g
    rw [← a,← sq] at g
    simpa using sq_eq_sq_iff_eq_or_eq_neg.mp g
  have inj : Set.InjOn X U := by
    intro i hi j hj e
    obtain ⟨hi,a⟩ := mem_filter.mp hi
    obtain ⟨hj,b⟩ := mem_filter.mp hj
    exact c.unique i hi j hj e (a.trans b.symm)
  change U.card ≤ 2
  rw [← card_image_of_injOn inj]
  apply (card_le_card bound).trans
  exact (card_insert_le _ _).trans (by simp)

lemma odd_large {p : ℕ} (hp : p.Prime) (h : 3<p) : (p:ℤ)%2=1 ∧ ¬(3:ℤ)∣p := by
  have h2 := hp.eq_two_or_odd
  have h3 : ¬3∣p := fun u => (show 3≠p by omega)
    ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp u)
  omega

lemma Chart.res3 (c : Chart S D r P X Y) (i : ι) (hi : i∈S) :
    (X i % 3=0 ↔ Y i %3 ≠ 0) := by
  have e : ¬(3:ℤ) ∣ (r:ℤ) * P i := by
    rw [(by decide : Prime (3:ℤ)).dvd_mul]
    exact not_or.mpr ⟨(odd_large c.prime c.large).2,
      (odd_large (c.primes _ hi).1 (c.primes _ hi).2).2⟩
  rw [← c.eqn _ hi, Int.dvd_iff_emod_eq_zero,Int.add_emod,Int.mul_emod,
    show (D:ℤ)%3=2 by have := c.res;omega] at e
  have := sq_three (X i)
  have := sq_three (Y i)
  omega

lemma Chart.res2 (c : Chart S D r P X Y) (i : ι) (hi : i∈S) :
    (X i)%2+(D:ℤ)*Y i^2 ≡ 1 [ZMOD 2] := by
  have e := congrArg (fun x : ℤ => x%2) (c.eqn i hi)
  have u := sq_four (X i)
  have h : ((r:ℤ)*P i)%2=1 := by
    rw [Int.mul_emod,(odd_large c.prime c.large).1,
      (odd_large (c.primes _ hi).1 (c.primes _ hi).2).1]
    decide
  unfold Int.ModEq;omega

lemma Chart.sep (c : Chart S D r P X Y)
    (i : ι) (hi : i∈S) (j : ι) (hj : j∈S) (hij : i≠j)
    (e : Y i=Y j) (z : X i%3=X j%3) : 6*(r:ℤ) ≤ |X i-X j| := by
  have ne : X i-X j≠0 := fun h => hij (c.unique i hi j hj (sub_eq_zero.mp h) e)
  have h1 := c.res2 i hi
  have h2 := c.res2 j hj
  rw [e] at h1
  unfold Int.ModEq at h1 h2
  have h6 : (6:ℤ) ∣ X i-X j := by omega
  have hpr : Prime (r:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using c.prime)
  have hnr : ¬(r:ℤ)∣6 := by
    have l := c.large
    have k := (odd_large c.prime c.large).1
    intro h
    have g := Int.le_of_dvd (by decide : (0:ℤ)<6) h
    have u : (r:ℤ)=5 := by omega
    rw [u] at h
    omega
  have d : 6*(r:ℤ) ∣ X i-X j := by
    have u := c.stride i hi j hj e
    obtain ⟨k,hk⟩ := h6
    rw [hk] at u ⊢
    exact mul_dvd_mul (dvd_refl _) ((hpr.dvd_mul.mp u).resolve_left hnr)
  exact Int.le_of_dvd (abs_pos.mpr ne) (by rcases abs_choice (X i-X j) with g|g <;> rw [g]; exact d; exact dvd_neg.mpr d)

open Real
lemma count_line {S : Finset ι} (f : ι → ℝ) (B : ℝ)
    (h : ∀ i ∈ S, |f i|≤B) (sep : ∀ i ∈ S, ∀ j ∈ S, i≠j → 1≤|f i-f j|)
    (hb : 0≤B) : (S.card:ℝ) ≤ 1+2*B := by
  let code := fun i => ⌊f i+B⌋₊
  have nonneg (i : ι) (hi : i ∈ S) : 0≤f i+B := by
    linarith [(abs_le.mp (h i hi)).1]
  have c : S.card ≤ (Finset.range (⌊2*B⌋₊+1)).card := by
    apply Finset.card_le_card_of_injOn code
    · intro i hi
      apply Finset.mem_range.mpr
      exact Nat.lt_succ_of_le (Nat.floor_mono (by linarith [(abs_le.mp (h i hi)).2]))
    · intro i hi j hj e
      by_contra n
      have u := sep i hi j hj n
      have a := Nat.floor_le (nonneg i hi)
      have b := Nat.floor_le (nonneg j hj)
      have x := Nat.lt_floor_add_one (f i+B)
      have y := Nat.lt_floor_add_one (f j+B)
      unfold code at e
      rw [e] at a x
      apply (not_lt_of_ge u)
      rw [abs_lt];constructor <;> linarith
  rw [Finset.card_range] at c
  have e : (S.card:ℝ) ≤ (⌊2*B⌋₊:ℝ)+1 := by exact_mod_cast c
  linarith [Nat.floor_le (show 0≤2*B by positivity)]


noncomputable def row (r : ℕ) (U d z : ℝ) := 1 + √(U^2-(d*z)^2)/(3*r)

lemma Chart.single (c : Chart S D r P X Y) {T : ℝ}
    (ub : ∀ i∈S, (P i:ℝ) ≤ T) (U d : ℝ)
    (hu : U^2=r*T) (hd : d^2=D) (y : ℤ) :
    ((S.filter (fun i => Y i=y)).card : ℝ) ≤
    row r U d y + if (3:ℤ)∣y then row r U d y else 0 := by
  let H := S.filter (fun i => Y i=y)
  let f := fun i => X i % 3
  have rp : (0:ℝ)<r := by exact_mod_cast c.prime.pos
  have b : (H.card:ℝ) ≤ (H.image f).card * row r U d y := by
    apply weight_fibres
    intro k _
    let V := √(U^2-(d*y)^2)
    have aux := (show 1+2*(V/(6*r))=row r U d y by
      unfold row V
      ring)
    rw [← aux]
    apply count_line (fun i => X i/(6*(r:ℝ)))
    · intro i hi
      obtain ⟨hi,_⟩ := mem_filter.mp hi
      obtain ⟨hi,hy⟩ := mem_filter.mp hi
      have e : (X i:ℝ)^2 + D * (y:ℝ)^2 = (r:ℝ) * P i := by
        have eq := c.eqn i hi
        rw [hy] at eq
        exact_mod_cast eq
      rw [abs_div,abs_of_pos (show 0<6*(r:ℝ) by positivity)]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Real.le_sqrt_of_sq_le
      rw [sq_abs,hu,mul_pow,hd]
      linarith [mul_le_mul_of_nonneg_left (ub i hi) rp.le]
    · intro i hi j hj n
      obtain ⟨h1,e1⟩ := mem_filter.mp hi
      obtain ⟨h2,e2⟩ := mem_filter.mp hj
      obtain ⟨hi,y1⟩ := mem_filter.mp h1
      obtain ⟨hj,y2⟩ := mem_filter.mp h2
      have l := c.sep i hi j hj n (y1.trans y2.symm) (e1.trans e2.symm)
      rw [← sub_div,abs_div,abs_of_pos (show 0<6*(r:ℝ) by positivity),
        one_le_div (by positivity)]
      exact_mod_cast l
    · unfold V; positivity
  have h0 : 0 ≤ row r U d y := by unfold row;positivity
  by_cases m : (3:ℤ)∣y
  · have u : H.image f ⊆ ({1,2} : Finset ℤ) := by
      intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      obtain ⟨hi,e⟩ := mem_filter.mp hi
      simp only [mem_insert,mem_singleton,f]
      have t := c.res3 _ hi
      rw [e] at t
      omega
    have us : ((H.image f).card:ℝ) ≤ 2 := by
      exact_mod_cast (card_le_card u).trans (by decide : ({1,2}:Finset ℤ).card ≤ 2)
    rw [if_pos m,← two_mul]
    exact b.trans (mul_le_mul_of_nonneg_right us h0)
  · have u : H.image f ⊆ ({0} : Finset ℤ) := by
      intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      obtain ⟨hi,e⟩ := mem_filter.mp hi
      exact mem_singleton.mpr ((c.res3 _ hi).mpr (by rw [e];omega))
    have us : ((H.image f).card:ℝ) ≤ 1 := by
      exact_mod_cast (card_le_card u).trans (by decide : ({0}:Finset ℤ).card ≤ 1)
    rw [if_neg m,add_zero]
    exact b.trans (mul_le_of_le_one_left h0 us)

/-- A circumscribed quadratic gives 49/60 in place of the area π/4. -/
lemma arc_telescope {U d : ℝ} (_u : 0<U) (h : 0<d) (a : ℕ) (ha : d*a ≤ U) :
    120*d*U * (∑ j ∈ range a, √(U^2-(d*(j+1:ℝ))^2)) ≤
      123*(d*a)*U^2 - 25*(d*a)^3 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ,mul_add]
    push_cast at ha ⊢
    have h1 : d*a ≤ U := by linarith
    refine (add_le_add (ih h1) (le_refl _)).trans ?_
    let z := d*(a+1:ℝ)
    have zl : 0≤z := by unfold z;positivity
    have hh : 0 ≤ U^2-z^2 := by
      exact sub_nonneg.mpr (pow_le_pow_left₀ zl ha 2)
    have v : 120*U*√(U^2-z^2) ≤ 123*U^2-75*z^2 := by
      nlinarith [Real.sq_sqrt hh,sq_nonneg (5*√(U^2-z^2)-4*U)]
    have b : 0 ≤ d^3*a := by positivity
    have k := mul_le_mul_of_nonneg_left v h.le
    unfold z at k
    linarith only [k,b,show (0:ℝ)≤d^3 by positivity]

lemma arc_sum {U d : ℝ} (u : 0<U) (h : 0<d) (a : ℕ) (ha : d*a ≤ U) :
    (∑ j ∈ range a, √(U^2-(d*(j+1:ℝ))^2)) ≤ 49*U^2/(60*d) := by
  have b := arc_telescope u h a ha
  have p : 123*(d*a)*U^2-25*(d*a)^3 ≤ 98*U^3 := by
    have x : 0 ≤ d*a := by positivity
    have e := sub_nonneg.mpr ha
    have w : 0 ≤ 98*U^2-25*(d*a)*U-25*(d*a)^2 := by
      nlinarith [mul_le_mul_of_nonneg_right ha u.le]
    linarith only [mul_nonneg e w]
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0<2*U by positivity)
  linarith only [b,p]

lemma rows_sum (r : ℕ) {U d : ℝ} (u : 0<U) (h : 0<d) (a : ℕ) (ha : d*a ≤ U) :
    (∑ j ∈ range a, row r U d (j+1:ℝ)) ≤ U/d + 49*U^2/(180*r*d) := by
  simp only [row,Finset.sum_add_distrib,Finset.sum_const,card_range,nsmul_eq_mul,mul_one,
    ← Finset.sum_div]
  apply add_le_add ((le_div_iff₀ h).mpr (by linarith))
  refine (div_le_div_of_nonneg_right (arc_sum u h a ha) (show 0≤3*(r:ℝ) by positivity)).trans ?_
  rw [div_div]
  exact le_of_eq (by ring)

lemma triple_sum (r : ℕ) (U d : ℝ) (a : ℕ) :
    (∑ j ∈ range a, if (3:ℤ) ∣ (j:ℤ)+1 then row r U d (j+1:ℝ) else 0) =
      ∑ j ∈ range (a/3), row r U (3*d) (j+1:ℝ) := by
  rw [← sum_filter]
  refine sum_bij' (fun j _ => j/3) (fun j _ => 3*j+2) ?_ ?_ ?_ ?_ ?_
  · simp only [mem_filter,mem_range];intros;omega
  · simp only [mem_filter,mem_range];intros;omega
  · simp only [mem_filter,mem_range];intros;omega
  · simp only [mem_range];intros;omega
  · intro j h
    simp only [mem_filter,mem_range] at h
    have e : (j:ℝ)+1=3*((↑(j/3):ℝ)+1) := by exact_mod_cast (show j+1=3*(j/3+1) by omega)
    rw [e]
    simp only [row]
    ring_nf

lemma Chart.both (c : Chart S D r P X Y) {T : ℝ}
    (ub : ∀ i∈S, (P i:ℝ) ≤ T) (U d : ℝ)
    (hu : U^2=r*T) (hd : d^2=D) (j : ℕ) :
    (((S.filter (fun i => Y i≠0)).filter (fun i => (Y i).natAbs-1=j)).card : ℝ) ≤
      2*(row r U d (j+1:ℝ) + if (3:ℤ)∣(j:ℤ)+1 then row r U d (j+1:ℝ) else 0) := by
  classical
  let a := (j:ℤ)+1
  have sub : ((S.filter (fun i => Y i≠0)).filter (fun i => (Y i).natAbs-1=j)) ⊆
      S.filter (fun i => Y i=a) ∪ S.filter (fun i => Y i= -a) := by
    intro i hi
    simp only [mem_filter,mem_union,a] at hi ⊢
    obtain ⟨⟨hi,e⟩,b⟩ := hi
    rcases (show Y i=(j:ℤ)+1 ∨ Y i= -((j:ℤ)+1) by omega) with k|k
    · exact .inl ⟨hi,k⟩
    · exact .inr ⟨hi,k⟩
  have e := card_le_card sub |>.trans (card_union_le _ _)
  have z := c.single ub U d hu hd a
  have w := c.single ub U d hu hd (-a)
  have neg : row r U d (-((a:ℤ):ℝ))=row r U d (a:ℝ) := by simp [row]
  simp only [Int.cast_neg,neg,dvd_neg] at w
  unfold a at z w
  push_cast at z w
  rw [two_mul]
  apply le_trans _ (add_le_add z w)
  exact_mod_cast e

theorem Chart.total (c : Chart S D r P X Y) {T : ℝ} (hT : 0<T)
    (ub : ∀ i∈S, (P i:ℝ) ≤ T) (hD : 0<D) :
    (S.card:ℝ) ≤ 2 + 2*(4/3 * √(r*T)/√D + 49/135*T/√D) := by
  let U := √(r*T)
  let d := √(D:ℝ)
  have rp : 0<r := c.prime.pos
  have u : 0 < U := by unfold U;positivity
  have h : 0 < d := by unfold d;positivity
  have hu : U^2=r*T := Real.sq_sqrt (by positivity)
  have hd : d^2=D := Real.sq_sqrt (by positivity)
  let a := ⌊U/d⌋₊
  have ha : d*a ≤ U := by rw [mul_comm]; exact (le_div_iff₀ h).mp (Nat.floor_le (by positivity))
  let G := S.filter (fun i => Y i≠0)
  have g : Set.MapsTo (fun i => (Y i).natAbs-1) (G:Set ι) (range a : Set ℕ) := by
    intro i hi
    obtain ⟨hi,b⟩ := mem_filter.mp hi
    have e : (X i:ℝ)^2 + D*(Y i:ℝ)^2=(r:ℝ)*P i := by exact_mod_cast c.eqn i hi
    have k : (↑(Y i).natAbs:ℝ) ≤ U/d := by
      rw [le_div_iff₀ h]
      apply le_of_sq_le_sq _ u.le
      have j : ((Y i).natAbs:ℝ) = |(Y i:ℝ)| := by rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
      rw [mul_pow,hd,hu,j,sq_abs]
      linarith [sq_nonneg (X i:ℝ),mul_le_mul_of_nonneg_left (ub i hi) (show (0:ℝ)≤r by positivity)]
    have f : (Y i).natAbs ≤ a := Nat.le_floor k
    exact mem_range.mpr (show (Y i).natAbs-1 < a by omega)
  rw [← card_filter_add_card_filter_not (s:=S) (fun i => Y i=0),Nat.cast_add]
  refine add_le_add (by exact_mod_cast c.at_zero) ?_
  change (G.card:ℝ) ≤ _
  rw [card_eq_sum_card_fiberwise g,Nat.cast_sum]
  apply le_trans (Finset.sum_le_sum (fun j _ => c.both ub U d hu hd j))
  rw [← Finset.mul_sum,Finset.sum_add_distrib,triple_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have h3 : 3*d*(a/3:ℕ) ≤ U := by
    have e : (3:ℝ)*(a/3:ℕ) ≤ a := by exact_mod_cast (show 3*(a/3)≤a by omega)
    linarith [mul_le_mul_of_nonneg_left e h.le]
  refine (add_le_add (rows_sum r u h a ha) (rows_sum r u (by positivity : 0<3*d) _ h3)).trans ?_
  change _ ≤ 4/3 * U/d + 49/135*T/d
  rw [hu]
  exact le_of_eq (by field_simp;ring)

#print axioms Chart.total

end Rows
end PowerEight.Fan.Ham
