import Bands
open Finset
namespace PowerEight.Fan.Ham
namespace Rows

variable {ι : Type*} {S : Finset ι} {D r : ℕ} {P : ι → ℕ} {X Y : ι → ℤ}
open Real

lemma Chart.subset (c : Chart S D r P X Y) {F : Finset ι} (g : F ⊆ S) :
    Chart F D r P X Y where
  prime := c.prime
  large := c.large
  res := c.res
  eqn i e := c.eqn i (g e)
  primes i e := c.primes i (g e)
  unique i h j k := c.unique i (g h) j (g k)
  stride i h j k := c.stride i (g h) j (g k)

lemma Chart.linear (c : Chart S D r P X Y) {T : ℝ} (hT : 0<T)
    (ub : ∀ i∈S, (P i:ℝ) ≤ T) (hD : 0<D) (big : 20≤r)
    (b : √(D:ℝ) ≤ r) :
    (S.card:ℝ) ≤ 19*((r:ℝ)-1)/√D + (21/25/√D)*T := by
  apply le_trans (c.total hT ub hD)
  have e : √(r*T) ≤ 6*r+T/24 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (6*r-T/24)]
  have pos : 0<√(D:ℝ) := by positivity
  field_simp
  linarith [show (20:ℝ)≤r by exact_mod_cast big]

lemma w_arithmetic (a y j : ℝ) {s : ℝ} (hs : 0<s) (ha : 0<a) (cut : j=0 ∨ 100≤j ∧ j≤log a) :
    19*a/s*(log a/a) + (21/25/s)*(log a+(y^2-log a^2)/2) ≤
      (21/50*y^2+235-j^2/5)/s := by
  field_simp
  rcases cut with rfl|⟨m,n⟩
  · nlinarith [sq_nonneg (21*log a-496)]
  · nlinarith [pow_le_pow_left₀ (by linarith : 0≤j) n 2]

lemma Chart.weigh (c : Chart S D r P X Y) {R : ℕ}
    (lo : ∀ i∈S, r≤P i) (ub : ∀ i∈S, P i≤R)
    (hD : 0<D) (big : 20≤r) (b : √(D:ℝ) ≤ r) (le : r≤R)
    {j : ℝ} (cut : j=0 ∨ 100≤j ∧ j≤log ((r:ℝ)-1)) :
    ∑ i∈S, A004432PrimeMass.weight (P i) ≤ (21/50*log (R:ℝ)^2+235-j^2/5)/√D := by
  let a := (r:ℝ)-1
  have e : exp 1 ≤ a := by unfold a;linarith [Real.exp_one_lt_three,show (20:ℝ)≤r by exact_mod_cast big]
  have g : a≤(R:ℝ) := by unfold a;linarith [show (r:ℝ)≤R by exact_mod_cast le]
  have h : 0<a := (exp_pos _).trans_le e
  let B := fun k => ((S.filter (fun i => P i=k)).card:ℝ)
  have count (t : ℝ) (ht : t∈Set.Icc a (R:ℝ)) :
      ∑ k ∈ Icc 0 ⌊t⌋₊, B k ≤ 19*a/√D+(21/25/√D)*t := by
    unfold B
    rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
    apply (c.subset (filter_subset _ _)).linear (h.trans_le ht.1) _ hD big b
    intro i hi
    have hi' := (mem_Icc.mp (mem_filter.mp hi).2).2
    exact (Nat.cast_le.mpr hi').trans (Nat.floor_le (h.le.trans ht.1))
  have W := A004432Spacing.affine_weight_bound B (fun k => Nat.cast_nonneg _) e g count
  rw [Nat.floor_natCast] at W
  have loc : ∀ i ∈ S, P i∈Ioc ⌊a⌋₊ R := by
    intro i hi
    refine mem_Ioc.mpr ⟨?_,ub _ hi⟩
    have m : (↑⌊a⌋₊:ℝ) < r := (Nat.floor_le h.le).trans_lt (by unfold a;linarith)
    exact lt_of_lt_of_le (by exact_mod_cast m : ⌊a⌋₊ < r) (lo _ hi)
  rw [← sum_fiberwise_of_maps_to loc]
  apply le_trans _ (W.trans (w_arithmetic a _ _ (by positivity) h cut))
  apply sum_le_sum
  intro k _
  have u : ∑ i ∈ S.filter (fun i => P i=k), A004432PrimeMass.weight (P i) =
      ∑ _i ∈ S.filter (fun i => P i=k), A004432PrimeMass.weight k :=
    sum_congr rfl (fun _ l => by rw [(mem_filter.mp l).2])
  rw [u,sum_const,nsmul_eq_mul,mul_comm]
  exact le_rfl

#print axioms Chart.weigh

noncomputable def rate (R D : ℕ) (j : ℝ) := (21/50*log (R:ℝ)^2+235-j^2/5)/√D

lemma rate_pos {R D : ℕ} {j : ℝ} (u : j=0 ∨ 100≤j ∧ j≤log (R:ℝ)) : 0≤rate R D j := by
  unfold rate
  apply div_nonneg _ (by positivity)
  rcases u with rfl|⟨h,g⟩
  · norm_num; positivity
  · nlinarith [pow_le_pow_left₀ (by linarith : 0≤j) g 2]

lemma weigh_target {v w : Vec} (hv : N v=D) (hd : 400≤D)
    (hs : Squarefree (D:ℤ)) (hm : D%3=2) {R : ℕ}
    {A : ι → Q} (inj : Set.InjOn A S)
    (pv : ∀ i∈S, (P i).Prime ∧ mag (A i) = P i ∧ spin (A i) v w)
    (lo : ∀ i∈S, √(D:ℝ) ≤ P i) (ub : ∀ i∈S, P i≤R)
    {j : ℝ} (cut : j=0 ∨ 100≤j ∧ j≤log (R:ℝ))
    (jl : ∀ i∈S, j=0 ∨ 100≤j ∧ j≤log ((P i:ℝ)-1)) :
    ∑ i∈S, A004432PrimeMass.weight (P i) ≤ rate R D j := by
  have hl (i) (hi : i∈S) : 20≤P i := by
    have b : (20:ℝ) ≤ √(D:ℝ) := by
      apply Real.le_sqrt_of_sq_le;norm_num;exact_mod_cast hd
    exact_mod_cast b.trans (lo _ hi)
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,sum_empty]; exact rate_pos cut
  obtain ⟨b,hb,m⟩ := S.exists_min_image P h
  have hD : 0<D := by omega
  obtain ⟨X,Y,C⟩ := coordinates hv hD hs hm inj (P:=P)
    (fun i hi => ⟨(pv i hi).1,lt_of_lt_of_le (by decide : 3<20) (hl _ hi),(pv _ hi).2⟩) hb
  exact C.weigh m ub hD (hl _ hb) (lo _ hb) (ub _ hb) (jl _ hb)

theorem aggregate (L : Lift) {v : Vec} (hv : N v=D) (hd : 400≤D)
    (hs : Squarefree (D:ℤ)) (hm : D%3=2) (hr : D%8=3 ∨ D%8=6)
    {R : ℕ} (F : Finset ℕ) (sp : ∀ p∈F, A004432PrimeMass.Split D p)
    (lo : ∀ p∈F, √(D:ℝ) ≤ p) (ub : ∀ p∈F, p≤R)
    {j : ℝ} (cut : j=0 ∨ 100≤j ∧ j≤log (R:ℝ))
    (jl : ∀ p∈F, j=0 ∨ 100≤j ∧ j≤log ((p:ℝ)-1))
    {t m k : ℤ} (ht : t%3≠0) (hmm : m%3=2)
    (hscale : m=k^2*D) (hk : k≠0)
    {B : ℕ} (cap : ∀ X : Finset Vec, (∀ v ∈ X, Fr m t v) → X.card≤B) :
    16*∑ p∈F, A004432PrimeMass.weight p ≤ 6*B*rate R D j := by
  classical
  have each (p : ℕ) : ∃ (W : Label → Vec) (A : Label → Q), p∈F →
      Function.Injective A ∧ ∀ i, N (W i)=D ∧ mag (A i)=p ∧ spin (A i) v (W i) := by
    by_cases h : p∈F
    · obtain ⟨w,a,g⟩ := supply L hv (sp _ h)
      exact ⟨w,a,fun _ => g⟩
    · exact ⟨fun _ => v, fun _ => pureQ v, fun u => (h u).elim⟩
  choose W A e using each
  let G := F ×ˢ (univ : Finset Label)
  let w (i : ℕ × Label) := W i.1 i.2
  let a (i : ℕ × Label) := A i.1 i.2
  have ij : Set.InjOn a G := by
    rintro ⟨p,i⟩ hi ⟨q,j⟩ hj g
    obtain ⟨f,b⟩ := e p (mem_product.mp hi).1
    obtain ⟨_,c⟩ := e q (mem_product.mp hj).1
    change A p i=A q j at g
    have r : p=q := by
      have u := (b i).2.1
      rw [g,(c j).2.1] at u;omega
    subst q
    rw [f g]
  have C : (G.image w).card ≤ 6*B := by
    apply half_cap hv hr _ _ ht hmm hscale hk cap
    intro x hx
    obtain ⟨⟨p,i⟩,hi,rfl⟩ := mem_image.mp hx
    have pf : p∈F := (mem_product.mp hi).1
    obtain ⟨z,m,q⟩ := (e p pf).2 i
    have odd := (sp p pf).1.eq_two_or_odd.resolve_left (by have := (sp p pf).2.1; omega)
    exact ⟨z,odd_spin q (by rw [m]; omega)⟩
  have bound (x) (_hx : x∈G.image w) :
      ∑ i ∈ G.filter (fun i => w i=x), A004432PrimeMass.weight i.1 ≤ rate R D j := by
    apply weigh_target (w:=x) hv hd hs hm (ij.mono (show _ ⊆ (G : Set _) from filter_subset _ _))
    · rintro ⟨p,i⟩ hi
      obtain ⟨hi,g⟩ := mem_filter.mp hi
      have pf : p∈F := (mem_product.mp hi).1
      rw [← g]
      exact ⟨(sp p pf).1,((e p pf).2 i).2⟩
    · exact fun _ h => lo _ (mem_product.mp (mem_filter.mp h).1).1
    · exact fun _ h => ub _ (mem_product.mp (mem_filter.mp h).1).1
    · exact cut
    · exact fun _ h => jl _ (mem_product.mp (mem_filter.mp h).1).1
  have h := Finset.sum_le_sum bound
  rw [sum_fiberwise_of_maps_to (fun i (hi : i∈G) => mem_image_of_mem w hi)
    (fun i => A004432PrimeMass.weight i.1),sum_const,nsmul_eq_mul] at h
  have e1 : ∑ i∈G, A004432PrimeMass.weight i.1 = 16*∑ p∈F, A004432PrimeMass.weight p := by
    unfold G;rw [sum_product]
    simp only [sum_const,nsmul_eq_mul,show (univ : Finset Label).card=16 by decide,
      Nat.cast_ofNat,Finset.mul_sum]
  rw [← e1]
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast C) (rate_pos cut))

#print axioms aggregate

def Moderated (D : ℕ) (t : ℝ) :=
  ∀ {L R : ℕ} {j : ℝ}, L≤R → √(D:ℝ) ≤ L+1 →
    (j=0 ∨ 100≤j ∧ j≤log (L:ℝ)) →
    t*A004432PrimeMass.splitInterval D L R ≤ 3/32*(21/50*log (R:ℝ)^2+235-j^2/5)

theorem moderate (Lft : Lift) {v : Vec} (hv : N v=D) (hd : 400≤D)
    (hs : Squarefree (D:ℤ)) (hm : D%3=2) (hr : D%8=3 ∨ D%8=6)
    {t m k : ℤ} (ht : t%3≠0) (hmm : m%3=2)
    (hscale : m=k^2*D) (hk : k≠0)
    {B : ℕ} (cap : ∀ X : Finset Vec, (∀ v ∈ X, Fr m t v) → X.card≤B)
    {u : ℝ} (hu : 0<u) (b : 4*B*u ≤ √D) : Moderated D u := by
  classical
  intro L R j h g hj
  have large : (20:ℝ)≤√D := Real.le_sqrt_of_sq_le (by norm_num;exact_mod_cast hd)
  have lp : 0<(L:ℝ) := by linarith
  have cut : j=0 ∨ 100≤j ∧ j≤log (R:ℝ) := by
    rcases hj with e|⟨e,c⟩
    · exact .inl e
    · exact .inr ⟨e,c.trans (log_le_log lp (by exact_mod_cast h))⟩
  let F := (Ioc L R).filter (A004432PrimeMass.Split D)
  have lo (p : ℕ) (hp : p∈F) : (L:ℝ)+1≤p := by
    have q := (mem_Ioc.mp (mem_filter.mp hp).1).1
    exact_mod_cast (show L+1≤p by omega)
  have jl (p : ℕ) (hp : p∈F) : j=0 ∨ 100≤j ∧ j≤log ((p:ℝ)-1) := by
    rcases hj with e|⟨e,c⟩
    · exact .inl e
    · exact .inr ⟨e,c.trans (log_le_log lp (by linarith [lo p hp]))⟩
  have a := aggregate Lft hv hd hs hm hr F (fun _ x => (mem_filter.mp x).2)
    (fun _ x => g.trans (lo _ x)) (fun _ x => (mem_Ioc.mp (mem_filter.mp x).1).2)
    cut jl ht hmm hscale hk cap
  rw [A004432PrimeMass.split_interval_filter]
  have e : √D*rate R D j = 21/50*log (R:ℝ)^2+235-j^2/5 :=
    mul_div_cancel₀ _ (by linarith : √(D:ℝ) ≠ 0)
  have z := mul_le_mul_of_nonneg_right b (rate_pos (D:=D) cut)
  rw [e] at z
  change u*(∑ p∈F, A004432PrimeMass.weight p) ≤ _
  linarith only [z,mul_le_mul_of_nonneg_left a hu.le]

#print axioms moderate

end Rows
end PowerEight.Fan.Ham
