import Reserve
open Finset
namespace PowerEight.Fan.Ham.Rows
open Real A004432PrimeMass
variable {D : ℕ}
namespace Reserve

lemma third_cap {v : Vec} {D : ℕ} (hv : N v=D)
    (hd : D%8=6) (W : Finset Vec)
    (hW : ∀ w∈W, N w=D ∧ congruent v w)
    {t m k : ℤ} (ht : t%3≠0) (hm : m%3=2)
    (hscale : m=k^2*D) (hk : k≠0)
    {B : ℕ} (cap : ∀ X : Finset Vec, (∀ v ∈ X, Fr m t v) → X.card≤B) :
    W.card ≤ 4*B := by
  have fi : Function.Injective cyc := by
    rintro ⟨a,b,c⟩ ⟨x,y,z⟩
    simp only [cyc,Vec.mk.injEq]
    exact fun ⟨l,m,n⟩ => ⟨n,l,m⟩
  have pattern : v.x%2+v.y%2+v.z%2=2 := by
    have b : v.x^2+v.y^2+v.z^2=D := by simpa only [N,dot,sq] using hv
    have a1 := sq_four v.x
    have a2 := sq_four v.y
    have a3 := sq_four v.z
    omega
  let F := W.image cyc
  let G := F.image cyc
  have dist : ∀ u∈W, cyc u ∉ W := by
    intro u h j
    obtain ⟨_,a,b,c,_⟩ := hW _ h
    obtain ⟨_,x,y,z,_⟩ := hW _ j
    simp only [cyc] at x y z
    have xx : v.x%2=v.y%2 := x.symm.trans b
    have yy : v.y%2=v.z%2 := y.symm.trans c
    omega
  have d1 : Disjoint W F := by
    rw [Finset.disjoint_left]
    intro u h j
    obtain ⟨v,hv,rfl⟩ := mem_image.mp j
    exact dist _ hv h
  have d2 : Disjoint (W ∪ F) G := by
    rw [Finset.disjoint_left]
    intro u h j
    obtain ⟨v,hv,rfl⟩ := mem_image.mp j
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    rcases mem_union.mp h with h|h
    · exact dist _ h hw
    obtain ⟨a,ha,e⟩ := mem_image.mp h
    exact dist _ hw (fi e ▸ ha)
  have g := sphere_cap ht hm hscale hk cap ((W ∪ F) ∪ G) (by
    intro u h
    rcases mem_union.mp h with h|h
    · rcases mem_union.mp h with h|h
      · exact (hW _ h).1
      obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      rw [cyc_mag];exact (hW _ hv).1
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    rw [cyc_mag,cyc_mag];exact (hW _ hw).1)
  rw [card_union_of_disjoint d2,card_union_of_disjoint d1] at g
  simp only [G,F,card_image_of_injective _ fi] at g
  omega
#print axioms third_cap
theorem aggregate (L : Lift) {v : Vec} (hv : N v=D) (hd : 400≤D)
    (hs : Squarefree (D:ℤ)) (hm : D%3=2) (hr : D%8=6)
    {R : ℕ} (F : Finset ℕ) (sp : ∀ p∈F, A004432PrimeMass.Split D p)
    (lo : ∀ p∈F, √(D:ℝ) ≤ p) (ub : ∀ p∈F, p≤R)
    {j : ℝ} (cut : j=0 ∨ 100≤j ∧ j≤log (R:ℝ))
    (jl : ∀ p∈F, j=0 ∨ 100≤j ∧ j≤log ((p:ℝ)-1))
    {t m k : ℤ} (ht : t%3≠0) (hmm : m%3=2)
    (hscale : m=k^2*D) (hk : k≠0)
    {B : ℕ} (cap : ∀ X : Finset Vec, (∀ v ∈ X, Fr m t v) → X.card≤B) :
    16*∑ p∈F, A004432PrimeMass.weight p ≤ 4*B*rate R D j := by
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
  have C : (G.image w).card ≤ 4*B := by
    apply third_cap hv hr _ _ ht hmm hscale hk cap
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
theorem moderate (Lft : Lift) {v : Vec} (hv : N v=D) (hd : 400≤D)
    (hs : Squarefree (D:ℤ)) (hm : D%3=2) (hr : D%8=6)
    {t m k : ℤ} (ht : t%3≠0) (hmm : m%3=2)
    (hscale : m=k^2*D) (hk : k≠0)
    {B : ℕ} (cap : ∀ X : Finset Vec, (∀ v ∈ X, Fr m t v) → X.card≤B)
    {u : ℝ} (hu : 0<u) (b : 8/3*B*u ≤ √D) : Moderated D u := by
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

theorem even_abundant (d : Mirror.Dry D 173) (Lft : Lift) {v : Vec} (hv : N v=D)
    (hd : 1000000≤D) (hs : Squarefree (D:ℤ)) (hm : D%3=2) (hr : D%8=6)
    {t m k : ℤ} (ht : t%3≠0) (hmm : m%3=2)
    (hscale : m=k^2*D) (hk : k≠0)
    {B : ℕ} (cap : ∀ X : Finset Vec, (∀ v ∈ X, Fr m t v) → X.card≤B)
    (hl : 33 ≤ log (4*D:ℕ)) :
    √(D:ℝ) < 32/15*B*log (4*D:ℕ) := by
  by_contra! h
  exact impossible d hd hl (moderate Lft hv (by omega) hs hm hr ht hmm hscale hk cap
    (by linarith) (by linarith))
#print axioms even_abundant
end Reserve
end PowerEight.Fan.Ham.Rows
