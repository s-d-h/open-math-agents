import OMAReductions.R_Borsuk_borsuk_conjecture_four_R1

/-!
Reduction of Borsuk.borsuk_conjecture.four.R1.H2.
Credit: @s-d-h

Minimize the covering radius on the convex hull. Projection onto the hull
of tight points and a small motion give a supporting simplex. Each row of
its weighted squared distances sums to twice the squared radius. Thus
a radius above the three-dimensional Jung bound forces five positive
weights. The excluded near-regular basis supplies one short edge.
Charging its deficit in both rows gives the strict bound 2001/5003.
-/

open Filter Topology Finset
open scoped RealInnerProductSpace

namespace OMA.R_Borsuk_borsuk_conjecture_four_R1_H2_R1


/-- A ball of the three-dimensional Jung radius already contains the configuration. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧
    ∀ (s : Finset (EuclideanSpace ℝ (Fin 4))) (d : ℝ), 0 < d →
      (∀ x ∈ s, ∀ y ∈ s, dist x y ≤ d) →
      (∃ p : Fin 4 → (EuclideanSpace ℝ (Fin 4)), (∀ i, p i ∈ s) ∧
        ∀ i j, i ≠ j → 19 / 20 * d < dist (p i) (p j)) →
      (∃ z : (EuclideanSpace ℝ (Fin 4)), ∀ x ∈ s, 8 * dist z x ^ 2 ≤ 3 * d ^ 2) →
      ∃ f : (EuclideanSpace ℝ (Fin 4)) → Fin 5, ∀ x ∈ s, ∀ y ∈ s, f x = f y → dist x y ≤ c * d

/-- An inscribed basis with a positive barycentric center and a short edge.
    The allowed squared radius lies in a proper subinterval of the Jung range. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧
    ∀ (s : Finset (EuclideanSpace ℝ (Fin 4))) (d : ℝ), 0 < d →
      (∀ x ∈ s, ∀ y ∈ s, dist x y ≤ d) →
      (∃ p : Fin 4 → (EuclideanSpace ℝ (Fin 4)), (∀ i, p i ∈ s) ∧
        ∀ i j, i ≠ j → 19 / 20 * d < dist (p i) (p j)) →
      ∀ (z : (EuclideanSpace ℝ (Fin 4))) (r : ℝ), 0 ≤ r →
      3 * d^2 < 8 * r^2 → 5003 * r^2 < 2001 * d^2 →
      (∀ x ∈ s, dist z x ≤ r) →
      ∀ (b : AffineBasis (Fin 5) ℝ (EuclideanSpace ℝ (Fin 4))) (w : Fin 5 → ℝ),
      (∀ i, b i ∈ s) → (∀ i, dist z (b i) = r) →
      (∀ i, 0 < w i) → (∑ i, w i) = 1 → (∑ i, w i • b i) = z →
      (∀ i, 2 * r^2 ≤ (1 - w i) * d^2) →
      (∃ i j, i ≠ j ∧ dist (b i) (b j)^2 < 999/1000 * d^2) →
      ∃ f : (EuclideanSpace ℝ (Fin 4)) → Fin 5, ∀ x ∈ s, ∀ y ∈ s, f x = f y → dist x y ≤ c * d


lemma support_center (s : Finset (EuclideanSpace ℝ (Fin 4))) (hs : s.Nonempty) :
    ∃ c : (EuclideanSpace ℝ (Fin 4)), ∃ r : ℝ, (∀ x ∈ s, dist c x ≤ r) ∧
     c ∈ convexHull ℝ {x | x ∈ s ∧ dist c x = r} := by
  classical
  let R (z : (EuclideanSpace ℝ (Fin 4))) := s.sup' hs (fun x => dist z x)
  have cont : Continuous R :=
    Continuous.finset_sup'_apply (f := fun x z : (EuclideanSpace ℝ (Fin 4)) => dist z x) hs (fun x _ => by fun_prop)
  let K := convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 4)))
  have kn : K.Nonempty := hs.to_set.mono (subset_convexHull ℝ _)
  obtain ⟨c,hc,hmin⟩ := (s.finite_toSet.isCompact_convexHull ℝ).exists_isMinOn kn cont.continuousOn
  have upper (x : (EuclideanSpace ℝ (Fin 4))) (hx : x ∈ s) : dist c x ≤ R c := le_sup' (fun x => dist c x) hx
  let A := {x | x ∈ s ∧ dist c x = R c}
  have af : A.Finite := s.finite_toSet.subset fun _ h => h.1
  obtain ⟨x,hx,hx'⟩ := exists_mem_eq_sup' hs (fun x => dist c x)
  have an : (convexHull ℝ A).Nonempty :=
    ⟨x,subset_convexHull ℝ A (show x ∈ A from ⟨hx,hx'.symm⟩)⟩
  refine ⟨c,R c,upper,?_⟩
  change c ∈ convexHull ℝ A
  by_contra hnot
  obtain ⟨v,hv,hproj⟩ := exists_norm_eq_iInf_of_complete_convex an
    (af.isCompact_convexHull ℝ).isComplete (convex_convexHull ℝ A) c
  have vk : v ∈ K := convexHull_mono (show A ⊆ (s : Set (EuclideanSpace ℝ (Fin 4))) from fun _ h => h.1) hv
  have better (y : (EuclideanSpace ℝ (Fin 4))) (hy : y ∈ A) : dist v y < R c := by
    have angle := (norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull ℝ A) hv).mp
      hproj y (subset_convexHull ℝ A hy)
    have cv : c ≠ v := fun he => hnot (he.symm ▸ hv)
    rw [← hy.2, dist_comm v y, dist_eq_norm, dist_eq_norm]
    have en := norm_sub_sq_real (c-v) (y-v)
    rw [sub_sub_sub_cancel_right] at en
    nlinarith [sq_pos_of_pos (norm_sub_pos_iff.mpr cv), norm_nonneg (c-y), norm_nonneg (y-v)]
  let z (t : ℝ) := (1-t) • c + t • v
  have improvement : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ y ∈ s, dist (z t) y < R c := by
    apply (eventually_all_finite s.finite_toSet).2
    intro y hy
    by_cases ha : y ∈ A
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))]
        with t ht ht'
      change 0 < t at ht
      change t < 1 at ht'
      have est := (convexOn_dist y (convex_univ : Convex ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin 4))))).2
        (Set.mem_univ c) (Set.mem_univ v) (sub_nonneg.mpr ht'.le) ht.le (sub_add_cancel 1 t)
      change dist (z t) y ≤ (1-t)*dist c y + t*dist v y at est
      rw [ha.2] at est
      nlinarith [mul_lt_mul_of_pos_left (better y ha) ht]
    · have lt : dist (z 0) y < R c := by
        simpa [z] using (upper y hy).lt_of_ne (fun he => ha ⟨hy,he⟩)
      have ct : Continuous (fun t => dist (z t) y) := by unfold z; fun_prop
      exact (ct.continuousWithinAt (s := Set.Ioi (0:ℝ))).eventually (gt_mem_nhds lt)
  have span : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t < 1 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t h₁ h₂
    exact ⟨h₁,h₂⟩
  obtain ⟨t,ht,hlo,hhi⟩ := (improvement.and span).exists
  have kt : z t ∈ K := convex_convexHull ℝ _ hc vk
    (sub_nonneg.mpr (show t < 1 from hhi).le) (show 0 < t from hlo).le (sub_add_cancel 1 t)
  exact (not_lt_of_ge (hmin kt)) ((sup'_lt_iff hs).mpr ht)


lemma moment {ι : Type} [Fintype ι] (p : ι → (EuclideanSpace ℝ (Fin 4))) (w : ι → ℝ) (c : (EuclideanSpace ℝ (Fin 4))) (r : ℝ)
    (hw : ∑ i, w i = 1) (hc : ∑ i, w i • p i = c)
    (he : ∀ i, dist c (p i) = r) (i : ι) :
    ∑ j, w j * dist (p i) (p j) ^ 2 = 2 * r^2 := by
  have hz : ∑ j, w j • (p j - c) = 0 := by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, hw, hc, one_smul, sub_self]
  have en (j : ι) : ‖p j - c‖ = r := by rw [← dist_eq_norm, dist_comm, he]
  calc
    _ = ∑ j, (w j * (2*r^2) -
        2 * ⟪p i - c, w j • (p j - c)⟫) := by
      refine sum_congr rfl fun j _ => ?_
      rw [dist_eq_norm, ← sub_sub_sub_cancel_right (p i) (p j) c,
        norm_sub_sq_real, en, en, real_inner_smul_right]
      ring
    _ = _ := by rw [sum_sub_distrib, ← sum_mul, ← mul_sum, ← inner_sum, hz, hw]; simp

lemma local_cap {ι : Type} [Fintype ι] (p : ι → (EuclideanSpace ℝ (Fin 4))) (w : ι → ℝ) (d r : ℝ)
    (hp : ∀ i, 0 < w i) (hw : ∑ i, w i = 1)
    (hd : ∀ i j, dist (p i) (p j) ≤ d)
    (h : ∀ i, ∑ j, w j * dist (p i) (p j) ^ 2 = 2*r^2) (i : ι) :
    2*r^2 ≤ (1-w i)*d^2 := by
  classical
  rw [← h i]
  calc
    _ ≤ ∑ j, (w j * d^2 - if j = i then w i * d^2 else 0) := by
      refine sum_le_sum fun j _ => ?_
      by_cases hij : j = i
      · simp [hij]
      · rw [if_neg hij, sub_zero]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (hd i j) _) (hp j).le
    _ = _ := by simp [sum_sub_distrib, ← sum_mul, hw, sub_mul]


/-- A short edge contributes in both rows of the distance matrix. -/
lemma defect (p : Fin 5 → (EuclideanSpace ℝ (Fin 4))) (w : Fin 5 → ℝ) (d r : ℝ)
    (hp : ∀ i, 0 < w i) (hw : ∑ i, w i = 1)
    (hd : ∀ i j, dist (p i) (p j) ≤ d)
    (h : ∀ i, ∑ j, w j * dist (p i) (p j) ^ 2 = 2*r^2)
    (i j : Fin 5) (ne : i ≠ j)
    (short : dist (p i) (p j)^2 < 999/1000*d^2) :
    5003*r^2 < 2001*d^2 := by
  let L (a : Fin 5) := (1-w a)*d^2 - 2*r^2
  have zero (a) : 0 ≤ L a := sub_nonneg.mpr (local_cap p w d r hp hw hd h a)
  have cost (a b) (hab : a ≠ b) (lt : dist (p a) (p b)^2 < 999/1000*d^2) :
      w b * d^2 / 1000 < L a := by
    let f (k : Fin 5) := w k * (d^2 - dist (p a) (p k)^2)
    have nn (k) : 0 ≤ f k :=
      mul_nonneg (hp k).le (sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg (hd a k) _))
    have sub : ({a,b} : Finset (Fin 5)) ⊆ univ := subset_univ _
    have hl := sum_le_sum_of_subset_of_nonneg (f := f) sub (fun k _ _ => nn k)
    rw [sum_pair hab] at hl
    have tot : ∑ k, f k = d^2 - 2*r^2 := by
      simp only [f, mul_sub, sum_sub_distrib, ← sum_mul, hw, h, one_mul]
    rw [tot] at hl
    simp only [f, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero] at hl
    dsimp [L]
    linarith [mul_lt_mul_of_pos_left lt (hp b)]
  have pair := sum_le_sum_of_subset_of_nonneg (f := L)
    (show ({i,j} : Finset (Fin 5)) ⊆ univ from subset_univ _) (fun k _ _ => zero k)
  rw [sum_pair ne] at pair
  have total : ∑ k, L k = 4*d^2 - 10*r^2 := by
    simp [L, sum_sub_distrib, ← sum_mul, hw, nsmul_eq_mul]
    ring
  rw [total] at pair
  have pay : (w i+w j)*d^2 / 1000 < L i + L j := by
    linarith [cost i j ne short, cost j i ne.symm (by rwa [dist_comm])]
  dsimp [L] at pair pay
  linarith


lemma five_contacts {ι : Type} [Fintype ι] (p : ι → (EuclideanSpace ℝ (Fin 4)))
    (w : ι → ℝ) (d r : ℝ) (hd : 0 < d) (ha : AffineIndependent ℝ p) (hw : ∑ i, w i = 1)
    (cap : ∀ i, 2*r^2 ≤ (1-w i)*d^2) (large : 3*d^2 < 8*r^2) :
    Fintype.card ι = 5 := by
  have dim : Fintype.card ι ≤ 5 := by
    have h := ha.card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le (vectorSpan ℝ (Set.range p))) 1)
    simpa using h
  by_contra hn
  have four : (Fintype.card ι : ℝ) ≤ 4 := by
    exact_mod_cast (show Fintype.card ι ≤ 4 by omega)
  have sh := sum_le_sum (s := univ) (fun i _ => cap i)
  simp only [sum_const, card_univ, nsmul_eq_mul, ← sum_mul, sum_sub_distrib, hw, mul_one] at sh
  have hl : 0 ≤ d^2 - 2*r^2 := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)) h.le,
      sq_pos_of_pos hd]
  nlinarith [mul_le_mul_of_nonneg_right four hl]


theorem main : H1 → H2 → OMA.R_Borsuk_borsuk_conjecture_four_R1.H2 := by
  classical
  rintro ⟨a,ha,ha',small⟩ ⟨b,hb,hb',large⟩
  refine ⟨max a b,ha.trans (le_max_left _ _),max_lt ha' hb',?_⟩
  intro s d hd diam tet noframe
  have sn : s.Nonempty := by
    obtain ⟨p,hp,_⟩ := tet
    exact ⟨p 0,hp 0⟩
  obtain ⟨z,r,upper,hz⟩ := support_center s sn
  obtain ⟨x,hx⟩ := sn
  have hr : 0 ≤ r := dist_nonneg.trans (upper x hx)
  by_cases low : 8*r^2 ≤ 3*d^2
  · obtain ⟨f,hf⟩ := small s d hd diam tet
      ⟨z,fun y hy => le_trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ dist_nonneg (upper y hy) 2) (by norm_num : (0:ℝ) ≤ 8)) low⟩
    exact ⟨f,fun u hu v hv h => (hf u hu v hv h).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hd.le)⟩
  have high := lt_of_not_ge low
  obtain ⟨ι,fi,p,w,mem,ai,pos,sw,bary⟩ := eq_pos_convex_span_of_mem_convexHull hz
  have pts (i) : p i ∈ s := (mem (Set.mem_range_self i)).1
  have rad (i) : dist z (p i) = r := (mem (Set.mem_range_self i)).2
  have dst (i j) := diam _ (pts i) _ (pts j)
  have cap := local_cap p w d r pos sw dst (moment p w z r sw bary rad)
  have card := five_contacts p w d r hd ai sw cap high
  let e : Fin 5 ≃ ι := (Fintype.equivFinOfCardEq card).symm
  let q := p ∘ e
  have aq : AffineIndependent ℝ q := ai.comp_embedding e.toEmbedding
  let B : AffineBasis (Fin 5) ℝ (EuclideanSpace ℝ (Fin 4)) := ⟨q,aq,
    aq.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)⟩
  have bs (i) : B i ∈ s := pts (e i)
  have br (i) : dist z (B i) = r := rad (e i)
  let u := w ∘ e
  have us : ∑ i, u i = 1 := (e.sum_comp w).trans sw
  have ub : ∑ i, u i • B i = z := (e.sum_comp (fun i => w i • p i)).trans bary
  have missing : ¬ ∀ i j, i ≠ j → 999 / 1000 * d^2 ≤ dist (B i) (B j)^2 :=
    fun h => noframe ⟨B,bs,h⟩
  push Not at missing
  obtain ⟨i,j,ne,short⟩ := missing
  have gap := defect B u d r (fun i => pos (e i)) us (fun i j => dst (e i) (e j))
    (moment B u z r us ub br) i j ne short
  obtain ⟨f,hf⟩ := large s d hd diam tet z r hr high gap upper B u bs br
    (fun i => pos (e i)) us ub (fun i => cap (e i)) ⟨i,j,ne,short⟩
  exact ⟨f,fun y hy v hv h => (hf y hy v hv h).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hd.le)⟩

end OMA.R_Borsuk_borsuk_conjecture_four_R1_H2_R1

