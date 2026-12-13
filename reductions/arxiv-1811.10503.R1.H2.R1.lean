import OMAReductions.R_arxiv_1811_10503_R1

/-!
The obstruction at size n has a finite search space. If a last entry cannot be
removed, following collisions from any point eventually returns to a vertex.
Its order divides a positive difference between n^d and a product of d smaller
exponents, with d at most n. Orders are constant along the path.

Encode each remaining cyclic subgroup by an index, each generator by a unit
modulo its order. H1 concerns one subgroup. H2 allocates all slots jointly
across several subgroups, since a predetermined interval per class can fail.
-/
namespace OMA.R_arxiv_1811_10503_R1_H2_R1

def H1 : Prop := ∀ n m : ℕ, 0 < n → 0 < m → m < n^n →
  (∀ k : ℕ, 1 ≤ k → k ≤ n+1 → m.Coprime k) →
  ∀ t : Fin n → ℕ, (∀ i, t i < m ∧ m.Coprime (t i)) → Function.Injective t →
  (∀ i, ∃ j, j ≠ i ∧ ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ t i * n % m = t j * k % m) →
  ∃ σ : Equiv.Perm (Fin n), Function.Injective (fun i => t (σ i) * (i.val+1) % m)

def H2 : Prop := ∀ n : ℕ, 0 < n → ∀ (c : Fin n → Fin n) (m t : Fin n → ℕ),
  (∃ i j, c i ≠ c j) → (∀ i j, c i = c j → m i = m j) →
  (∀ i, 0 < m i ∧ m i < n^n) →
  (∀ i k, 1 ≤ k → k ≤ n+1 → (m i).Coprime k) →
  (∀ i, t i < m i ∧ (m i).Coprime (t i)) →
  Function.Injective (fun i => (c i, t i)) →
  (∀ i, ∃ j, j ≠ i ∧ c i = c j ∧ ∃ k : ℕ, 1 ≤ k ∧ k < n ∧
    t i * n % m i = t j * k % m j) →
  ∃ σ : Equiv.Perm (Fin n),
    Function.Injective (fun i => (c (σ i), t (σ i) * (i.val+1) % m (σ i)))

variable {G : Type} [Group G] {n : ℕ}

-- The gcd argument and the preservation of cyclic groups follow team note 1965078.
lemma cop (gap : ∀ g : G, orderOf g ∉ Finset.Icc 2 (n+1))
    (x : G) (hx : orderOf x ≠ 0) (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ n+1) :
    (orderOf x).Coprime k := by
  have d := Nat.gcd_dvd_left (orderOf x) k
  have p := Nat.gcd_pos_of_pos_right (orderOf x) lo
  have u := Nat.le_of_dvd lo (Nat.gcd_dvd_right (orderOf x) k)
  have h := gap (x ^ (orderOf x / (orderOf x).gcd k))
  rw [orderOf_pow_orderOf_div hx d, Finset.mem_Icc] at h
  change (orderOf x).gcd k = 1
  omega

lemma keepOrder (gap : ∀ g : G, orderOf g ∉ Finset.Icc 2 (n+1))
    (x : G) (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ n+1) :
    orderOf (x^k) = orderOf x := by
  by_cases hz : orderOf x = 0
  · rw [orderOf_pow' x (by omega : k ≠ 0), hz, Nat.zero_div]
  exact (cop gap x hz k lo hi).orderOf_pow

lemma orbit_bound (hn : 0 < n) (g : Fin n → G) (f : Fin n → Fin n)
    (step : ∀ i, ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ g i ^ n = g (f i) ^ k)
    (gap : ∀ g : G, orderOf g ∉ Finset.Icc 2 (n+1)) (x : Fin n) :
    0 < orderOf (g x) ∧ orderOf (g x) < n^n := by
  have same (i : ℕ) : orderOf (g (f^[i] x)) = orderOf (g x) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      obtain ⟨k,l,h,e⟩ := step (f^[i] x)
      rw [Function.iterate_succ_apply', ← keepOrder gap _ k l (by omega), ← e,
        keepOrder gap _ n hn (by omega), ih]
  have walk (y : Fin n) (d : ℕ) (hd : 0 < d) :
      ∃ u : ℕ, 0 < u ∧ u < n^d ∧ g y ^ (n^d) = g (f^[d] y) ^ u := by
    induction d with
    | zero => omega
    | succ d ih =>
      obtain ⟨k,l,h,e⟩ := step (f^[d] y)
      by_cases z : d = 0
      · subst d; exact ⟨k,l,by simpa using h,by simpa using e⟩
      obtain ⟨u,p,b,r⟩ := ih (by omega)
      refine ⟨k*u, Nat.mul_pos l p, ?_, ?_⟩
      · rw [pow_succ']
        exact (Nat.mul_lt_mul_of_pos_right h p).trans (Nat.mul_lt_mul_of_pos_left b hn)
      · rw [pow_succ, pow_mul, r, ← pow_mul, Nat.mul_comm u n, pow_mul, e,
          Function.iterate_succ_apply', pow_mul]
  obtain ⟨a,b,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (n+1) => f^[i.val] x) (by simp)
  obtain ⟨i,j,lt,rep⟩ : ∃ i j : Fin (n+1), i < j ∧ f^[i.val] x = f^[j.val] x := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨a,b,h,eq⟩
    · exact ⟨b,a,h,eq.symm⟩
  have ij : i.val < j.val := lt
  obtain ⟨u,p,bnd,e⟩ := walk (f^[i.val] x) (j.val-i.val) (by omega)
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel ij.le, ← rep] at e
  have dv := (pow_eq_pow_iff_modEq.mp e.symm).dvd'
  rw [same] at dv
  have pos : 0 < n^(j.val-i.val) - u := by omega
  have top := Nat.pow_le_pow_right hn (show j.val-i.val ≤ n by omega)
  exact ⟨Nat.pos_of_dvd_of_pos dv pos, (Nat.le_of_dvd pos dv).trans_lt (by omega)⟩

lemma pack (h1 : H1) (h2 : H2) (hn : 0 < n)
    (c : Fin n → Fin n) (m t : Fin n → ℕ)
    (eqm : ∀ i j, c i = c j → m i = m j)
    (bound : ∀ i, 0 < m i ∧ m i < n^n)
    (good : ∀ i k, 1 ≤ k → k ≤ n+1 → (m i).Coprime k)
    (unit : ∀ i, t i < m i ∧ (m i).Coprime (t i))
    (inj : Function.Injective (fun i => (c i, t i)))
    (blocked : ∀ i, ∃ j, j ≠ i ∧ c i = c j ∧ ∃ k : ℕ, 1 ≤ k ∧ k < n ∧
      t i * n % m i = t j * k % m j) :
    ∃ σ : Equiv.Perm (Fin n),
      Function.Injective (fun i => (c (σ i), t (σ i) * (i.val+1) % m (σ i))) := by
  by_cases mix : ∃ i j, c i ≠ c j
  · exact h2 n hn c m t mix eqm bound good unit inj blocked
  push Not at mix
  let z : Fin n := ⟨0,hn⟩
  have const (i) : m i = m z := eqm i z (mix i z)
  obtain ⟨σ,hs⟩ := h1 n (m z) hn (bound z).1 (bound z).2 (good z) t
    (fun i => by rw [← const i]; exact unit i)
    (fun i j e => inj (Prod.ext (mix i j) e)) (by
      intro i
      obtain ⟨j,ne,_,k,l,h,e⟩ := blocked i
      rw [const i, const j] at e
      exact ⟨j,ne,k,l,h,e⟩)
  refine ⟨σ, fun i j e => hs ?_⟩
  have w := congrArg Prod.snd e
  simpa only [const] using w

lemma preserve (gap : ∀ g : G, orderOf g ∉ Finset.Icc 2 (n+1))
    (x : G) (hx : orderOf x ≠ 0) (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ n+1) :
    Subgroup.zpowers (x ^ k) = Subgroup.zpowers x := by
  obtain ⟨a,ha⟩ := exists_pow_eq_self_of_coprime (cop gap x hx k lo hi).symm
  apply le_antisymm
  · exact Subgroup.zpowers_le.mpr ((Subgroup.zpowers x).pow_mem (Subgroup.mem_zpowers x) k)
  · apply Subgroup.zpowers_le.mpr
    simpa only [ha] using (Subgroup.zpowers (x^k)).pow_mem (Subgroup.mem_zpowers _) a

lemma solve_blocked (h1 : H1) (h2 : H2) (hn : 0 < n)
    (gap : ∀ g : G, orderOf g ∉ Finset.Icc 2 (n+1))
    (g : Fin n → G) (ginj : Function.Injective g)
    (block : ∀ i, ∃ j, j ≠ i ∧ ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ g i ^ n = g j ^ k) :
    ∃ σ : Equiv.Perm (Fin n), Function.Injective (fun i => g (σ i) ^ (i.val+1)) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice block
  have bd := orbit_bound hn g f (fun i => (hf i).2) gap
  let U := fun i => Subgroup.zpowers (g i)
  let c := fun i => Function.invFun U (U i)
  have rep (i) : U (c i) = U i := Function.invFun_eq ⟨i,rfl⟩
  let m := fun i => orderOf (g (c i))
  have finite (i) : IsOfFinOrder (g (c i)) := orderOf_pos_iff.mp (bd (c i)).1
  have repr (i) : ∃ a : ℕ, a < m i ∧ g (c i) ^ a = g i := by
    have u : g i ∈ U (c i) := by rw [rep]; exact Subgroup.mem_zpowers _
    obtain ⟨a,ha,e⟩ := Finset.mem_image.mp ((finite i).mem_zpowers_iff_mem_range_orderOf.mp u)
    exact ⟨a, Finset.mem_range.mp ha, e⟩
  choose t ht using repr
  have units (i) : t i < m i ∧ (m i).Coprime (t i) := by
    refine ⟨(ht i).1, ?_⟩
    have a : g (c i) ∈ U i := by rw [← rep i]; exact Subgroup.mem_zpowers _
    have d := orderOf_dvd_of_mem_zpowers a
    have e : orderOf (g i) = m i := by
      exact Nat.dvd_antisymm (orderOf_dvd_of_mem_zpowers (show g i ∈ U (c i) by
        rw [rep]; exact Subgroup.mem_zpowers _)) d
    have q := (finite i).orderOf_pow (g (c i)) (t i)
    rw [(ht i).2,e] at q
    exact (Nat.div_eq_self.mp q.symm).resolve_left (bd (c i)).1.ne'
  have inj : Function.Injective (fun i => (c i,t i)) := by
    intro i j eq
    obtain ⟨hc,he⟩ := Prod.mk.inj eq
    apply ginj
    exact (ht i).2.symm.trans (by rw [hc,he]; exact (ht j).2)
  have transfer (i j : Fin n) (a b : ℕ) (la : 1 ≤ a) (ha : a ≤ n+1)
      (lb : 1 ≤ b) (hb : b ≤ n+1) (e : g i ^ a = g j ^ b) :
      c i = c j ∧ t i * a % m i = t j * b % m j := by
    have u : U i = U j := by
      dsimp only [U]
      rw [← preserve gap (g i) (bd i).1.ne' a la ha,
          ← preserve gap (g j) (bd j).1.ne' b lb hb,e]
    have r : c i = c j := congrArg (Function.invFun U) u
    refine ⟨r, ?_⟩
    change t i * a % orderOf (g (c i)) = t j * b % orderOf (g (c j))
    rw [r, ← pow_inj_mod, pow_mul, pow_mul, ← r, (ht i).2, r, (ht j).2]
    exact e
  obtain ⟨σ,hs⟩ := pack h1 h2 hn c m t
    (fun i j e => congrArg (fun k => orderOf (g k)) e)
    (fun i => bd (c i)) (fun i => cop gap _ (bd (c i)).1.ne') units inj (by
      intro i
      obtain ⟨j,hj,k,l,h,e⟩ := block i
      have tr := transfer i j n k hn (by omega) l (by omega) e
      exact ⟨j,hj,tr.1,k,l,h,tr.2⟩)
  refine ⟨σ, fun i j e => hs ?_⟩
  have tr := transfer (σ i) (σ j) (i.val+1) (j.val+1)
    (by omega) (by omega) (by omega) (by omega) e
  exact Prod.ext tr.1 tr.2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b2932978eb761a65453e8e626dc4d79e4d92a58e/reductions/arxiv-1811.10503.R2.lean#L624-L689 (via LTS Wiki)
lemma peel [DecidableEq G] {n : ℕ} (A : Finset G) (b : G) (hbA : b ∈ A)
    (hb : ∀ a ∈ A, a ≠ b → ∀ k : ℕ, 1 ≤ k → k < n + 1 → b ^ (n + 1) ≠ a ^ k)
    (a' : Fin n → G) (ha'inj : Function.Injective a')
    (ha'r : Set.range a' = ((A.erase b : Finset G) : Set G))
    (ha'p : Function.Injective (fun i : Fin n => a' i ^ (i.val + 1))) :
    ∃ a : Fin (n + 1) → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
      Function.Injective (fun i : Fin (n + 1) => a i ^ (i.val + 1)) := by
  have hmem : ∀ i, a' i ∈ A.erase b := fun i => by
    have h : a' i ∈ Set.range a' := Set.mem_range_self i
    rw [ha'r] at h
    exact h
  have hne : ∀ i, a' i ≠ b := fun i => Finset.ne_of_mem_erase (hmem i)
  have hA : ∀ i, a' i ∈ A := fun i => Finset.mem_of_mem_erase (hmem i)
  have hpb : ∀ i : Fin n, b ^ (n + 1) ≠ a' i ^ (i.val + 1) := fun i =>
    hb (a' i) (hA i) (hne i) (i.val + 1) (by omega) (by omega)
  let a : Fin (n + 1) → G := Fin.snoc a' b
  have hlast : a (Fin.last n) = b := Fin.snoc_last (α := fun _ => G) _ _
  have hcast : ∀ i : Fin n, a i.castSucc = a' i := fun i => Fin.snoc_castSucc (α := fun _ => G) _ _ _
  refine ⟨a, ?_, ?_, ?_⟩
  · intro i j hij
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j =>
        rw [hlast, hcast] at hij
        exact absurd hij.symm (hne j)
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        rw [hlast, hcast] at hij
        exact absurd hij (hne i)
      | cast j =>
        rw [hcast, hcast] at hij
        rw [ha'inj hij]
  · ext x
    constructor
    · rintro ⟨i, rfl⟩
      induction i using Fin.lastCases with
      | last => rw [hlast]; exact hbA
      | cast i => rw [hcast]; exact hA i
    · intro hx
      by_cases hxb : x = b
      · exact ⟨Fin.last n, by rw [hlast, hxb]⟩
      · have hx' : x ∈ Set.range a' := by
          rw [ha'r]
          exact Finset.mem_erase.mpr ⟨hxb, hx⟩
        obtain ⟨i, hi⟩ := hx'
        exact ⟨i.castSucc, by rw [hcast, hi]⟩
  · intro i j hij
    simp only at hij
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j =>
        rw [hlast, hcast, Fin.val_last, Fin.val_castSucc] at hij
        exact absurd hij (hpb j)
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        rw [hlast, hcast, Fin.val_last, Fin.val_castSucc] at hij
        exact absurd hij.symm (hpb i)
      | cast j =>
        rw [hcast, hcast, Fin.val_castSucc, Fin.val_castSucc] at hij
        rw [ha'p hij]

lemma numbering (h1 : H1) (h2 : H2) (n : ℕ)
    (gap : ∀ g : G, orderOf g ∉ Finset.Icc 2 (n+1))
    (A : Finset G) (sz : A.card = n) :
    ∃ a : Fin n → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
      Function.Injective (fun i : Fin n => a i ^ (i.val+1)) := by
  classical
  induction n generalizing A with
  | zero =>
    have emp := Finset.card_eq_zero.mp sz
    subst A
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, by ext x; exact ⟨fun ⟨i,_⟩ => Fin.elim0 i, fun h => False.elim (Finset.notMem_empty x h)⟩, fun i => Fin.elim0 i⟩
  | succ n ih =>
    by_cases safe : ∃ b ∈ A, ∀ a ∈ A, a ≠ b → ∀ k : ℕ, 1 ≤ k → k < n+1 → b ^ (n+1) ≠ a ^ k
    · obtain ⟨b,hb,ok⟩ := safe
      have smaller (x : G) : orderOf x ∉ Finset.Icc 2 (n+1) := by
        have h := gap x
        rw [Finset.mem_Icc] at h ⊢
        omega
      obtain ⟨a,u,v,w⟩ := ih smaller (A.erase b) (by rw [Finset.card_erase_of_mem hb,sz]; omega)
      exact peel A b hb ok a u v w
    push Not at safe
    let e : Fin (n+1) ≃ A := (Finset.equivFinOfCardEq sz).symm
    let g := fun i => (e i).val
    have inj : Function.Injective g := fun _ _ h => e.injective (Subtype.ext h)
    have block (i) : ∃ j, j ≠ i ∧ ∃ k : ℕ, 1 ≤ k ∧ k < n+1 ∧ g i ^ (n+1) = g j ^ k := by
      obtain ⟨a,ha,ne,k,l,u,r⟩ := safe _ (e i).property
      obtain ⟨j,hj⟩ := e.surjective ⟨a,ha⟩
      have v : g j = a := congrArg Subtype.val hj
      refine ⟨j,fun eq => ne (v.symm.trans (congrArg g eq)),k,l,u,?_⟩
      rw [v]; exact r
    obtain ⟨σ,p⟩ := solve_blocked h1 h2 (Nat.succ_pos n) gap g inj block
    refine ⟨fun i => g (σ i),inj.comp σ.injective,?_,p⟩
    ext x
    constructor
    · rintro ⟨i,rfl⟩; exact (e (σ i)).property
    · intro hx
      obtain ⟨i,hi⟩ := (σ.trans e).surjective ⟨x,hx⟩
      exact ⟨i,congrArg Subtype.val hi⟩

theorem main : H1 → H2 → OMA.R_arxiv_1811_10503_R1.H2 := by
  intro h1 h2 n _ G _ _ gap A sz
  exact numbering h1 h2 n gap A sz

end OMA.R_arxiv_1811_10503_R1_H2_R1
