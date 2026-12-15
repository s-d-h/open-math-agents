import Radius
namespace PowerEight.Fan.Arc
open Real Finset Mirror FanPrime Lane.Weave
variable {D E n w z k q h i l r a b : ℕ} {t : ℤ}
variable {H : Sky D t} {P Q : Walk D t}

lemma Energy.stair (W : Energy D E) (small : h≤256) :
    ∃ i : ℕ, 128*E < Num.denom h*3^i ∧
      (i≠0 → (5/3:ℝ)^(i-1)*((384+h)/384) ≤ credit E) := by
  have p : 0<Num.denom h := by unfold Num.denom;positivity
  by_cases e : 128*E<Num.denom h
  · exact ⟨0,by simpa,fun b => (b rfl).elim⟩
  let j := Nat.log 3 (128*E/Num.denom h)
  have hi : 128*E/Num.denom h < 3^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  have lo : 3^j ≤ 128*E/Num.denom h := Nat.pow_log_le_self _
    (by have := (Nat.le_div_iff_mul_le p).mpr (show 1*Num.denom h ≤ 128*E by omega);omega)
  refine ⟨j+1,?_,fun _ => ?_⟩
  · rw [mul_comm (Num.denom h)]
    exact (Nat.div_lt_iff_lt_mul p).mp hi
  have lower := (Nat.le_div_iff_mul_le p).mp lo
  unfold Num.denom at lower
  have r : (3:ℝ)^j*(250000000000000*(128+h))≤128*E := by exact_mod_cast lower
  have k : (h:ℝ)≤256 := by exact_mod_cast small
  have g := gain (a:=(128+(h:ℝ))/128) (x:=E) j (by linarith [Nat.cast_nonneg (α:=ℝ) h])
    (by linarith) (by linarith only [r])
  rw [show (2+(128+(h:ℝ))/128)/3=(384+h)/384 by ring] at g
  exact g

lemma step_index (g : k<13) (i : ℕ) :
    ∃ j u : ℕ, j<15-k ∧ i=j+2*u ∧ (k+j<13 → u=0) := by
  by_cases e : k+i<15
  · exact ⟨i,0,by omega,by omega,fun _ => rfl⟩
  exact ⟨i-2*((k+i-13)/2),(k+i-13)/2,by omega,by omega,by omega⟩

variable {f j u : ℕ} {C : Num.Costs} {L R : Num.Net} {s : Num.Shelf}

lemma pay_scale {A B T : ℕ} (pos : 0<T) (g : j≠0)
    (w : A*B*256*384*3^(j-1)≤f*(384+h)*5^(j-1)*T^2)
    (e : (5/3:ℝ)^(j+2*u-1)*((384+h)/384) ≤ credit E) :
    (A:ℝ)/T*(5/3:ℝ)^u*((B:ℝ)/T*(5/3:ℝ)^u)≤(f:ℝ)/256*credit E := by
  have p : 0<(T:ℝ) := by exact_mod_cast pos
  have r : (A:ℝ)*B*256*384*3^(j-1)≤f*(384+(h:ℝ))*5^(j-1)*(T:ℝ)^2 := by exact_mod_cast w
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e (by positivity))
  rw [show j+2*u-1=j-1+u+u by omega,pow_add,pow_add]
  have b : (A:ℝ)/T*((B:ℝ)/T) ≤ (f:ℝ)/256*((5/3:ℝ)^(j-1)*((384+h)/384)) := by
    rw [div_pow]
    field_simp
    linarith only [r]
  linarith only [mul_le_mul_of_nonneg_right b (by positivity : 0≤(5/3:ℝ)^u*(5/3:ℝ)^u)]
#print axioms Energy.stair
#print axioms pay_scale

lemma short_qty (C : Num.Costs) (a : ℕ) (p : l<16) :
    qty C a l=(C.value a l:ℝ) := by
  simp only [qty,min_eq_left (by omega : l≤19),show l-19=0 by omega,pow_zero,mul_one]

lemma short_env (C : Num.Costs) (a : ℕ) (p : l<16) :
    envelope C a l=(C.cap a l:ℝ)/1024 := by
  simp only [envelope,min_eq_left (by omega : l≤19),show l-19=0 by omega,pow_zero,mul_one]

lemma Energy.base (W : Energy D E) : 1≤credit E :=
  gain_one (by exact_mod_cast W.big)

lemma Energy.pay (W : Energy D E) (ha : C.valid a=true) (hb : C.valid b=true)
    (pass : Num.spend C a b f h w n q k z=true) :
    ∃ i l r u : ℕ, 128*E<Num.denom h*3^i ∧ k+i≤l+r+2*u ∧
      Num.allowed n (Num.marks n w) q l r=true ∧
      qty C a (l+u)*qty C b (r+u) ≤ (f:ℝ)/256*credit E := by
  rw [Num.spend,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨i,lo,hi⟩ := W.stair pass.1.1
  obtain ⟨j,u,small,rfl,last⟩ := step_index pass.1.2 i
  let y := Num.select z 8 (k+j)
  let l := y%16
  let r := y/16%16
  have hl : l<16 := Nat.mod_lt _ (by decide)
  have hr : r<16 := Nat.mod_lt _ (by decide)
  have g : Num.charge C a b f h (Num.marks n w) n q k j y=true := each pass.2 small
  simp only [Num.charge,Bool.and_eq_true,decide_eq_true_eq] at g
  have sl : k+j≤l+r := g.1.1
  refine ⟨j+2*u,l,r,u,lo,by omega,g.1.2,?_⟩
  have e := g.2
  by_cases t : k+j<13
  · rw [if_pos t] at e
    have r0 := last t
    subst u
    rw [Nat.add_zero,Nat.add_zero,short_qty C a hl,short_qty C b hr]
    by_cases h0 : j=0
    · rw [if_pos h0,decide_eq_true_eq] at e
      have p : (C.value a l:ℝ)*C.value b r*256 ≤ f := by exact_mod_cast e
      exact le_trans (by linarith only [p] : (C.value a l:ℝ)*C.value b r ≤ (f:ℝ)/256)
        (le_mul_of_one_le_right (by positivity) W.base)
    rw [if_neg h0,decide_eq_true_eq] at e
    have v := pay_scale (A:=C.value a l) (B:=C.value b r) (T:=1) (u:=0)
      (by decide) h0 (by simpa only [one_pow,mul_one] using e) (hi (by omega))
    simpa only [Nat.cast_one,div_one,pow_zero,mul_one] using v
  rw [if_neg t,decide_eq_true_eq] at e
  have p := mul_le_mul (qty_tail ha l u) (qty_tail hb r u)
    (qty_nonneg _ _ _) ((qty_nonneg _ _ _).trans (qty_tail ha l u))
  rw [short_env C a hl,short_env C b hr] at p
  exact p.trans (pay_scale (A:=C.cap a l) (B:=C.cap b r) (T:=1024)
    (by decide) (by omega) e (hi (by omega)))
#print axioms Energy.pay

lemma same_word (g : H.word n P=H.word n Q) : P.Same Q 0 n := by
  induction n generalizing P Q with
  | zero => intro i l r;omega
  | succ n ih =>
    intro i l r
    by_cases e : i=0
    · subst i
      apply Fin.ext
      rw [← H.dig n P,← H.dig n Q,g]
    have a : H.word n (move P 1)=H.word n (move Q 1) := by rw [← H.drop,← H.drop,g]
    have h := ih a (i-1) (by omega) (by omega)
    change P.d (1+(i-1))=Q.d (1+(i-1)) at h
    rwa [show 1+(i-1)=i by omega] at h

structure Stem (H : Sky D t) (s : Num.Shelf) (X : Finset (Walk D t))
    (n w a b : ℕ) : Prop where
  long : 12≤n
  lo : a<s.size
  hi : b<s.size
  equal (P : Walk D t) : P∈X → H.word n P=w
  left (P : Walk D t) : P∈X → H.site s P 0=a
  right (P : Walk D t) : P∈X → H.site s P (n-12)=b

variable {X : Finset (Walk D t)}
lemma Stem.leaf (G : Stem H s X n w a b) (W : Energy D E)
    (A : MapOK H s C L R)
    (ok : Num.leaf C (L.color a) (R.color b) w n z=true) :
    (X.card:ℝ) ≤ (Num.select z 16 0:ℝ)/256*credit E := by
  simp only [Num.leaf,Bool.and_eq_true] at ok
  obtain ⟨i,l,r,u,sm,co,yes,qty⟩ := W.pay (A.front.fee G.lo) (A.rear.fee G.hi) ok.2
  apply le_trans _ qty
  apply A.count X 0 n (l+u) (r+u) a b G.lo G.hi G.left G.right
  · intro P p Q y
    exact same_word (H:=H) ((G.equal _ p).trans (G.equal _ y).symm)
  intro P p Q y g
  apply word_unique H.ht
  by_contra bad
  have e := width H ok.1 (G.equal _ p) (G.equal _ y)
  rw [← G.equal _ p] at yes
  have d := spacing W.dry H yes g bad
  exact not_lt_of_ge (le_trans (mul_le_mul_of_nonneg_right d (by positivity)) e)
    (W.gap sm co)
#print axioms Stem.leaf

lemma march_card {α : Type} (S : Finset α) (l : List ℕ) (p : ℕ → α → Prop)
    (fn : ℕ → ℕ → ℕ × ℕ) (z : ℕ) (g : (Num.march fn l z).1<Num.waste)
    (w : ∀ x∈S,∃ i∈l,p i x)
    (step : ∀ i∈l,∀ u,(fn i u).1<Num.waste → ∀ T : Finset α,T⊆S →
      (∀ x∈T,p i x) → (T.card:ℝ)≤((fn i u).1:ℝ)/256*credit E) :
    (S.card:ℝ) ≤ ((Num.march fn l z).1:ℝ)/256*credit E := by
  classical
  induction l generalizing S z with
  | nil =>
    have eq : S=∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨i,hi,_⟩ := w x hx
      exact List.not_mem_nil hi
    simp [eq,Num.march]
  | cons i l ih =>
    simp only [Num.march] at g ⊢
    rw [Nat.cast_add,add_div,add_mul,←card_filter_add_card_filter_not (p i),Nat.cast_add]
    apply add_le_add
    · exact step i List.mem_cons_self z (by omega) _ (filter_subset _ _)
        (fun _ a => (mem_filter.mp a).2)
    apply ih _ _ (by omega)
    · intro x hx
      obtain ⟨a,b⟩ := mem_filter.mp hx
      obtain ⟨j,g,v⟩ := w x a
      exact ⟨j,(List.mem_cons.mp g).resolve_left (by rintro rfl;exact b v),v⟩
    intro j g u hu T t q
    exact step j (List.mem_cons_of_mem i g) u hu _ (t.trans (filter_subset _ _)) q

lemma Stem.next (G : Stem H s X n w a b) (A : MapOK H s C L R)
    {Y : Finset (Walk D t)} (e : ℕ) (he : e∈R.adj b)
    (sub : Y⊆X) (eq : ∀ P∈Y,H.forth s P n=e) :
    Stem H s Y (n+1) (Num.extendArc n w (e%32)) a (e/32) := by
  refine ⟨G.long.trans (Nat.le_succ _),G.lo,(A.rear.info G.hi).2.1 e he,?_,
    fun P p => G.left _ (sub p),?_⟩
  · intro P p
    rw [← eq P p,Num.extendArc,H.rword,G.equal P (sub p),Sky.forth]
    have v := (H.ok _ (P.fr (n+1))).1
    have u := (P.d n).isLt
    rw [show (32*H.site s P (↑n+1-12)+((P.d n).val+4*H.c (P.x (n+1))))%32 =
      ((P.d n).val+4*H.c (P.x (n+1))) by omega]
  intro P p
  rw [← eq P p,Nat.cast_succ]
  exact (MapOK.forward P n).1.symm
#print axioms march_card
#print axioms Stem.next

lemma inject_shift (d : ℤ) : Function.Injective (fun P : Walk D t => move P d) := by
  intro P Q u
  have e := congrArg (fun R => move R (-d)) u
  simpa only [move_sum,add_neg_cancel,move_zero] using e

open Classical in
lemma Stem.prev (G : Stem H s X n w a b) (A : MapOK H s C L R)
    {Y : Finset (Walk D t)} (e : ℕ) (he : e∈L.adj a)
    (sub : Y⊆X) (eq : ∀ P∈Y,H.back s P 0=e) :
    Stem H s (Y.image (fun P => move P (-1))) (n+1) (Num.growL w e) (e/32) b := by
  refine ⟨G.long.trans (Nat.le_succ _),(A.front.info G.lo).2.1 e he,G.hi,?_,?_,?_⟩
  · intro P p
    obtain ⟨Q,q,rfl⟩ := mem_image.mp p
    rw [← eq Q q,Sky.word,move_sum,neg_add_cancel,move_zero,G.equal _ (sub q)]
    have d := (Q.d (-1)).isLt
    have v := (H.ok _ (Q.fr (-1))).1
    simp only [Num.growL,Sky.back,Sky.sector,move,zero_sub,add_zero]
    omega
  · intro P p
    obtain ⟨Q,q,rfl⟩ := mem_image.mp p
    rw [← eq Q q,Sky.site,move_sum,add_zero]
    simpa only [Sky.site,zero_sub] using (MapOK.backward (H:=H) (s:=s) Q 0).1.symm
  intro P p
  obtain ⟨Q,q,rfl⟩ := mem_image.mp p
  rw [Sky.site,move_sum,show -1+(↑(n+1:ℕ)-12:ℤ)=↑n-12 by omega]
  exact G.right Q (sub q)

lemma Stem.dead (G : Stem H s X n w a b)
    (g : Num.contra (Num.wall w) (8*(n+1)) z=true) : X=∅ := by
  apply eq_empty_of_forall_notMem
  intro P p
  rw [← G.equal _ p] at g
  exact contra_ok (by omega) (fun i l => H.wall_pos n P i l) _ g
#print axioms Stem.prev
#print axioms Stem.dead

lemma Stem.tree (G : Stem H s X n w a b) (W : Energy D E)
    (A : MapOK H s C L R)
    (ok : (Num.tree C L R j n w a b z).1<Num.waste) :
    (X.card:ℝ) ≤ ((Num.tree C L R j n w a b z).1:ℝ)/256*credit E := by
  classical
  induction j generalizing n w a b z X with
  | zero => simp [Num.tree] at ok
  | succ j ih =>
    rw [Num.tree] at ok ⊢
    rcases (show z%4=0 ∨ z%4=1 ∨ z%4=2 ∨ z%4=3 by omega) with e|e|e|e
    · simp only [e] at ok ⊢
      split at ok
      · rename_i g
        simp [G.dead g,g]
      exact (lt_irrefl _ ok).elim
    · simp only [e] at ok ⊢
      split at ok
      · rename_i g
        rw [if_pos g]
        exact G.leaf W A g
      exact (lt_irrefl _ ok).elim
    · simp only [e] at ok ⊢
      refine march_card X _ (fun d P => H.forth s P n=d) _ _ ok ?_ ?_
      · intro P p
        exact ⟨_,by rw [← G.right P p];exact A.forth_edge P n,rfl⟩
      intro d hd i g Y sub eq
      exact ih (G.next A _ hd sub eq) g
    simp only [e] at ok ⊢
    refine march_card X _ (fun d P => H.back s P 0=d) _ _ ok ?_ ?_
    · intro P p
      exact ⟨_,by rw [← G.left P p];exact A.back_edge P 0,rfl⟩
    intro d hd i g Y sub eq
    have h := ih (G.prev A _ hd sub eq) g
    rw [card_image_of_injective Y (inject_shift (-1))] at h
    exact h
#print axioms Stem.tree
end PowerEight.Fan.Arc
