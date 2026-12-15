import Separation
import Eliminate
import Network
import ArcNum

namespace PowerEight.Fan.Arc
open Real
variable {a x y : ℝ} {E : ℕ}

/-- Normalized scale for the angular counting problem. -/
noncomputable def credit (x : ℝ) := 35 * √x / (15800000 * log (4*x))

lemma log_large (h : 250000000000000 ≤ x) : 33 ≤ log (4*x) := by
  have e := log_le_log (show (0:ℝ)<2^49 by positivity)
    (show (2:ℝ)^49 ≤ 4*x by norm_num;linarith)
  rw [log_pow] at e
  push_cast at e
  linarith [log_two_gt_d9]

lemma ratio (p : 0<x) (q : x≤y) :
    log y * √x ≤ log x * √x + 2 * (√y - √x) := by
  have h := (show 0<y from p.trans_le q)
  have e := log_le_sub_one_of_pos (show 0<√y / √x by positivity)
  rw [log_div (by positivity) (by positivity),log_sqrt h.le,log_sqrt p.le] at e
  have v := mul_le_mul_of_nonneg_right e (sqrt_nonneg x)
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ (by positivity)] at v
  linarith

lemma credit_mono (h : 250000000000000 ≤ x) (q : x≤y) :
    credit x ≤ credit y := by
  have p : 0<x := by linarith
  have a := log_large h
  have b := log_large (h.trans q)
  unfold credit
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  have r := ratio (show 0<4*x by positivity) (by linarith : 4*x≤4*y)
  rw [sqrt_mul (by norm_num : (0:ℝ)≤4),sqrt_mul (by norm_num : (0:ℝ)≤4)] at r
  norm_num at r
  nlinarith only [r,mul_nonneg (sub_nonneg.mpr (sqrt_le_sqrt q))
    (sub_nonneg.mpr (show 2≤log (4*x) by linarith))]

lemma chord (u : 1≤a) (v : a≤3) :
    (2+a)/3*(34.4+a/2) ≤ 35*√a := by
  have h : 1+0.365*(a-1)≤√a := by
    apply le_sqrt (by linarith) (by linarith) |>.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr v)]
  nlinarith [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr v)]

lemma tilt (b : ℝ) (hb : 34≤b) (k : ℕ) :
    (5/3:ℝ)^k * (b+1.1*k) ≤ (1.73:ℝ)^k * b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,pow_succ,pow_succ,mul_right_comm _ 1.73]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ)≤1.73))
    have pos : 0≤(5/3:ℝ)^k := by positivity
    nlinarith only [pos,mul_le_mul_of_nonneg_left hb pos,
      mul_nonneg pos (Nat.cast_nonneg (α:=ℝ) k)]
#print axioms credit_mono
#print axioms chord
#print axioms tilt

lemma log_top (k : ℕ) (u : 1≤a) :
    log (4*(250000000000000*3^k*a)) ≤ 34.4+a/2+1.1*k := by
  have p : 0<a := by linarith
  have b := log_le_log (show (0:ℝ)<2000000000000000 by norm_num)
    (show (2000000000000000:ℝ)≤2^51 by norm_num)
  rw [log_pow] at b
  have t : log 2000000000000000 ≤ 35.4 := by
    push_cast at b
    linarith only [b,log_two_lt_d9]
  rw [show 4*(250000000000000*3^k*a)=2000000000000000*3^k*(a/2) by ring,
    log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),log_pow]
  have e := log_le_sub_one_of_pos (by positivity : 0<a/2)
  linarith only [e,t,mul_le_mul_of_nonneg_left log_three_lt_d9.le (Nat.cast_nonneg (α:=ℝ) k)]

lemma gain (k : ℕ) (u : 1≤a) (v : a≤3)
    (h : 250000000000000*3^k*a ≤ x) :
    (5/3:ℝ)^k * ((2+a)/3) ≤ credit x := by
  have p : 0<a := by linarith
  have lo : 250000000000000 ≤ 250000000000000*3^k*a := by
    have e := one_le_pow₀ (by norm_num : (1:ℝ)≤3) (n:=k)
    nlinarith [mul_le_mul e u (by linarith) (by positivity)]
  apply le_trans _ (credit_mono lo h)
  unfold credit
  have b := log_large lo
  apply (le_div_iff₀ (by linarith)).mpr
  have f := tilt (34.4+a/2) (by linarith) k
  have g := mul_le_mul_of_nonneg_left (log_top k u)
    (show 0≤(5/3:ℝ)^k by positivity)
  have r := mul_le_mul_of_nonneg_right (g.trans f) (by positivity : 0≤(2+a)/3)
  have s := mul_le_mul_of_nonneg_left (chord u v) (show 0≤(1.73:ℝ)^k by positivity)
  have y : 15800000*1.73^k*√a ≤ √(250000000000000*3^k*a) := by
    rw [sqrt_mul (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _)
    apply (le_sqrt (by positivity) (by positivity)).mpr
    rw [mul_pow,← pow_mul,mul_comm k,pow_mul]
    exact mul_le_mul (by norm_num) (pow_le_pow_left₀ (by positivity) (by norm_num) _)
      (by positivity) (by norm_num)
  linarith only [r,s,y]

lemma gain_one (h : 250000000000000 ≤ x) : 1≤credit x := by
  simpa [show ((2:ℝ)+1)/3=1 by norm_num] using gain (x:=x) 0 (a:=1) le_rfl (by norm_num) (by simpa using h)
#print axioms gain_one
end PowerEight.Fan.Arc

open Finset
namespace PowerEight.Fan.Arc
open Mirror PowerEight.Fan.Bound FanPrime Lane.Weave
variable {m t i j : ℤ} {P Q : Walk m t}

/-- A consistent sector assignment, chosen once for every frame. -/
structure Sky (m t : ℤ) where
  ht : t%3≠0
  c : Vec → ℕ
  ok (v) : Fr m t v → c v<8 ∧ InCone v (regions (c v))

def move (P : Walk m t) (j : ℤ) : Walk m t :=
  ⟨fun i => P.x (j+i),fun i => P.d (j+i),fun i => P.fr _,fun i => by
    rw [← add_assoc];exact P.move _⟩

lemma move_sum (P : Walk m t) (i j : ℤ) : move (move P i) j=move P (i+j) := by
  simp only [move,add_assoc]

lemma move_zero (P : Walk m t) : move P 0=P := by
  simp only [move,zero_add]

lemma word_unique (ht : t%3≠0) (e : P.x 0=Q.x 0) : P=Q := by
  have next (j) (h : P.x j=Q.x j) : P.d j=Q.d j ∧ P.x (j+1)=Q.x (j+1) := by
    apply right_unique ht (P.fr _) (P.fr _) (Q.fr _) (P.move _)
    rw [h];exact Q.move _
  have prev (j) (h : P.x (j+1)=Q.x (j+1)) : P.x j=Q.x j := by
    refine (left_unique (j:=Q.d j) ht (P.fr _) (P.fr _) (Q.fr _) (P.move _) ?_).2
    rw [h];exact Q.move _
  have H : ∀ j, P.x j=Q.x j := by
    intro j
    rcases le_total 0 j with a|a
    · induction j,a using Int.leInduction with
      | base => exact e
      | succ j _ ih => exact (next _ ih).2
    have aux (k : ℤ) (b : 0≤k) : P.x (-k)=Q.x (-k) := by
      induction k,b using Int.leInduction with
      | base => simpa using e
      | succ k _ ih => exact prev _ (by rwa [show -(k+1)+1= -k by omega])
    simpa using aux (-j) (by omega)
  have x := funext H
  have d := funext (fun j => (next j (H j)).1)
  cases P;cases Q;congr

lemma walks_finite (ht : t%3≠0) : Finite (Walk m t) := by
  let B := Set.Icc (-m) m
  let z : Walk m t → B × B × B := fun P => by
    have h (u : ℤ) (e : u^2 ≤ m) : u ∈ B := by
      have a := Int.le_self_sq u
      have b := Int.le_self_sq (-u)
      rw [neg_sq] at b
      exact ⟨by omega,by omega⟩
    have n := (P.fr 0).norm
    have a := sq_nonneg (P.x 0).x
    have b := sq_nonneg (P.x 0).y
    have c := sq_nonneg (P.x 0).z
    exact (⟨_,h (P.x 0).x (by omega)⟩,⟨_,h (P.x 0).y (by omega)⟩,⟨_,h (P.x 0).z (by omega)⟩)
  have _ : Finite B := Set.finite_Icc _ _
  apply Finite.of_injective z
  intro P Q e
  simp only [z,Prod.mk.injEq] at e
  apply word_unique ht
  have aux : ∀ v w : Vec, v.x=w.x → v.y=w.y → v.z=w.z → v=w := by
    rintro ⟨a,b,c⟩ ⟨u,v,w⟩ r s t
    exact Vec.mk.injEq .. |>.mpr ⟨r,s,t⟩
  exact aux _ _ (congrArg Subtype.val e.1) (congrArg Subtype.val e.2.1) (congrArg Subtype.val e.2.2)

lemma flat (ht : t%3≠0) (r : Walk m t → ℕ)
    (h : ∀ P, r P ≤ r (move P 1)) (P : Walk m t) : r P=r (move P 1) := by
  classical
  let _ := walks_finite (m:=m) ht
  let _ := Fintype.ofFinite (Walk m t)
  let e : Equiv (Walk m t) (Walk m t) :=
    ⟨fun P => move P 1,fun P => move P (-1),by intro P;simp [move_sum,move_zero],
      by intro P;simp [move_sum,move_zero]⟩
  have g : ∑ Q, r (move Q 1)=∑ Q, r Q := Equiv.sum_comp e r
  apply (h P).eq_or_lt.resolve_right
  intro a
  exact (ne_of_lt (Finset.sum_lt_sum (s:=Finset.univ) (fun y _ => h y)
    ⟨P,Finset.mem_univ _,a⟩)) g.symm
#print axioms flat

namespace Sky
variable (H : Sky m t)
def sector (P : Walk m t) := H.c (P.x 0)

lemma lt (P : Walk m t) : H.sector P<8 := (H.ok _ (P.fr _)).1
lemma inside (P : Walk m t) : InCone (P.x 0) (regions (H.sector P)) :=
  (H.ok _ (P.fr _)).2

lemma goes (P : Walk m t) : forward (P.d 0) (P.x 0) ((move P 1).x 0) := P.move 0

def word : ℕ → Walk m t → ℕ
  | 0,P => H.sector P
  | n+1,P => H.sector P+8*((P.d 0).val+4*word n (move P 1))

lemma head (n : ℕ) (P : Walk m t) : H.word n P%8=H.sector P := by
  have h := H.lt P
  cases n <;> rw [word] <;> omega

lemma dig (n : ℕ) (P : Walk m t) : H.word (n+1) P/8%4=(P.d 0).val := by
  have h := H.lt P
  have j := (P.d 0).isLt
  rw [word];omega

lemma drop (n : ℕ) (P : Walk m t) :
    H.word (n+1) P/32=H.word n (move P 1) := by
  have h := H.lt P
  have j := (P.d 0).isLt
  rw [word];omega

lemma lt3 (n : ℕ) (P : Walk m t) : H.word n P/8%4≠3 := by
  cases n with
  | zero => rw [word];have := H.lt P;omega
  | succ n => rw [dig];omega

lemma wall_pos (n : ℕ) (P : Walk m t) (i : ℕ) (h : i<8*(n+1)) :
    0<dot (V (Num.wall (H.word n P) i)) (P.x 0) := by
  suffices ∀ j≤n,0<dot (V (Num.arcFace (i%8) j (H.word n P))) (P.x 0) from
    this (i/8) (by omega)
  intro j l
  clear h
  induction j generalizing n P with
  | zero =>
    rw [Num.arcFace,head]
    exact face_ok (H.lt P) (H.inside P) _
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Num.arcFace,dig,drop,plane_change,trit,
        show act (tr3 (P.d 0).val) (P.x 0)=sm 3 ((move P 1).x 0) from goes P,dot_right]
      exact mul_pos (by decide) (ih n (move P 1) (by omega))

lemma extend (n : ℕ) (P : Walk m t) :
    ∃ e∈Num.arcs (H.word n P/32^n), Num.extendArc n (H.word n P) e=H.word (n+1) P := by
  induction n generalizing P with
  | zero =>
    refine ⟨(P.d 0).val+4*H.sector (move P 1),?_,?_⟩
    · rw [word,pow_zero,Nat.div_one]
      exact List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (P.d 0).isLt,List.mem_map.mpr ⟨_,
        one_step (H.lt _) (H.lt _) (H.inside _) (H.inside _) (goes P),rfl⟩⟩
    simp only [word,Num.extendArc,pow_zero,mul_one]
  | succ n ih =>
    obtain ⟨e,w,g⟩ := ih (move P 1)
    refine ⟨e,?_,?_⟩
    · rw [pow_succ',←Nat.div_div_eq_div_mul,drop]
      exact w
    unfold Num.extendArc at g ⊢
    rw [word,word,← g,pow_succ]
    ring
#print axioms extend
#print axioms wall_pos

def Fits (s : Num.Shelf) (n : ℕ) := ∀ P : Walk m t,s.has (H.word n P)=true

theorem seed {s : Num.Shelf} (h : ∀ i : Fin 8,s.has i.val=true) : H.Fits s 0 :=
  fun P => h ⟨_,H.lt P⟩

theorem hop {s u : Num.Shelf} {z : ℕ → ℕ} {n : ℕ} (g : H.Fits s n) (sz : 0<s.size)
    (c : Num.Slice (Num.hop n s u z) 0 s.size) : H.Fits u (n+1) := by
  let r := fun P => s.rank (s.find (H.word n P))
  have aux (P : Walk m t) : r P<r (move P 1) ∨
      r P=r (move P 1) ∧ u.has (H.word (n+1) P)=true := by
    have h := c (s.find (H.word n P)) (Nat.mod_lt _ sz)
    have q : s.item (s.find (H.word n P))=H.word n P := eq_of_beq (g P)
    have e := beq_eq_false_iff_ne.mpr (H.lt3 n P)
    simp only [Nat.zero_add,Num.hop,q,e,Bool.false_or] at h
    obtain ⟨i,b,j⟩ := H.extend n P
    obtain ⟨k,v⟩ := along_mem h b
    simp only [Num.checkArc,j,drop,g (move P 1),Bool.not_true,
      Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at v
    apply v.resolve_right
    exact contra_ok (by omega) (fun i l => H.wall_pos (n+1) P i l) _
  have monotone (P : Walk m t) : r P ≤ r (move P 1) :=
    (aux P).elim le_of_lt (fun q => q.1.le)
  intro P
  exact ((aux P).resolve_left (not_lt.mpr (Arc.flat H.ht r monotone P).ge)).2
#print axioms hop
end Sky
end PowerEight.Fan.Arc

namespace PowerEight.Fan.Arc
open Finset Mirror FanPrime Lane.Weave
variable {m t : ℤ} {C : Num.Costs} {q k : ℕ}
noncomputable def qty (C : Num.Costs) (q k : ℕ) :=
  (C.value q (min k 19):ℝ)*(5/3:ℝ)^(k-19)

noncomputable def envelope (C : Num.Costs) (q k : ℕ) :=
  (C.cap q (min k 19):ℝ)/1024*(5/3:ℝ)^(k-19)

lemma qty_nonneg (C : Num.Costs) (q k : ℕ) : 0 ≤ qty C q k := by
  unfold qty;positivity

lemma qty_first (h : C.valid q=true) : 1 ≤ qty C q 0 := by
  simp only [Num.Costs.valid,Bool.and_eq_true,decide_eq_true_eq] at h
  simpa [qty] using (show (1:ℝ)≤C.value q 0 by exact_mod_cast h.1.2.1)

lemma qty_step (h : C.valid q=true) (k : ℕ) :
    ((C.children q).map (fun i => qty C i k)).sum ≤ qty C q (k+1) := by
  simp only [Num.Costs.valid,Bool.and_eq_true,decide_eq_true_eq] at h
  simp only [qty,List.sum_map_mul_right]
  have cast (n) : ((C.children q).map (fun i => (C.value i n:ℝ))).sum=(C.sum q n:ℝ) := by
    rw [Num.Costs.sum,Nat.cast_list_sum,List.map_map];rfl
  rw [cast]
  rcases lt_or_ge k 19 with l|l
  · rw [min_eq_left l.le,min_eq_left l,show k-19=0 by omega,show k+1-19=0 by omega]
    simp only [pow_zero,mul_one]
    have t : C.sum q k ≤ C.value q (k+1) := (of_decide_eq_true (each h.2 l)).1
    exact_mod_cast t
  rw [min_eq_right l,min_eq_right (by omega : 19≤k+1),show k+1-19=(k-19)+1 by omega,
    pow_succ',←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have e : (3:ℝ)*C.sum q 19 ≤ 5*C.value q 19 := by exact_mod_cast h.1.2.2.1
  linarith

lemma qty_cover (h : C.valid q=true) (k : ℕ) : qty C q k ≤ envelope C q k := by
  simp only [Num.Costs.valid,Bool.and_eq_true,decide_eq_true_eq] at h
  have j : 1024*C.value q (min k 19) ≤ C.cap q (min k 19) := by
    rcases lt_or_ge k 19 with l|l
    · rw [min_eq_left l.le]
      exact (of_decide_eq_true (each h.2 l)).2.1
    rw [min_eq_right l]
    exact h.1.2.2.2
  unfold qty envelope
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<1024)).mpr
  rw [mul_comm]
  exact_mod_cast j

lemma env_step (h : C.valid q=true) (k : ℕ) :
    envelope C q (k+1) ≤ envelope C q k*(5/3:ℝ) := by
  simp only [Num.Costs.valid,Bool.and_eq_true,decide_eq_true_eq] at h
  unfold envelope
  rcases lt_or_ge k 19 with l|l
  · rw [min_eq_left l.le,min_eq_left l,show k-19=0 by omega,show k+1-19=0 by omega]
    have t : (3:ℝ)*C.cap q (k+1) ≤ 5*C.cap q k := by
      exact_mod_cast (of_decide_eq_true (each h.2 l)).2.2
    linarith
  rw [min_eq_right l,min_eq_right (by omega : 19≤k+1),show k+1-19=(k-19)+1 by omega,
    pow_succ,mul_assoc]

lemma qty_tail (h : C.valid q=true) (k r : ℕ) :
    qty C q (k+r) ≤ envelope C q k*(5/3:ℝ)^r := by
  apply le_trans (qty_cover h _)
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← add_assoc,pow_succ,← mul_assoc]
    exact (env_step h _).trans (mul_le_mul_of_nonneg_right ih (by norm_num))
#print axioms qty_step
#print axioms qty_tail

structure Normal (C : Num.Costs) (G : Num.Net) (N : ℕ) : Prop where
  valid : Num.Slice C.valid 0 C.size
  ok : Num.Slice (G.valid C N) 0 N

namespace Normal
variable {G : Num.Net} {N : ℕ}
variable (h : Normal C G N)
include h

lemma info (l : q<N) :
    G.color q < C.size ∧ (∀ i ∈ G.adj q,i/32<N) ∧
    (G.adj q).map (fun e => G.color (e/32))=C.children (G.color q) := by
  have t := h.ok q l
  simp only [zero_add,Num.Net.valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at t
  exact ⟨t.1.1,t.1.2,t.2⟩

lemma fee (l : q<N) : C.valid (G.color q)=true := by
  simpa only [zero_add] using h.valid _ (h.info l).1

lemma start (l : q<N) : 1 ≤ qty C (G.color q) 0 :=
  qty_first (h.fee l)

lemma step (l : q<N) (k : ℕ) :
    ((G.adj q).map (fun e => qty C (G.color (e/32)) k)).sum ≤
    qty C (G.color q) (k+1) := by
  have a := qty_step (h.fee l) k
  rw [← (h.info l).2.2,List.map_map] at a
  exact a
end Normal

/-- A cover may repeat an index. The sum over the list is still an upper bound. -/
lemma cover_card {α : Type} (S : Finset α) (l : List ℕ) (p : ℕ → α → Prop)
    (f : ℕ → ℝ) (w : ∀ x∈S,∃ i∈l,p i x)
    (step : ∀ i∈l,∀ T : Finset α,T⊆S → (∀ x∈T,p i x) → (T.card:ℝ)≤f i) :
    (S.card:ℝ) ≤ (l.map f).sum := by
  classical
  induction l generalizing S with
  | nil =>
    have eq : S=∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨i,hi,_⟩ := w x hx
      exact List.not_mem_nil hi
    simp [eq]
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,←card_filter_add_card_filter_not (p i),Nat.cast_add]
    apply add_le_add
    · exact step i List.mem_cons_self _ (filter_subset _ _) (fun _ a => (mem_filter.mp a).2)
    apply ih
    · intro x hx
      obtain ⟨a,b⟩ := mem_filter.mp hx
      obtain ⟨j,g,v⟩ := w x a
      exact ⟨j,(List.mem_cons.mp g).resolve_left (by rintro rfl;exact b v),v⟩
    intro j g T t q
    exact step j (List.mem_cons_of_mem i g) _ (t.trans (filter_subset _ _)) q
#print axioms cover_card

namespace Sky
variable (H : Sky m t)

lemma last (n : ℕ) (P : Walk m t) :
    H.word n P/32^n=H.c (P.x n) := by
  induction n generalizing P with
  | zero => simp [word,sector]
  | succ n ih =>
    rw [pow_succ',←Nat.div_div_eq_div_mul,drop,ih]
    simp only [move,Nat.cast_succ]
    rw [add_comm (1:ℤ)]

lemma bound (n : ℕ) (P : Walk m t) : H.word n P<8*32^n := by
  rw [← Nat.div_lt_iff_lt_mul (by positivity),last]
  exact (H.ok _ (P.fr n)).1

lemma rword (n : ℕ) (P : Walk m t) :
    H.word (n+1) P = H.word n P+8*32^n*((P.d n).val+4*H.c (P.x (↑n+1))) := by
  induction n generalizing P with
  | zero => simp [word,move,sector]
  | succ n ih =>
    rw [word,ih,pow_succ]
    conv_rhs => rw [word]
    simp only [move,Nat.cast_succ]
    rw [show (1:ℤ)+n=↑n+1 by omega,show (1:ℤ)+(↑n+1)=↑n+1+1 by omega]
    ring

lemma take (n : ℕ) (P : Walk m t) :
    H.word (n+1) P%(8*32^n) = H.word n P := by
  rw [rword,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (H.bound n P)]

lemma last_symbol (n : ℕ) (P : Walk m t) :
    H.word (n+1) P/(8*32^n)=(P.d n).val+4*H.c (P.x (↑n+1)) := by
  rw [rword,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (H.bound n P),zero_add]

def site (s : Num.Shelf) (P : Walk m t) (a : ℤ) :=
  s.find (H.word 12 (move P a))

def back (s : Num.Shelf) (P : Walk m t) (a : ℤ) :=
  32*H.site s P (a-1)+((P.d (a-1)).val+4*H.c (P.x (a-1)))

def forth (s : Num.Shelf) (P : Walk m t) (b : ℤ) :=
  32*H.site s P (b+1-12)+((P.d b).val+4*H.c (P.x (b+1)))

end Sky

structure MapOK (H : Sky m t) (s : Num.Shelf) (C : Num.Costs) (L R : Num.Net) : Prop where
  size : 0<s.size
  front : Normal C L s.size
  rear : Normal C R s.size
  fits : H.Fits s 12
  back_edge (P : Walk m t) (a : ℤ) : H.back s P a ∈ L.adj (H.site s P a)
  forth_edge (P : Walk m t) (b : ℤ) : H.forth s P b ∈ R.adj (H.site s P (b-12))

variable {s u : Num.Shelf} {L R : Num.Net} {H : Sky m t}
namespace MapOK

theorem check (f : H.Fits s 12) (g : H.Fits u 13) (small : 0<s.size) (pos : 0<u.size)
    (a : Normal C L s.size) (b : Normal C R s.size)
    (c : Num.Slice (Num.lanes s u L R) 0 u.size) :
    MapOK H s C L R := by
  have pair (P : Walk m t) :
      32*s.find (H.word 12 P)+((P.d 0).val+4*H.sector P)∈L.adj (s.find (H.word 12 (move P 1))) ∧
      32*s.find (H.word 12 (move P 1))+((P.d 12).val+4*H.c (P.x (12+1)))∈R.adj (s.find (H.word 12 P)) := by
    have eq : u.item (u.find (H.word 13 P))=H.word 13 P := eq_of_beq (g P)
    have z := c (u.find (H.word 13 P)) (Nat.mod_lt _ pos)
    have d := H.drop 12 P
    have h := H.head 13 P
    have r := H.dig 12 P
    have t := H.take 12 P
    have v := H.last_symbol 12 P
    change H.word 13 P/32=_ at d
    change H.word 13 P/8%4=_ at r
    change H.word 13 P%(8*32^12)=_ at t
    change H.word 13 P/(8*32^12)=(P.d 12).val+4*H.c (P.x (12+1)) at v
    have neq := beq_eq_false_iff_ne.mpr (ne_of_lt (P.d 0).isLt)
    simp only [zero_add,Num.lanes,eq,neq,Bool.false_or,decide_eq_true_eq,d,t,h,r,v] at z
    exact z
  refine ⟨small,a,b,f,?_,?_⟩
  · intro P i
    have v := (pair (move P (i-1))).1
    rw [move_sum,sub_add_cancel] at v
    simpa only [Sky.back,Sky.site,Sky.sector,move,add_zero] using v
  intro P i
  have v := (pair (move P (i-12))).2
  rw [move_sum,show i-12+1=i+1-12 by omega] at v
  simpa only [Sky.forth,Sky.site,move,show i-12+(12+1)=i+1 by omega,sub_add_cancel] using v

lemma backward (P : Walk m t) (i : ℤ) :
    H.back s P i/32=H.site s P (i-1) ∧ H.back s P i%4=(P.d (i-1)).val := by
  have h := (H.ok _ (P.fr (i-1))).1
  have d := (P.d (i-1)).isLt
  unfold Sky.back;omega

lemma forward (P : Walk m t) (i : ℤ) :
    H.forth s P i/32=H.site s P (i+1-12) ∧ H.forth s P i%4=(P.d i).val := by
  have h := (H.ok _ (P.fr (i+1))).1
  have d := (P.d i).isLt
  unfold Sky.forth;omega
#print axioms check

def Together (X : Finset (Walk m t)) (a b : ℤ) :=
  ∀ P∈X,∀ Q∈X,P.Same Q a b

def SplitApart (X : Finset (Walk m t)) (a b : ℤ) :=
  ∀ P∈X,∀ Q∈X,P.Same Q a b → P=Q

variable (A : MapOK H s C L R)
include A

lemma right_count (X : Finset (Walk m t)) (a b : ℤ) (j q : ℕ)
    (bd : q<s.size) (z : ∀ P∈X,H.site s P (b-12)=q)
    (u : Together X a b) (v : SplitApart X a (b+j)) :
    (X.card:ℝ) ≤ qty C (R.color q) j := by
  induction j generalizing X b q with
  | zero =>
    have h : X.card≤1 := by
      apply card_le_one.mpr
      intro P i Q k
      apply v P i Q k
      simpa using u P i Q k
    exact le_trans (by exact_mod_cast h : (X.card:ℝ)≤1) (A.rear.start bd)
  | succ j ih =>
    refine le_trans ?_ (A.rear.step bd j)
    apply cover_card X _ (fun e P => H.forth s P b=e)
    · intro P h
      exact ⟨_,by rw [← z P h];exact A.forth_edge P b,rfl⟩
    intro e he Y h f
    have key (P) (p : P∈Y) : H.site s P (b+1-12)=e/32 := by
      rw [← f P p];exact (forward P b).1.symm
    apply ih Y (b+1) _ ((A.rear.info bd).2.1 _ he) key
    · intro P p Q o i l r
      rcases lt_or_ge i b with h'|h'
      · exact u P (h p) Q (h o) i l h'
      rw [show i=b by omega]
      apply Fin.ext
      rw [← (forward (H:=H) (s:=s) P b).2,← (forward (H:=H) (s:=s) Q b).2,f P p,f Q o]
    intro P p Q o g
    apply v P (h p) Q (h o)
    rw [show b+↑(j+1:ℕ)=b+1+j by omega]
    exact g

lemma count (X : Finset (Walk m t)) (a b : ℤ) (i j q r : ℕ)
    (lo : q<s.size) (hi : r<s.size) (y : ∀ P∈X,H.site s P a=q)
    (z : ∀ P∈X,H.site s P (b-12)=r)
    (u : Together X a b) (v : SplitApart X (a-i) (b+j)) :
    (X.card:ℝ) ≤ qty C (L.color q) i * qty C (R.color r) j := by
  induction i generalizing X a q with
  | zero =>
    simp only [Nat.cast_zero,sub_zero] at v
    apply (A.right_count X a b j r hi z u v).trans
    exact le_mul_of_one_le_left (qty_nonneg _ _ _) (A.front.start lo)
  | succ i ih =>
    have h := mul_le_mul_of_nonneg_right (A.front.step lo i) (qty_nonneg C (R.color r) j)
    rw [← List.sum_map_mul_right] at h
    refine le_trans ?_ h
    apply cover_card X _ (fun e P => H.back s P a=e)
    · intro P p
      exact ⟨_,by rw [← y P p];exact A.back_edge P a,rfl⟩
    intro e he Y l f
    have key (P) (p : P∈Y) : H.site s P (a-1)=e/32 := by
      rw [← f P p];exact (backward P a).1.symm
    apply ih Y (a-1) _ ((A.front.info lo).2.1 _ he) key (fun P p => z P (l p))
    · intro P p Q o k left right
      rcases lt_or_ge k a with e'|e'
      · rw [show k=a-1 by omega]
        apply Fin.ext
        rw [← (backward (H:=H) (s:=s) P a).2,← (backward (H:=H) (s:=s) Q a).2,f P p,f Q o]
      exact u P (l p) Q (l o) _ e' right
    intro P p Q o g
    apply v P (l p) Q (l o)
    rw [show a-↑(i+1:ℕ)=a-1-i by omega]
    exact g
#print axioms count
end MapOK
end PowerEight.Fan.Arc
