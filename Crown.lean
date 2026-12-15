import Sprout
import Account
import Third
import Residual
namespace PowerEight.Fan.Arc
open Real Finset Mirror FanPrime Lane.Weave
variable {D E n w z k q h i l r a b : ℕ} {t : ℤ}
variable {C : Num.Costs} {L R : Num.Net} {s : Num.Shelf} {H : Sky D t}

def costAt (s : Num.Shelf) (f : ℕ → ℝ) (q : ℕ) := (Num.mult (s.item q%8):ℝ) * f q

lemma bill_sum (W : Energy D E) (T : Num.Bill s L R C i n b)
    (f : ℕ → ℝ) (bound : ∀ q < s.size,∀ z,Num.estimate s L R C q z<Num.waste →
      f q≤(Num.estimate s L R C q z:ℝ)/256*credit E)
    (size : i+n ≤ s.size) :
    ∑ j∈range n,costAt s f (i+j) ≤ (b:ℝ)/256*credit E := by
  have p : 0≤credit E := le_trans zero_le_one W.base
  induction T with
  | slot q b z h =>
    simp only [sum_range_one,add_zero,costAt]
    simp only [Num.payable,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    rcases h with h|⟨lo,hi⟩
    · rw [h,Nat.cast_zero,zero_mul]
      positivity
    have a := mul_le_mul_of_nonneg_left (bound q (by omega) z lo)
      (Nat.cast_nonneg (α:=ℝ) (Num.mult (s.item q%8)))
    refine a.trans ?_
    rw [← mul_assoc,← mul_div_assoc]
    apply mul_le_mul_of_nonneg_right _ p
    exact div_le_div_of_nonneg_right (by exact_mod_cast hi) (by norm_num)
  | @join i n x m y a b ha hb =>
    rw [sum_range_add,Nat.cast_add,add_div,add_mul]
    apply add_le_add (ha (by omega))
    simp only [← Nat.add_assoc]
    exact hb (by omega)
#print axioms bill_sum

lemma cover_union {α : Type} (X : Finset α) (S : ℕ → Finset α) (n : ℕ)
    (h : ∀ x∈X,∃ i<n,x∈S i) :
    (X.card:ℝ) ≤ ∑ i∈range n, ((S i).card:ℝ) := by
  classical
  have e : X⊆(range n).biUnion S := by
    intro x a
    obtain ⟨i,l,b⟩ := h x a
    exact mem_biUnion.mpr ⟨i,mem_range.mpr l,b⟩
  have w := le_trans (card_le_card e) (card_biUnion_le)
  exact_mod_cast w
#print axioms cover_union

def rep : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 2
  | _ => 4

def changeSector : ℕ → Vec → Vec
  | 3 => Mirror.rev true
  | 5 => Mirror.rev false
  | 6 => Mirror.rev true
  | 7 => Mirror.rev true ∘ Mirror.rev false
  | _ => id

lemma bij_change (i : ℕ) : Function.Injective (changeSector i) := by
  have h (x) : Function.Injective (Mirror.rev x) := Function.LeftInverse.injective (rev_rev x)
  unfold changeSector
  split
  · exact h _
  · exact h _
  · exact h _
  · exact (h _).comp (h _)
  exact Function.injective_id

lemma fr_change (i : ℕ) {v : Vec} (g : Fr D t v) : Fr D t (changeSector i v) := by
  unfold changeSector
  split
  · exact fr_rev _ g
  · exact fr_rev _ g
  · exact fr_rev _ g
  · exact fr_rev _ (fr_rev _ g)
  exact g

lemma move_inside {i : ℕ} (hi : i<8) {v : Vec} (g : InCone v (regions i)) :
    InCone (changeSector i v) (regions (rep i)) := by
  interval_cases i <;> try exact g
  all_goals
    simp only [changeSector,rep,regions,cons_iff,in_nil,and_true,Function.comp_apply,
      Mirror.rev,Bool.false_eq_true,↓reduceIte,dot] at g ⊢
    omega
#print axioms move_inside

lemma day (D : ℕ) (t : ℤ) (ht : t%3≠0) (bad : AllBad D t) :
    ∃ H : ℕ → Sky D t, ∀ i<8,∀ v,Fr D t v → InCone v (regions i) → (H i).c v=i := by
  classical
  have h (i : ℕ) (v : Vec) : ∃ c : ℕ, Fr D t v →
      (c<8 ∧ InCone v (regions c)) ∧ (i<8 → InCone v (regions i) → c=i) := by
    by_cases hv : Fr D t v
    · by_cases p : i<8 ∧ InCone v (regions i)
      · exact ⟨i,fun _ => ⟨p,fun _ _ => rfl⟩⟩
      obtain ⟨j,u⟩ := region_bad (bad v hv)
      exact ⟨j,fun _ => ⟨⟨j.isLt,u⟩,fun a b => (p ⟨a,b⟩).elim⟩⟩
    exact ⟨0,fun a => (hv a).elim⟩
  choose c hc using h
  exact ⟨fun i => ⟨ht,c i,fun v hv => (hc i v hv).1⟩,fun i hi v a b => (hc i v a).2 hi b⟩
#print axioms day

lemma sum_reps {x : ℕ} (h : x<8) (y : ℝ) :
    ∑ i∈range 8,(if x=rep i then y else 0)=(Num.mult x:ℝ)*y := by
  interval_cases x <;> norm_num [sum_range_succ,rep,Num.mult] <;> ring
#print axioms sum_reps

def Seats (H : ℕ → Sky D t) (s : Num.Shelf) (Y : Finset (Walk D t)) (q : ℕ) :=
  Y.filter (fun P => (H (s.item q%8)).site s P 0=q)

lemma seat_stem (H : ℕ → Sky D t) (Y : Finset (Walk D t))
    (A : ∀ c,MapOK (H c) s C L R) (g : q < s.size) :
    Stem (H (s.item q%8)) s (Seats H s Y q) 12 (s.item q) q q := by
  let h := H (s.item q%8)
  have e (P : Walk D t) (p : P∈Seats H s Y q) : h.site s P 0=q := (mem_filter.mp p).2
  refine ⟨le_rfl,g,g,?_,e,?_⟩
  · intro P p
    have a := e P p
    rw [Sky.site,move_zero] at a
    have k : s.item (s.find (h.word 12 P))=h.word 12 P := eq_of_beq ((A _).fits P)
    rw [a] at k
    exact k.symm
  intro P p
  rw [show ((12:ℕ):ℤ)-12=0 by decide]
  exact e P p

lemma bound_part (H : ℕ → Sky D t)
    (good : ∀ i<8,∀ v,Fr D t v → InCone v (regions i) → (H i).c v=i)
    (A : ∀ c,MapOK (H c) s C L R)
    (Y : Finset (Walk D t)) (all : ∀ P,P∈Y)
    (X : Finset Vec) (fr : ∀ v∈X,Fr D t v)
    {i : ℕ} (hi : i<8) (reg : ∀ v∈X,InCone v (regions i)) :
    (X.card:ℝ) ≤ ∑ q∈range s.size,
      (if s.item q%8=rep i then ((Seats H s Y q).card:ℝ) else 0) := by
  classical
  let F := fun q => if s.item q%8=rep i then (Seats H s Y q).image (fun P => P.x 0) else ∅
  rw [←card_image_of_injective X (bij_change i)]
  refine le_trans (cover_union _ F s.size ?_) ?_
  · intro v hv
    obtain ⟨x,xm,rfl⟩ := mem_image.mp hv
    let h := H (rep i)
    have g := fr_change i (fr _ xm)
    obtain ⟨P,u⟩ := exists_walk h.ht g
    let q := h.site s P 0
    have lo : q < s.size := Nat.mod_lt _ (A (rep i)).size
    have e : s.item q=h.word 12 P := by
      unfold q
      rw [Sky.site,move_zero]
      exact eq_of_beq ((A _).fits P)
    have e' : s.item q%8=rep i := by
      rw [e,h.head,Sky.sector,u]
      apply good _ _ _ g (move_inside hi (reg _ xm))
      unfold rep;split <;> decide
    refine ⟨q,lo,?_⟩
    rw [show F q= (Seats H s Y q).image (fun P => P.x 0) from if_pos e']
    refine mem_image.mpr ⟨P,mem_filter.mpr ⟨all _,?_⟩,u⟩
    rw [e']
  apply sum_le_sum
  intro q _
  unfold F
  split
  · exact_mod_cast (card_image_le : ((Seats H s Y q).image (fun P => P.x 0)).card ≤ _)
  simp
#print axioms bound_part

def Checked (s : Num.Shelf) (C : Num.Costs) (L R : Num.Net) : Prop :=
  ∀ {m t : ℤ} (H : Sky m t), MapOK H s C L R

theorem Energy.cap (W : Energy D E) (ht : t%3≠0) (bad : AllBad D t)
    (A : Checked s C L R) (T : Num.Bill s L R C 0 s.size b)
    (X : Finset Vec) (fr : ∀ v∈X,Fr D t v) :
    (X.card:ℝ) ≤ (b:ℝ)/256*credit E := by
  classical
  let _ := walks_finite (m:=D) ht
  let _ := Fintype.ofFinite (Walk D t)
  let Y : Finset (Walk D t) := univ
  obtain ⟨H,h⟩ := day D t ht bad
  let f := fun q => ((Seats H s Y q).card:ℝ)
  have bound (q) (hi : q < s.size) (z) (g : Num.estimate s L R C q z<Num.waste) :
      f q≤(Num.estimate s L R C q z:ℝ)/256*credit E :=
    (seat_stem H Y (fun c => A (H c)) hi).tree (j:=20) (z:=z) W (A _) g
  have u := bill_sum W T f bound (by omega)
  simp only [Nat.zero_add] at u
  let S := fun i => X.filter (fun v => InCone v (regions i))
  have p (i : ℕ) (hi : i∈range 8) :
      ((S i).card:ℝ)≤∑ q∈range s.size, if s.item q%8=rep i then f q else 0 :=
    bound_part H h (fun c => A (H c)) Y (fun _ => mem_univ _) _ 
      (fun v g => fr v (mem_filter.mp g).1) (mem_range.mp hi) (fun _ g => (mem_filter.mp g).2)
  have le := sum_le_sum p
  rw [sum_comm] at le
  refine (cover_union X S 8 ?_).trans (le.trans (le_trans ?_ u))
  · intro v hv
    obtain ⟨i,g⟩ := region_bad (bad v (fr v hv))
    exact ⟨i,i.isLt,mem_filter.mpr ⟨hv,g⟩⟩
  apply sum_le_sum
  intro q _
  exact (sum_reps (Nat.mod_lt (s.item q) (by decide : 0<8)) (f q)).le
#print axioms Energy.cap
end PowerEight.Fan.Arc

namespace PowerEight.Fan.Arc
open Real Finset Mirror FanPrime Lane.Weave
variable {D E : ℕ} {t : ℤ} {s : Num.Shelf} {C : Num.Costs} {L R : Num.Net}

lemma Energy.discount (W : Energy D E) (c : Case D t) (lt : D≤E) (large : 250000000000000≤D)
    (A : Checked s C L R) (T : Num.Bill s L R C 0 s.size 34331717) :
    ∃ B : ℕ, (∀ X : Finset Vec,(∀ v∈X,Fr D t v) → X.card≤B) ∧
      (B:ℝ)*log (4*D:ℕ) ≤ 5/16*√(E:ℝ) := by
  let x := (34331717:ℝ)/256*credit E
  have p : 0≤credit E := le_trans zero_le_one W.base
  refine ⟨⌊x⌋₊,fun X u => Nat.le_floor (W.cap c.ht c.bad A T X u),?_⟩
  have hi : (⌊x⌋₊:ℝ)≤x := Nat.floor_le (by unfold x;positivity)
  have d : 33≤log ((4*D:ℕ):ℝ) := log_ge large
  have h := Real.log_le_log (show 0<((4*D:ℕ):ℝ) by exact_mod_cast (by omega : 0<4*D))
    (show ((4*D:ℕ):ℝ)≤4*E by exact_mod_cast Nat.mul_le_mul_left 4 lt)
  refine le_trans (mul_le_mul hi h (by linarith) (by unfold x;positivity)) ?_
  have t : 0<log (4*(E:ℝ)) := by linarith
  unfold x credit
  field_simp
  linarith [sqrt_nonneg (E:ℝ)]

lemma twice_root (D : ℕ) : √((↑(2*D:ℕ)):ℝ)≤3/2*√(D:ℝ) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_sqrt (by positivity),mul_pow,sq_sqrt (by positivity)]
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) D]
#print axioms Energy.discount
#print axioms twice_root

theorem long_goal (A : Checked s C L R) (T : Num.Bill s L R C 0 s.size 34331717) :
    LongGoal := by
  intro D t c hd d
  have dr : Mirror.Dry D 173 := fun p hp l u => d p hp l (by omega)
  have lg := log_ge hd
  obtain ⟨v,hv⟩ := Ham.norm_three OMAmo302465R1H1Legendre.legendre_three_squares D c.hr
  rcases c.hr with o|e
  · have W : Energy D D := ⟨d,hd,by rw [Walk.cost,if_pos (by omega)]⟩
    obtain ⟨B,cap,l⟩ := W.discount c le_rfl hd A T
    have u := Ham.Rows.Reserve.abundant dr A004432Congruence.exists_norm_lift hv c.big.le
      c.sf c.hm c.hr c.ht (m:=(D:ℤ)) (by have := c.hm;omega)
      (k:=1) (by simp) (by decide) cap lg
    linarith only [u,l]
  have W : Energy D (2*D) := ⟨d,by omega,by
    rw [Walk.cost,if_neg (by omega)]
    push_cast
    ring⟩
  obtain ⟨B,cap,l⟩ := W.discount c (by omega) hd A T
  have u := Ham.Rows.Reserve.even_abundant dr A004432Congruence.exists_norm_lift hv c.big.le
    c.sf c.hm e c.ht (m:=(D:ℤ)) (by have := c.hm;omega)
    (k:=1) (by simp) (by decide) cap lg
  linarith only [u,l,twice_root D]
#print axioms long_goal
end PowerEight.Fan.Arc
