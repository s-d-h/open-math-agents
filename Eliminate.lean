import Def9a
import Scene
import DrumLink
import Guard
open Finset

namespace PowerEight.Fan.FanPrime
open PowerEight.Fan.Lane.Weave
open PowerEight.Fan.Bound

variable {F : Num.Drum} {p : ℕ} {m t : ℤ}

lemma face_mem : ∀ c i : Fin 8, V (Num.face c.val i.val) ∈ regions c.val := by
  decide +kernel

lemma face_ok {v : Vec} {c : ℕ} (h : c<8) (g : InCone v (regions c))
    (i : ℕ) : 0<dot (V (Num.face c i)) v := by
  apply g
  have e := face_mem ⟨c,h⟩ ⟨i%8,by omega⟩
  simpa only [Num.face,Nat.mod_mod] using e

lemma contra_ok {u : Vec} {f : ℕ → Num.Vec} {b : ℕ} (hb : 0<b)
    (pos : ∀ i, i<b → 0<dot (V (f i)) u) (z : ℕ) (e : Num.contra f b z=true) : False :=
  Lane.Grid.incompatible (a:=V (f (z%b))) (b:=V (f (z/b%b))) (c:=V (f (z/b/b%b)))
    (d:=V (f (z/b/b/b%b))) (v:=u) e
    (pos _ (Nat.mod_lt _ hb)) (pos _ (Nat.mod_lt _ hb))
    (pos _ (Nat.mod_lt _ hb)) (pos _ (Nat.mod_lt _ hb))

lemma plane_change (r : Num.Vec) (R : Num.Mat) (v : Vec) :
    dot (V (Num.lin r R)) v = dot (V r) (act (M R) v) := by
  change dot (lin (V r) (M R)) v = _
  simp only [lin,add,sm,dot,act]
  ring

namespace Wheel.Scene
variable (A : (toWheel F).Scene p m t)

noncomputable def pair (x : A.Site) := A.sector x+8*A.sector (A.twin x)
lemma pair_lt (x : A.Site) : pair A x<64 := by
  unfold pair
  have := A.sector_lt x
  have := A.sector_lt (A.twin x)
  omega

lemma half_ok (x : A.Site) (i : ℕ) :
    0<dot (V (Num.half F x.i (pair A x) i)) x.v := by
  have l := A.sector_lt x
  have r := A.sector_lt (A.twin x)
  have e : pair A x%8=A.sector x := by unfold pair;omega
  have g : pair A x/8%8=A.sector (A.twin x) := by unfold pair;omega
  unfold Num.half
  split
  · rw [e]
    exact face_ok l (A.sector_in x) i
  rw [g,plane_change,show act (M (F.mat x.i)) x.v=sm p (A.twin x).v from A.rotate x,dot_right]
  exact mul_pos (by exact_mod_cast A.ok.prime.pos) (face_ok r (A.sector_in _) i)
#print axioms half_ok

noncomputable def seg : ℕ → A.Site → ℕ
| 0, x => pair A x
| n+1, x => pair A x + 64*((A.digit x).val+4*seg n (A.shift x))

lemma seg_pair (n : ℕ) (x : A.Site) : seg A n x%64=pair A x := by
  have h := pair_lt A x
  cases n <;> rw [seg] <;> omega

lemma seg_digit (n : ℕ) (x : A.Site) :
    seg A (n+1) x/64%4=(A.digit x).val := by
  have h := pair_lt A x
  have := (A.digit x).isLt
  rw [seg];omega

lemma seg_shift (n : ℕ) (x : A.Site) :
    seg A (n+1) x/256=seg A n (A.shift x) := by
  have h := pair_lt A x
  have := (A.digit x).isLt
  rw [seg];omega

lemma pull_ok (i r n : ℕ) (l : r≤n) (x : A.Site) :
    0<dot (V (Num.pullback F i r x.i (seg A n x))) x.v := by
  induction r generalizing x n with
  | zero =>
    have e := seg_pair A n x
    have h := half_ok A x i
    rw [←e] at h
    simpa only [Num.pullback,Num.half,Nat.mod_mod_of_dvd _ (by decide : 8∣64),
      show ∀ z : ℕ, z%64/8%8=z/8%8 by intro z;omega] using h
  | succ r ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Num.pullback,seg_digit,seg_shift,plane_change,trit,
        show act (tr3 (A.digit x).val) x.v=sm 3 (A.shift x).v from A.goes x,dot_right]
      exact mul_pos (by decide) (ih n (by omega) (A.shift x))

lemma no_clash (x : A.Site) (n z : ℕ) :
    Num.clash F n x.i (seg A n x) z≠true := by
  apply contra_ok (u:=x.v) (by omega) _ z
  intro i h
  exact pull_ok A _ _ _ (by omega) x

def Found (s : Num.Shelf) (n : ℕ) :=
  ∀ x : A.Site, s.has (Num.key x.i (seg A n x))=true

theorem found0 {s : Num.Shelf} {z : ℕ → ℕ}
    (e : Num.Slice (Num.headTest F s z) 0 ((p+1)*64)) : Found A s 0 := by
  intro x
  have h := pair_lt A x
  have t := x.label.1
  have u := e (x.i*64+pair A x) (by omega)
  simp only [zero_add,Num.headTest, show (x.i*64+pair A x)/64=x.i by omega,
    show (x.i*64+pair A x)%64=pair A x by omega] at u
  split at u
  · exact u
  exact (contra_ok (by decide) (fun i _ => half_ok A x i) _ u).elim
#print axioms found0
#print axioms no_clash
end Wheel.Scene
end PowerEight.Fan.FanPrime

namespace PowerEight.Fan.FanPrime
open PowerEight.Fan.Lane.Weave
open PowerEight.Fan.Bound
variable {F : Num.Drum} {p : ℕ} {m t : ℤ}

lemma one_step {x y : Vec} {c j : ℕ} {d : Fin 3} (a : c<8) (b : j<8)
    (l : InCone x (regions c)) (r : InCone y (regions j)) (f : forward d x y) :
    j ∈ Num.moves (3*c+d.val) := by
  rcases Num.moves_ok ⟨c,a⟩ d ⟨j,b⟩ with h|h
  · exact h
  exfalso
  apply contra_ok (u:=x) (by decide) _ _ h
  intro i _
  unfold Num.one
  split
  · exact face_ok a l i
  rw [plane_change,trit,show act (tr3 d.val) x=sm 3 y from f,dot_right]
  exact mul_pos (by decide) (face_ok b r i)

lemma along_mem {f : ℕ → ℕ → Bool} {z e : ℕ} {l : List ℕ}
    (h : Num.along f l z=true) (m : e∈l) : ∃ u, f e u=true := by
  induction l generalizing z with
  | nil => simp at m
  | cons i l ih =>
    rw [Num.along,Bool.and_eq_true] at h
    rcases List.mem_cons.mp m with rfl |g
    · exact ⟨_,h.1⟩
    exact ih h.2 g

namespace Wheel.Scene
variable (A : (toWheel F).Scene p m t)

lemma left_move (x : A.Site) :
    A.sector (A.shift x) ∈ Num.moves (3*A.sector x+(A.digit x).val) :=
  one_step (A.sector_lt _) (A.sector_lt _) (A.sector_in x) (A.sector_in _) (A.goes x)

lemma right_move (x : A.Site) :
    A.sector (A.twin (A.shift x)) ∈
    Num.moves (3*A.sector (A.twin x)+F.side x.i (A.digit x).val) := by
  have e := left_move A (A.twin x)
  have t := A.twin_next x
  rw [A.sector_eq t.1,t.2] at e
  exact e

lemma out_here (x : A.Site) :
    (A.digit x).val+4*pair A (A.shift x) ∈ Num.out F x.i (pair A x) := by
  have l := A.sector_lt x
  have e : pair A x%8=A.sector x := by unfold pair;omega
  have k : pair A x/8=A.sector (A.twin x) := by unfold pair;omega
  simp only [Num.out,e,k]
  refine List.mem_flatMap.mpr ⟨(A.digit x).val,List.mem_range.mpr (A.digit x).isLt,?_⟩
  refine List.mem_flatMap.mpr ⟨_,left_move A x,?_⟩
  exact List.mem_map.mpr ⟨_,right_move A x,rfl⟩

lemma pair_last (n : ℕ) (x : A.Site) :
    seg A (n+1) x/(256^(n+1)) = seg A n (A.shift x)/(256^n) := by
  rw [pow_succ',←Nat.div_div_eq_div_mul,seg_shift]

lemma successors (n : ℕ) (x : A.Site) :
    ∃ e ∈ Num.extensions F n x.i (seg A n x),
      Num.prolong n (seg A n x) e=seg A (n+1) x := by
  induction n generalizing x with
  | zero =>
    refine ⟨(A.digit x).val+4*pair A (A.shift x),?_,?_⟩
    · simpa only [Num.extensions,Num.ending,pow_zero,Nat.div_one,seg] using out_here A x
    rw [Num.prolong,seg,seg,seg] <;> ring
  | succ n ih =>
    obtain ⟨e,h,w⟩ := ih (A.shift x)
    refine ⟨e,?_,?_⟩
    · unfold Num.extensions
      rw [pair_last,Num.ending,seg_digit,seg_shift]
      exact h
    unfold Num.prolong at w ⊢
    rw [seg,seg,← w,pow_succ]
    ring
#print axioms successors

noncomputable def slot (s : Num.Shelf) (n : ℕ) (x : A.Site) :=
  s.find (Num.key x.i (seg A n x))

lemma slot_lt {s : Num.Shelf} (h : 0<s.size) (n : ℕ) (x : A.Site) :
    slot A s n x<s.size := Nat.mod_lt _ h

lemma read_slot {s : Num.Shelf} {n : ℕ} (small : p<255) (g : Found A s n) (x : A.Site) :
    s.item (slot A s n x) % 256=x.i ∧ s.item (slot A s n x)/256=seg A n x := by
  have e : s.item (slot A s n x)=Num.key x.i (seg A n x) := eq_of_beq (g x)
  have h := x.label.1
  rw [e];unfold Num.key;omega

theorem pass {s t' : Num.Shelf} {z : ℕ → ℕ} {n : ℕ} (small : p<255)
    (g : Found A s n) (sz : 0<s.size)
    (c : Num.Slice (Num.test F n s t' z) 0 s.size) : Found A t' (n+1) := by
  let r := fun x => s.rank (slot A s n x)
  have aux (x : A.Site) : r x<r (A.shift x) ∨
      r x=r (A.shift x) ∧ t'.has (Num.key x.i (seg A (n+1) x))=true := by
    have h := c _ (slot_lt A sz n x)
    obtain ⟨i,q⟩ := read_slot A small g x
    have il := x.label.1
    have ne : (x.i==255)=false := beq_eq_false_iff_ne.mpr (by omega)
    simp only [Nat.zero_add,Num.test,i,q,ne,Bool.false_or] at h
    obtain ⟨e,b,j⟩ := successors A n x
    obtain ⟨u,v⟩ := along_mem h b
    have l : (A.shift x).i=F.next x.i (A.digit x).val := rfl
    simp only [Num.check,j,seg_digit,seg_shift,← l,g (A.shift x),Bool.not_true,
      Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at v
    exact v.resolve_right (no_clash A x _ _)
  have lt (x : A.Site) : r x ≤ r (A.shift x) :=
    (aux x).elim le_of_lt (fun q => q.1.le)
  intro x
  exact ((aux x).resolve_left (not_lt.mpr (A.flat r lt x).ge)).2

#print axioms pass
end Wheel.Scene
end PowerEight.Fan.FanPrime
namespace PowerEight.Fan.FanPrime
open PowerEight.Fan.Lane.Weave
open PowerEight.Fan.Bound
variable {F : Num.Drum} {p : ℕ} {m t : ℤ}

namespace Wheel.Scene
variable (A : (toWheel F).Scene p m t)
variable {n : ℕ} {s : Num.Shelf} {b : Bool} {G : Num.Guard}

lemma seg_l (x : A.Site) (n : ℕ) : seg A n x%8=A.sector x := by
  have h := seg_pair A n x
  have := A.sector_lt x
  unfold pair at h;omega

lemma seg_r (x : A.Site) (n : ℕ) : seg A n x/8%8=A.sector (A.twin x) := by
  have h := seg_pair A n x
  have := A.sector_lt x
  have := A.sector_lt (A.twin x)
  unfold pair at h;omega

lemma major_eq (n : ℕ) {x y : A.Site} (e : x.v=y.v) :
    Num.major n (seg A n x)=Num.major n (seg A n y) := by
  induction n generalizing x y with
  | zero => simp only [Num.major,seg_l,A.sector_eq e]
  | succ n ih =>
    have d : A.digit x=A.digit y := congrArg A.flow.d e
    simp only [Num.major,seg_l,seg_digit,seg_shift,A.sector_eq e,d,ih (A.next_eq e)]

lemma minor_eq (n : ℕ) (x : A.Site) :
    Num.major n (seg A n (A.twin x))=Num.minor F n x.i (seg A n x) := by
  induction n generalizing x with
  | zero => simp only [Num.major,Num.minor,seg_l,seg_r]
  | succ n ih =>
    have h := A.twin_next x
    have l : (A.shift x).i=F.next x.i (A.digit x).val := rfl
    simp only [Num.major,Num.minor,seg_l,seg_r,seg_digit,seg_shift,major_eq A n h.1,ih,h.2,l]; rfl

structure Tested (A : (toWheel F).Scene p m t) (s : Num.Shelf) (n : ℕ)
    (b : Bool) (G : Num.Guard) : Prop where
  use : b=true → A.k≠0
  node (x : A.Site) : Num.localTest F n b G (slot A s n x) x.i (seg A n x)=true
  link (x : A.Site) : Num.pairTest G (slot A s n x) (slot A s n (A.shift x)) (A.digit x).val=true

theorem test_guard (small : p<255) (g : Found A s n) (sz : 0<s.size)
    (a : b=true → A.k≠0)
    (c : Num.Slice (Num.guardTest F n s b G) 0 s.size) : Tested A s n b G := by
  have aux (x : A.Site) := c _ (slot_lt A sz n x)
  have ne (x : A.Site) : (x.i==255)=false := by
    have h := x.label.1
    exact beq_eq_false_iff_ne.mpr (by omega)
  constructor
  · exact a
  · intro x
    obtain ⟨l,r⟩ := read_slot A small g x
    have u := aux x
    simp only [Nat.zero_add,Num.guardTest,l,r,ne,Bool.false_or,Bool.and_eq_true] at u
    exact u.1
  · intro x
    obtain ⟨l,r⟩ := read_slot A small g x
    have u := aux x
    simp only [Nat.zero_add,Num.guardTest,l,r,ne,Bool.false_or,Bool.and_eq_true] at u
    obtain ⟨e,h,j⟩ := successors A n x
    have v := List.all_eq_true.mp u.2 _ h
    have z : (A.shift x).i=F.next x.i (A.digit x).val := rfl
    simp only [j,seg_digit,seg_shift,←z,g (A.shift x),Bool.not_true,Bool.false_or] at v
    exact v
#print axioms test_guard

namespace Tested
variable {A : (toWheel F).Scene p m t}

lemma locks (tst : Tested A s n b G) (h : b=true) (y : A.Site) :
    G.lock (Num.major n (seg A n y))/256 ≤ G.score (slot A s n y) →
      G.lock (Num.major n (seg A n y))%256=y.i := by
  intro f
  have c := tst.node y
  unfold Num.localTest at c
  have a := (Bool.and_eq_true_iff.mp c).1
  simp only [h,Bool.not_true,Bool.false_or,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at a
  exact a.resolve_left (not_lt.mpr f)

lemma no_lock (tst : Tested A s n b G) (h : b=true) (x u : A.Site)
    (least : ∀ y : A.Site, G.score (slot A s n x) ≤ G.score (slot A s n y)) :
    Num.forbids G (slot A s n x) u.i (Num.major n (seg A n u))≠true := by
  intro e
  simp only [Num.forbids,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at e
  obtain ⟨y,hy,ne⟩ := A.another (tst.use h) u
  rw [major_eq A n hy] at e
  exact ne ((tst.locks h y (e.2.trans (least y))).symm.trans e.1)

lemma survive (tst : Tested A s n b G) (u : A.Site) :
    Num.live G (slot A s n u)=true := by
  classical
  let _ := Fintype.ofFinite A.Site
  let r (x : A.Site) := G.score (slot A s n x)
  obtain ⟨x,_,h⟩ := Finset.exists_min_image Finset.univ r ⟨u,Finset.mem_univ _⟩
  have least (y) := h y (Finset.mem_univ y)
  apply decide_eq_true
  apply le_trans _ (least u)
  by_contra c
  have f : Num.live G (slot A s n x)=false := decide_eq_false c
  have a := tst.node x
  unfold Num.localTest at a
  have a1 := (Bool.and_eq_true_iff.mp a).2
  rw [if_neg (by simp [f])] at a1
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at a1
  rcases a1 with (e|e)|⟨j,q|q⟩
  · have k := tst.link x
    simp only [Num.pairTest,Bool.and_eq_true] at k
    have b := k.1.1
    simp only [f,e,BEq.rfl,Bool.not_true,Bool.false_or,decide_eq_true_eq] at b
    exact (least _).not_gt b
  · obtain ⟨y,rfl⟩ := A.inj.bijective_of_finite.2 x
    have k := tst.link y
    have b := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp k).1).2
    simp only [f,e,BEq.rfl,Bool.not_true,Bool.false_or,decide_eq_true_eq] at b
    exact (least _).not_gt b
  · exact tst.no_lock j x x least q
  · rw [← minor_eq] at q
    exact tst.no_lock j x (A.twin x) least q

#print axioms survive

theorem squeeze (tst : Tested A s n b G) (sf : Squarefree m)
    (big : 1000000 < m) (u : A.Site) : False := by
  let k := slot A s n
  have short1 (x : A.Site) :
      N (V (G.axis (k x)))≤1000000 ∧ dot (V (G.axis (k x))) (V (G.prim (k x)))=1 := by
    have h := tst.node x
    unfold Num.localTest at h
    have j := (Bool.and_eq_true_iff.mp h).2
    rw [if_pos (tst.survive x)] at j
    exact of_decide_eq_true j
  have rel (x : A.Site) :
      G.part (k x)<G.part (k (A.shift x)) ∨
      G.part (k x)=G.part (k (A.shift x)) ∧
        act (tr3 (A.digit x).val) (V (G.axis (k x)))=sm 3 (V (G.axis (k (A.shift x)))) := by
    have h := tst.link x
    have j := (Bool.and_eq_true_iff.mp h).2
    simp only [tst.survive,Bool.and_true,Bool.not_true,Bool.false_or,Bool.or_eq_true,
      decide_eq_true_eq,Bool.and_eq_true,beq_iff_eq] at j
    rw [← trit]
    rcases j with g|g
    · exact .inl g
    have a := congrArg V g.2
    exact .inr ⟨g.1,a⟩
  have mon (x) := (rel x).elim le_of_lt (fun e => e.1.le)
  apply A.short sf big (fun x => V (G.axis (k x))) (fun x => V (G.prim (k x)))
    (fun x => (short1 x).1) (fun x => (short1 x).2) _ u
  intro x
  exact ((rel x).resolve_left (not_lt.mpr (A.flat (G.part ∘ k) mon x).ge)).2
#print axioms squeeze
end Tested
end Wheel.Scene
end PowerEight.Fan.FanPrime
