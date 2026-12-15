import Tall
open Finset
namespace PowerEight.Fan.Ham
namespace Rows

end Rows
end PowerEight.Fan.Ham

namespace PowerEight.Fan.Mirror
open PowerEight.Fan.Bound
variable {m t : ℤ} {i j : Fin 3} {v w u z : Vec}

/-- The two transformations that reverse the ternary walk. -/
def rev (b : Bool) (v : Vec) := if b then Vec.mk v.x v.y (-v.z) else Vec.mk v.y v.x v.z

def barD (b : Bool) (i : Fin 3) : Fin 3 :=
  if b then (if i=0 then 0 else if i=1 then 2 else 1) else i

lemma rev_rev (b : Bool) (v : Vec) : rev b (rev b v)=v := by
  cases b <;> simp [rev]

lemma fr_rev (b : Bool) (h : Fr m t v) : Fr m t (rev b v) := by
  obtain ⟨a,c,d,e⟩ := h
  cases b <;> simp only [rev,Bool.false_eq_true,↓reduceIte]
  · exact ⟨by linarith,d,c,e⟩
  · exact ⟨by simpa using a,c,d,by change (-v.z)%3=0;omega⟩

lemma reverse (b : Bool) (h : forward i v w) : forward (barD b i) (rev b w) (rev b v) := by
  have h1 := h.back
  cases b <;> fin_cases i <;>
    norm_num [forward,tr3,transpose,act,sm,dot,barD,rev,Vec.mk.injEq] at h1 ⊢ <;> omega

def plus (v : Vec) := v.x-v.y+v.z
def minus (v : Vec) := v.x-v.y-v.z

lemma digit {v w : Vec} (_ht : t%3≠0) (a : Fr m t v) (b : Fr m t w) (h : forward i v w) :
    (i=0 ∧ plus v%9=0) ∨ (i=1 ∧ plus v%9=(3*t)%9) ∨ (i=2 ∧ plus v%9=(-3*t)%9) := by
  obtain ⟨_,x,y,e⟩ := a
  obtain ⟨_,s,r,g⟩ := b
  fin_cases i
  · refine .inl ⟨rfl,?_⟩
    norm_num [forward,tr3,act,sm,dot,Vec.mk.injEq,plus] at h ⊢
    omega
  · refine .inr (.inl ⟨rfl,?_⟩)
    norm_num [forward,tr3,act,sm,dot,Vec.mk.injEq,plus] at h ⊢
    omega
  · refine .inr (.inr ⟨rfl,?_⟩)
    norm_num [forward,tr3,act,sm,dot,Vec.mk.injEq,plus] at h ⊢
    omega

lemma same_digit (ht : t%3≠0) (a : Fr m t v) (b : Fr m t w) (c : Fr m t u) (d : Fr m t z)
    (h : forward i v w) (g : forward j u z) (e : 9 ∣ plus (sub v u)) : i=j := by
  have f := digit ht a b h
  have q := digit ht c d g
  simp only [plus,sub] at e f q
  omega

lemma same_back (ht : t%3≠0) (a : Fr m t v) (b : Fr m t w) (c : Fr m t u) (d : Fr m t z)
    (h : forward i v w) (g : forward j u z) (e : 9 ∣ minus (sub w z)) : i=j := by
  apply same_digit ht (fr_rev false b) (fr_rev false a) (fr_rev false d) (fr_rev false c)
    (reverse false h) (reverse false g)
  simp only [plus,minus,rev,sub,Bool.false_eq_true,↓reduceIte] at e ⊢
  omega

lemma right_unique (ht : t%3≠0) (a : Fr m t v) (b : Fr m t w) (d : Fr m t z)
    (h : forward i v w) (g : forward j v z) : i=j ∧ w=z := by
  have e := same_digit ht a b a d h g (by simp [sub,plus])
  subst j
  exact ⟨rfl,three_cancel (h.symm.trans g)⟩

lemma left_unique (ht : t%3≠0) (a : Fr m t v) (b : Fr m t w) (c : Fr m t u)
    (h : forward i v w) (g : forward j u w) : i=j ∧ v=u := by
  have e := same_back ht a b c b h g (by simp [sub,minus])
  subst j
  exact ⟨rfl,three_cancel (h.back.symm.trans g.back)⟩

structure Walk (m t : ℤ) where
  x : ℤ → Vec
  d : ℤ → Fin 3
  fr (a : ℤ) : Fr m t (x a)
  move (a : ℤ) : forward (d a) (x a) (x (a+1))

lemma exists_walk (ht : t%3≠0) (a : Fr m t v) : ∃ h : Walk m t, h.x 0=v := by
  let F := generate m t ht
  let x : ℤ → Vec := fun n => if n<0 then rev false ((F.f^[(-n).toNat]) (rev false v))
    else (F.f^[n.toNat]) v
  have frm (i) : Fr m t (x i) := by
    unfold x
    split
    · exact fr_rev _ (F.iter_ok _ (fr_rev _ a))
    · exact F.iter_ok _ a
  have neg (n : ℤ) (h : n ≤ 0) : x n=rev false ((F.f^[(-n).toNat]) (rev false v)) := by
    rcases h.eq_or_lt with h|h
    · subst n; simp [x,rev_rev]
    · exact if_pos h
  have e (i : ℤ) : ∃ d, forward d (x i) (x (i+1)) := by
    by_cases h : i<0
    · rw [neg i h.le,neg (i+1) (by omega),show (-i).toNat= (-(i+1)).toNat+1 by omega,
        Function.iterate_succ_apply']
      exact ⟨_,reverse false (F.full _ (F.iter_ok _ (fr_rev _ a))).2⟩
    · simp only [x,if_neg h,if_neg (show ¬i+1<0 by omega),
        show (i+1).toNat=i.toNat+1 by omega,Function.iterate_succ_apply']
      exact ⟨_,(F.full _ (F.iter_ok _ a)).2⟩
  choose d g using e
  exact ⟨⟨x,d,frm,g⟩,by simp [x]⟩

namespace Walk
variable {P Q : Walk m t} {a b i : ℤ}

def Same (P Q : Walk m t) (a b : ℤ) := ∀ i, a ≤ i → i < b → P.d i=Q.d i
def diff (P Q : Walk m t) (i : ℤ) := sub (P.x i) (Q.x i)
def Maximal (P Q : Walk m t) (a b : ℤ) :=
  a ≤ b ∧ P.Same Q a b ∧ P.d (a-1)≠Q.d (a-1) ∧ P.d b≠Q.d b

lemma same_step (e : P.d i=Q.d i) :
    forward (P.d i) (P.diff Q i) (P.diff Q (i+1)) := by
  apply (P.move i).sub
  rw [e]; exact Q.move i

lemma same_norm (g : P.Same Q a b) (l : a ≤ i) (r : i ≤ b) :
    N (P.diff Q i)=N (P.diff Q a) := by
  induction i,l using Int.leInduction with
  | base => rfl
  | succ i h ih =>
    exact (isometry (same_step (g i h (by omega)))).trans (ih (by omega))

lemma same_dvd (ht : t%3≠0) (g : P.Same Q a b)
    (r : ℕ) (l : a+r ≤ i) (h : i+r ≤ b) :
    Dvd (3^(r+1)) (P.diff Q i) := by
  induction r generalizing i with
  | zero =>
    obtain ⟨_,p,q,w⟩ := P.fr i
    obtain ⟨_,e,f,z⟩ := Q.fr i
    simp only [Dvd,diff,sub]
    omega
  | succ r ih =>
    have left : forward (P.d (i-1)) (P.diff Q (i-1)) (P.diff Q i) := by
      simpa using same_step (g (i-1) (by omega) (by omega))
    rw [pow_succ']
    exact same_lift ht (P.fr i) (Q.fr i) (by positivity)
      (ih (i:=i) (by omega) (by omega)) (ih (i:=i-1) (by omega) (by omega))
      (ih (i:=i+1) (by omega) (by omega)) left (same_step (g i (by omega) (by omega)))

lemma drop_dvd {v w : Vec} {p : ℤ} {R : Mat} (h : act R v = sm 3 w)
    (d : Dvd (3*p) v) : Dvd p w := by
  obtain ⟨x,hx⟩ := mul_witness d
  rw [hx,act_sm] at h
  have e : w=sm p (act R x) := three_cancel (h.symm.trans (by
    simp only [sm];congr 1 <;> ring))
  rw [e]
  exact ⟨dvd_mul_right _ _,dvd_mul_right _ _,dvd_mul_right _ _⟩

lemma end_right (ht : t%3≠0) (g : P.Same Q a b) (stop : P.d b≠Q.d b)
    (r : ℕ) (l : a ≤ i) (h : i+r=b) : ¬ Dvd (3^(r+2)) (P.diff Q i) := by
  induction r generalizing i with
  | zero =>
    have ie : i=b := by omega
    subst i
    intro d
    apply stop
    apply same_digit ht (P.fr _) (P.fr _) (Q.fr _) (Q.fr _) (P.move _) (Q.move _)
    change Dvd 9 (sub (P.x b) (Q.x b)) at d
    unfold plus
    exact dvd_add (dvd_sub d.1 d.2.1) d.2.2
  | succ r ih =>
    rw [show r+1+2=r+2+1 by omega,pow_succ']
    intro d
    apply ih (i:=i+1) (by omega) (by omega)
    exact drop_dvd (same_step (g i l (by omega))) d

lemma end_left (ht : t%3≠0) (g : P.Same Q a b) (stop : P.d (a-1)≠Q.d (a-1))
    (r : ℕ) (l : a+r=i) (h : i ≤ b) : ¬ Dvd (3^(r+2)) (P.diff Q i) := by
  induction r generalizing i with
  | zero =>
    have ie : i=a := by omega
    subst i
    intro d
    apply stop
    apply same_back ht (P.fr _) (P.fr _) (Q.fr _) (Q.fr _) (P.move _) (Q.move _)
    rw [sub_add_cancel]
    simp only [Nat.cast_zero,add_zero] at d
    change Dvd 9 (sub (P.x a) (Q.x a)) at d
    unfold minus
    exact dvd_sub (dvd_sub d.1 d.2.1) d.2.2
  | succ r ih =>
    rw [show r+1+2=r+2+1 by omega,pow_succ']
    intro d
    apply ih (i:=i-1) (by omega) (by omega)
    have q := (same_step (g (i-1) (by omega) (by omega))).back
    rw [sub_add_cancel] at q
    exact drop_dvd q d

lemma right_increase {k : Fin 3} {u w : Vec} {p : ℤ}
    (h : forward k (sm p u) w) (d : 3 ∣ plus u) : Dvd p w := by
  have e : Dvd 3 (act (tr3 k.val) u) := by
    unfold plus at d
    fin_cases k <;> norm_num [Dvd,tr3,act,dot] <;> omega
  obtain ⟨f,g⟩ := mul_witness e
  unfold forward at h
  rw [act_sm,g] at h
  have l : w=sm p f := three_cancel (h.symm.trans (by simp only [sm];congr 1 <;> ring))
  rw [l]
  exact ⟨dvd_mul_right _ _,dvd_mul_right _ _,dvd_mul_right _ _⟩

lemma left_increase {k : Fin 3} {u w : Vec} {p : ℤ}
    (h : forward k w (sm p u)) (d : 3 ∣ minus u) : Dvd p w := by
  have e : Dvd 3 (act (transpose (tr3 k.val)) u) := by
    unfold minus at d
    fin_cases k <;> norm_num [Dvd,tr3,act,transpose,dot] <;> omega
  obtain ⟨f,g⟩ := mul_witness e
  have ha := h.back
  rw [act_sm,g] at ha
  have l : w=sm p f := three_cancel (ha.symm.trans (by simp only [sm];congr 1 <;> ring))
  rw [l]
  exact ⟨dvd_mul_right _ _,dvd_mul_right _ _,dvd_mul_right _ _⟩

lemma cannot_right (ht : t%3≠0) (g : P.Same Q a b) (stop : P.d b≠Q.d b)
    (r : ℕ) (l : a ≤ i) (h : i+r=b) {u : Vec}
    (e : P.diff Q i = sm (3^(r+1)) u) : ¬3 ∣ plus u := by
  intro p
  cases r with
  | zero =>
    have ie : i=b := by omega
    subst i
    apply stop
    apply same_digit ht (P.fr _) (P.fr _) (Q.fr _) (Q.fr _) (P.move _) (Q.move _)
    change 9 ∣ plus (P.diff Q b)
    rw [e];norm_num [plus,sm] at p ⊢;omega
  | succ r =>
    apply end_right ht g stop r (i:=i+1) (by omega) (by omega)
    have v := same_step (g i l (by omega))
    rw [e] at v
    exact right_increase v p

lemma cannot_left (ht : t%3≠0) (g : P.Same Q a b) (stop : P.d (a-1)≠Q.d (a-1))
    (r : ℕ) (l : a+r=i) (h : i ≤ b) {u : Vec}
    (e : P.diff Q i = sm (3^(r+1)) u) : ¬3 ∣ minus u := by
  intro p
  cases r with
  | zero =>
    have ie : i=a := by omega
    rw [ie] at e
    apply stop
    apply same_back ht (P.fr _) (P.fr _) (Q.fr _) (Q.fr _) (P.move _) (Q.move _)
    rw [sub_add_cancel]
    change 9 ∣ minus (P.diff Q a)
    rw [e];norm_num [minus,sm] at p ⊢;omega
  | succ r =>
    apply end_left ht g stop r (i:=i-1) (by omega) (by omega)
    have v := same_step (g (i-1) (by omega) (by omega))
    rw [sub_add_cancel,e] at v
    exact left_increase v p

lemma scaled_orthogonal {p : ℤ} (hp : 0<p) {u : Vec} (e : P.diff Q i=sm p u) :
    dot (add (P.x i) (Q.x i)) u=0 := by
  apply mul_left_cancel₀ hp.ne'
  rw [mul_zero,← dot_right,← e]
  simp only [add,diff,sub,dot]
  linear_combination (P.fr i).norm - (Q.fr i).norm

lemma tangent (ht : t%3≠0) {p : ℤ} (hp : 0<p) {u : Vec} (e : P.diff Q i=sm p u) :
    3 ∣ u.x+u.y := by
  have f := scaled_orthogonal hp e
  have c := P.fr i
  have g := Q.fr i
  let a := P.x i
  let b := Q.x i
  have h1 : (a.x+b.x)%3=(t+t)%3 := by have := c.a3;have := g.a3;unfold a b;omega
  have h2 : (a.y+b.y)%3=(t+t)%3 := by have := c.b3;have := g.b3;unfold a b;omega
  have h3 : (a.z+b.z)%3=0 := by have := c.e3;have := g.e3;unfold a b;omega
  change (a.x+b.x)*u.x+(a.y+b.y)*u.y+(a.z+b.z)*u.z=0 at f
  have q : ((a.x+b.x)*u.x+(a.y+b.y)*u.y+(a.z+b.z)*u.z)%3=0 := by rw [f];rfl
  rw [Int.add_emod,Int.mul_emod (a.z+b.z),h3,zero_mul,Int.add_emod ((a.x+b.x)*u.x),
    Int.mul_emod (a.x+b.x),Int.mul_emod (a.y+b.y),h1,h2] at q
  rcases (show (t+t)%3=1 ∨ (t+t)%3=2 by omega) with x|x <;> rw [x] at q <;> omega

#print axioms cannot_right
#print axioms cannot_left
#print axioms tangent

lemma norm_mod {u : Vec} (h : 3∣u.x+u.y) :
    3 ∣ N u ↔ 3 ∣ plus u ∨ 3 ∣ minus u := by
  have a := sq_three u.x
  have b := sq_three u.y
  have c := sq_three u.z
  simp only [N,dot,←sq,plus,minus]
  have x : u.x%3=0 ∨ u.x%3=1 ∨ u.x%3=2 := by omega
  have z : u.z%3=0 ∨ u.z%3=1 ∨ u.z%3=2 := by omega
  rcases x with x | x | x <;> rcases z with z | z | z <;> omega

lemma nine_next {u z : Vec} {d : Fin 3} (h : 3∣u.x+u.y)
    (l : ¬3∣minus u) (p : forward d u z) (f : 9∣N u) : Dvd 3 z := by
  have g : 3∣plus u := by
    change 3∣u.x-u.y+u.z
    exact Int.dvd_iff_emod_eq_zero.mpr (right_kernel d
      (by rw [show act (tr3 d.val) u=sm 3 z from p]; exact ⟨dvd_mul_right _ _,dvd_mul_right _ _,dvd_mul_right _ _⟩))
  have s : ¬3∣u.x := by unfold plus at g;unfold minus at l;omega
  have e : 3∣u.z-u.x := by unfold plus at g;omega
  obtain ⟨y,hy⟩ := h
  obtain ⟨b,hb⟩ := e
  have f1 : 9∣3*(u.x*(u.x+2*(b-y))) := by
    obtain ⟨r,hr⟩ := f
    refine ⟨r-(y^2+b^2),?_⟩
    simp only [N,dot] at hr
    rw [show u.y=3*y-u.x by omega,show u.z=u.x+3*b by omega] at hr
    linarith
  have f2 : 3 ∣ u.x*(u.x+2*(b-y)) := by omega
  have f3 := ((by decide : Prime (3:ℤ)).dvd_mul.mp f2).resolve_left s
  fin_cases d <;> norm_num [forward,tr3,act,sm,dot,Vec.mk.injEq,Dvd] at p ⊢ <;> omega

lemma exact_even (ht : t%3≠0) (g : P.Maximal Q a b)
    (r : ℕ) (l : a+r=i) (h : i+r=b) {u : Vec}
    (e : P.diff Q i = sm (3^(r+1)) u) : ¬3 ∣ N u := by
  have f := tangent ht (by positivity) e
  rw [norm_mod f,not_or]
  exact ⟨cannot_right ht g.2.1 g.2.2.2 r (by omega) h e,
    cannot_left ht g.2.1 g.2.2.1 r l (by omega) e⟩

lemma exact_odd (ht : t%3≠0) (g : P.Maximal Q a b)
    (r : ℕ) (l : a+r=i) (h : i+1+r=b) {u : Vec}
    (e : P.diff Q i = sm (3^(r+1)) u) : 3 ∣ plus u ∧ 3∣N u ∧ ¬9 ∣ N u := by
  obtain ⟨z,hz⟩ := mul_witness (same_dvd ht g.2.1 r (i:=i+1) (by omega) h.le)
  have p := same_step (g.2.1 i (by omega) (by omega))
  unfold forward at p
  rw [e,hz,act_sm,show sm 3 (sm (3^(r+1)) z)=sm (3^(r+1)) (sm 3 z)
    by simp only [sm];congr 1 <;> ring] at p
  have q : forward (P.d i) u z := by
    have t0 : (3:ℤ)^(r+1)≠0 := by positivity
    simp only [forward,act,sm,Vec.mk.injEq,mul_right_inj' t0] at p ⊢
    exact p
  have b3 : 3∣plus u := by
    apply Int.dvd_iff_emod_eq_zero.mpr
    apply right_kernel (P.d i)
    unfold forward at q
    rw [q]
    exact ⟨dvd_mul_right _ _,dvd_mul_right _ _,dvd_mul_right _ _⟩
  have tan := tangent ht (by positivity) e
  refine ⟨b3,(norm_mod tan).mpr (.inl b3),?_⟩
  intro fn
  have l3 := cannot_left ht g.2.1 g.2.2.1 r l (by omega) e
  have r3 := cannot_right ht g.2.1 g.2.2.2 r (by omega) h hz
  obtain ⟨d1,d2,d3⟩ := nine_next tan l3 q fn
  unfold plus at r3;omega

#print axioms exact_even
#print axioms exact_odd
end Walk
end PowerEight.Fan.Mirror
