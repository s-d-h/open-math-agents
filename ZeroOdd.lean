import Weave
import ZeroNum
import Z11
import Z13
import Z17
import Z19
import Z23
import Z31
import Z37
import Z41
import Z43
import Z47
import Z53
import Z59
import Z61
import Z67
import Z71
import Z73
import Z79
import Z83
import Z89
import Z97
import Z101
import Z103
import Z107
import Z109
import Z113
import Z127
import Z131
import Z137
import Z139
import Z149
import Z151
import Z157
import Z163
import Z167
import Z173
import Z179
import Z181
import Z191
import Z193
import Z197
import Z199

namespace PowerEight.Fan.Lane.Shore
open Grid Grid.State
def mass (v : Vec) : ℤ := 3*v.x^2+2*v.y^2+v.z^2
def plane (v : Vec) : Prop := 5 ∣ v.x+2*v.y+v.z
def upright (v : Vec) := 0 < v.x ∧ plane v
def dirs : List Vec := [⟨1,1,0⟩,⟨1,-1,0⟩,⟨1,-3,-4⟩,⟨7,-1,2⟩]
def sign (i : ℕ) (v : Vec) : Vec :=
  ⟨v.x, if i=2 then -v.y else v.y, if i=1 then -v.z else v.z⟩
def T (i : ℕ) : Mat :=
  ⟨⟨4,-2,-1⟩,if i=2 then ⟨-3,-1,-3⟩ else ⟨3,1,3⟩,
             if i=1 then ⟨-3,-6,2⟩ else ⟨3,6,-2⟩⟩
def rev (i : ℕ) : Mat :=
  ⟨⟨4,if i=2 then -2 else 2,if i=1 then -1 else 1⟩,
   ⟨-3,if i=2 then -1 else 1,if i=1 then -3 else 3⟩,
   ⟨-3,if i=2 then -6 else 6,if i=1 then 2 else -2⟩⟩

lemma first (three : Three) {n : ℕ} (ho : n%2=1) :
    ∃ v, Clean v ∧ mass v=n := by
  obtain ⟨u,hc,hn⟩ := primitive three (n:=6*n) (by omega)
  obtain ⟨x,y,z,hc,h,hy⟩ := arrange hc hn
  have hnz : ¬ (x%3=0 ∧ y%3=0 ∧ z%3=0) := by
    intro a
    apply hc 3 (by decide)
    simp only [Dvd];omega
  have hh : x%3≠0 ∧ y%3≠0 ∧ z%3≠0 := by
    have := sq_three x
    have := sq_three y
    have := sq_three z
    omega
  obtain ⟨j,v,hj⟩ := adjust hh.1 hh.2.1
  obtain ⟨k,w,hk⟩ := adjust hh.1 hh.2.2
  have H : x^2+j^2+k^2=6*(n:ℤ) ∧ j%2=k%2 ∧ Clean ⟨x,j,k⟩ := by
    rcases hj with rfl|rfl <;> rcases hk with rfl|rfl <;>
      refine ⟨by simpa using h,by omega,?_⟩ <;> simpa [Clean,Dvd] using hc
  obtain ⟨e,f,q⟩ := H
  have par (a : ℤ) : a^2%2=a%2 := by
    rw [sq,Int.mul_emod]
    rcases (show a%2=0 ∨ a%2=1 by omega) with m|m <;> rw [m] <;> decide
  have even : x%2=0 := by have := par x;have := par j;have := par k;omega
  let A := (j-k)/6
  let B := (x+j+k)/6
  let W := (j+k-2*x)/6
  have a : 6*A=j-k := by unfold A;omega
  have b : 6*B=x+j+k := by unfold B;omega
  have c : 6*W=j+k-2*x := by unfold W;omega
  have X : x=2*B-2*W := by omega
  have Y : j=3*A+2*B+W := by omega
  have Z : k= -3*A+2*B+W := by omega
  refine ⟨⟨A,B,W⟩,?_,?_⟩
  · intro p h r
    apply q p h
    simp only [Dvd] at r ⊢
    rw [X,Y,Z]
    exact ⟨dvd_sub (dvd_mul_of_dvd_right r.2.1 2) (dvd_mul_of_dvd_right r.2.2 2),
      dvd_add (dvd_add (dvd_mul_of_dvd_right r.1 _) (dvd_mul_of_dvd_right r.2.1 _)) r.2.2,
      dvd_add (dvd_add (dvd_mul_of_dvd_right r.1 _) (dvd_mul_of_dvd_right r.2.1 _)) r.2.2⟩
  · rw [X,Y,Z] at e
    simp only [mass];linarith only [e]

structure Stuck (n : ℕ) : Prop where
  mod5 : n%5=1 ∨ n%5=4
  fail : ¬Ordered n

variable {n : ℕ} {v w : Vec}
lemma tilt (g : Stuck n) (h : mass v=n) : |v.y| < |v.x| := by
  by_contra! e
  apply g.fail
  refine ⟨v.x.natAbs,v.y.natAbs,v.z.natAbs,by simpa only [← Int.ofNat_le,Int.natCast_natAbs] using e,?_⟩
  have hh : (n:ℤ) = (v.z.natAbs:ℤ)^2+2*(v.y.natAbs:ℤ)^2+3*(v.x.natAbs:ℤ)^2 := by
    simp only [Int.natCast_natAbs,sq_abs];unfold mass at h;linarith
  exact_mod_cast hh

lemma bad_add (g : Stuck n) (h : mass v=n) (d : 5∣v.x+v.y) : False := by
  let A := (v.x-4*v.y)/5
  let B := (6*v.x+v.y)/5
  have ha : 5*A=v.x-4*v.y := by unfold A; omega
  have hb : 5*B=6*v.x+v.y := by unfold B; omega
  have he : mass ⟨A,B,v.z⟩=n := by
    simp only [mass] at h ⊢
    have u := congrArg (fun i : ℤ => i^2) ha
    have w := congrArg (fun i : ℤ => i^2) hb
    linarith only [h,u,w]
  have u := tilt g h
  have w := tilt g he
  change |B| < |A| at w
  rcases abs_choice v.x with a|a <;> rcases abs_choice A with b|b <;>
    rw [a,abs_lt] at u <;> rw [b,abs_lt] at w <;> omega

lemma bad_sub (g : Stuck n) (h : mass v=n) (d : 5∣v.x-v.y) : False := by
  exact bad_add (v:=⟨v.x,-v.y,v.z⟩) g (by simpa [mass] using h) (by dsimp; omega)

lemma signs (g : Stuck n) (h : mass v=n) : ∃ i : ℕ, i<3 ∧ plane (sign i v) := by
  have fin : ∀ x y z : Fin 5,
      let a := (x.val : ℤ)
      let b := (y.val : ℤ)
      let c := (z.val : ℤ)
      let m := 3*a^2+2*b^2+c^2
      (m%5=1 ∨ m%5=4) → ¬5∣a+b → ¬5∣a-b →
        (5∣a+2*b+c ∨ 5∣a+2*b-c ∨ 5∣a-2*b+c) := by decide +kernel
  let f (i : ℤ) : Fin 5 := ⟨(i%5).toNat,by omega⟩
  have e (i : ℤ) : ((f i).val:ℤ)=i%5 := by simp only [f];omega
  have a := fin (f v.x) (f v.y) (f v.z)
  simp only [e] at a
  have m : mass v%5=1 ∨ mass v%5=4 := by rw [h];have := g.mod5;omega
  unfold mass at m
  have p : (3*(v.x%5)^2+2*(v.y%5)^2+(v.z%5)^2)%5=1 ∨
           (3*(v.x%5)^2+2*(v.y%5)^2+(v.z%5)^2)%5=4 := by
    have r (a : ℤ) : a%5 ≡ a [ZMOD 5] := Int.emod_emod _ _
    have H := (((Int.ModEq.refl (n:=5) 3).mul ((r v.x).pow 2)).add
      ((Int.ModEq.refl (n:=5) 2).mul ((r v.y).pow 2))).add ((r v.z).pow 2)
    unfold Int.ModEq at H
    rw [H]; exact m
  have u := bad_add g h
  have t := bad_sub g h
  rcases a p (by intro b;apply u;omega) (by intro b;apply t;omega) with l|l|l
  · exact ⟨0,by decide,by simp [plane,sign];omega⟩
  · exact ⟨1,by decide,by simp [plane,sign];omega⟩
  · exact ⟨2,by decide,by simp [plane,sign];omega⟩
end PowerEight.Fan.Lane.Shore

namespace PowerEight.Fan.Lane.Shore
open Grid Grid.State
variable {n i : ℕ} {v w : Vec}
lemma tmass (hi : i<3) (v : Vec) : mass (act (T i) v) = 25*mass v := by
  interval_cases i <;> simp [T,act,dot,mass] <;> ring

lemma backwards (hi : i<3) (v : Vec) : act (rev i) (act (T i) v) = sm 25 v := by
  interval_cases i <;> simp [rev,T,act,dot,sm] <;> refine ⟨?_,?_,?_⟩ <;> ring

lemma rev_eq (hi : i<3) (e : act (T i) v=sm 5 w) : act (rev i) w=sm 5 v := by
  have h := backwards hi v
  rw [e,act_sm] at h
  generalize act (rev i) w=u at *
  cases u; simp only [sm,Vec.mk.injEq] at h ⊢; omega

lemma rot (h : mass v=n) (a : plane v) : ∃ w, act (T 0) v=sm 5 w ∧ mass w=n := by
  let u := act (T 0) v
  let w : Vec := ⟨u.x/5,u.y/5,u.z/5⟩
  have r : act (T 0) v=sm 5 w := by
    unfold plane at a
    simp [w,u,T,sm,act,dot];omega
  have t := tmass (i:=0) (by decide) v
  rw [r,h] at t
  refine ⟨w,r,?_⟩
  simp only [mass,sm] at t ⊢; linarith only [t]

lemma rotate_positive (g : Stuck n) (h : mass v=n) (p : 0<v.x) (hw : mass w=n)
    (e : act (T 0) v=sm 5 w) :
    0<w.x ∧ InCone v dirs := by
  have u := tilt g h
  have k := tilt g hw
  rw [abs_of_pos p,abs_lt] at u
  simp [T,act,dot,sm] at e
  simp [dirs,cons_iff,in_nil,dot]
  rcases abs_choice w.x with a|a <;> rw [a,abs_lt] at k <;> omega

lemma room (g : Stuck n) (h : mass v=n) (a : upright v) : InCone v dirs := by
  obtain ⟨w,r,t⟩ := rot h a.2
  exact (rotate_positive g h a.1 t r).2

lemma strip (g : Stuck n) (hw : mass w=n) (hi : i<3)
    (e : act (T i) v=sm 5 w) (hc : Clean v) : Clean w := by
  intro p hp hg
  have h5 : ¬(p:ℤ)∣5 := by
    intro d
    have eq : p=5 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp
      (by exact_mod_cast d)
    subst p
    have f : (5:ℤ)∣mass w := by
      simp only [mass,sq]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hg.1 _) _)
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hg.2.1 _) _))
        (dvd_mul_of_dvd_left hg.2.2 _)
    rw [hw] at f
    have := g.mod5
    omega
  have h := dvd_act (rev i) hg
  rw [rev_eq hi e] at h
  have c {x : ℤ} (q : (p:ℤ)∣5*x) : (p:ℤ)∣x := ((Eleven.iPrime hp).dvd_or_dvd q).resolve_left h5
  exact hc p hp ⟨c h.1,c h.2.1,c h.2.2⟩

structure Walk (n : ℕ) (v : Vec) : Prop where
  mass_eq : mass v=n
  prim : Clean v
  up : upright v

lemma init (three : Three) (ho : n%2=1) (g : Stuck n) : ∃ v, Walk n v := by
  obtain ⟨u,c,h⟩ := first three ho
  have hh : ∃ v, Clean v ∧ mass v=n ∧ 0<v.x := by
    rcases lt_or_ge 0 u.x with a|a
    · exact ⟨u,c,h,a⟩
    have r := tilt g h
    have q := abs_nonneg u.y
    rw [abs_of_nonpos a] at r
    exact ⟨⟨-u.x,u.y,u.z⟩,by simpa [Clean,Dvd] using c,by simpa [mass] using h,by dsimp;omega⟩
  obtain ⟨v,c,h,p⟩ := hh
  obtain ⟨i,hi,e⟩ := signs g h
  refine ⟨sign i v,?_,?_,p,e⟩
  · interval_cases i <;> simpa [sign,mass] using h
  · interval_cases i <;> simpa [Clean,Dvd,sign] using c

lemma step (g : Stuck n) (h : Walk n v) :
    ∃ i w, i<3 ∧ act (T i) v=sm 5 w ∧ Walk n w := by
  obtain ⟨w,e,t⟩ := rot h.mass_eq h.up.2
  have p := (rotate_positive g h.mass_eq h.up.1 t e).1
  obtain ⟨i,hi,r⟩ := signs g t
  have E : act (T i) v=sm 5 (sign i w) := by
    interval_cases i <;> simp [T,act,dot,sm,sign] at e ⊢ <;> omega
  have b : mass (sign i w)=n := by interval_cases i <;> simpa [sign,mass] using t
  exact ⟨i,sign i w,hi,E,b,strip g b hi E h.prim,p,r⟩
end PowerEight.Fan.Lane.Shore

namespace PowerEight.Fan.Lane.Shore
open Grid Grid.State
def pair (u v : Vec) : ℤ := 3*u.x*v.x+2*u.y*v.y+u.z*v.z
def delta (u v : Vec) : Vec := sub (sm (mass u) v) (sm (pair u v) u)

lemma orthogonal (u v : Vec) : pair u (delta u v)=0 := by
  simp only [pair,delta,mass,sub,sm]
  ring

lemma delta_mass (u v : Vec) :
    mass (delta u v)=mass u*(mass u*mass v-pair u v^2) := by
  have aux (p q : ℤ) :
      mass (sub (sm p v) (sm q u))=p^2*mass v-2*p*q*pair u v+q^2*mass u := by
    simp only [mass,sub,sm,pair]; ring
  rw [delta,aux];ring

lemma push_delta {d : ℕ} {u v w y : Vec} (hd : d<3)
    (a : act (T d) u=sm 5 y) (b : act (T d) v=sm 5 w) :
    act (T d) (delta u v)=sm 5 (delta y w) ∧ act (rev d) (delta y w)=sm 5 (delta u v) := by
  have hi : pair (act (T d) u) (act (T d) v)=25*pair u v := by
    interval_cases d <;> simp [pair,act,dot,T] <;> ring
  have n := tmass hd u
  rw [a,b] at hi
  rw [a] at n
  have he : pair y w=pair u v := by simp only [pair,sm] at hi ⊢;linarith
  have hf : mass y=mass u := by simp only [mass,sm] at n ⊢;linarith
  have z : act (T d) (delta u v)=sm 5 (delta y w) := by
    rw [delta,delta,act_sub,act_sm,act_sm,a,b,hf,he]
    simp only [sub,sm];congr 1 <;> ring
  refine ⟨z,?_⟩
  have c := backwards hd (delta u v)
  rw [z,act_sm] at c
  generalize act (rev d) (delta y w)=q at *
  cases q;simp only [sm,Vec.mk.injEq] at c ⊢;omega


def test (d : ℕ) (u : Vec) : ℤ :=
  if d=0 then 2*u.y-2*u.z else if d=1 then 3*u.x-u.z else 2*u.y-6*u.x

lemma step_mod {d e : ℕ} {u v w z : Vec} (hd : d<3) (_he : e<3)
    (hu : test d u%5≠0) (h : pair u v=0)
    (a : act (rev d) v=sm 5 w) (b : act (T e) v=sm 5 z) : Dvd 5 v := by
  have L : 5 ∣ v.x+2*v.y+v.z := by
    have A := congrArg Vec.x b
    simp [T,act,dot,sm] at A
    omega
  have det {r : ℤ} (g : 5∣test d u*r) : 5∣r :=
    ((show Prime (5:ℤ) by norm_num).dvd_or_dvd g).resolve_left
      (fun H => hu (Int.emod_eq_zero_of_dvd H))
  have B := congrArg Vec.x a
  unfold pair at h
  interval_cases d <;> simp [rev,act,dot,sm] at B
  · have i : 5∣v.x := by omega
    have j : 5∣2*v.y+v.z := by omega
    have k : 5∣v.y := by
      apply det
      rw [show test 0 u*v.y=(-3*u.x)*v.x+(-u.z)*(2*v.y+v.z) by simp [test];linarith only [h]]
      exact dvd_add (dvd_mul_of_dvd_right i _) (dvd_mul_of_dvd_right j _)
    exact ⟨i,k,by omega⟩
  · have i : 5∣v.y := by omega
    have j : 5∣v.x+v.z := by omega
    have k : 5∣v.x := by
      apply det
      rw [show test 1 u*v.x=(-2*u.y)*v.y+(-u.z)*(v.x+v.z) by simp [test];linarith only [h]]
      exact dvd_add (dvd_mul_of_dvd_right i _) (dvd_mul_of_dvd_right j _)
    exact ⟨k,i,by omega⟩
  · have i : 5∣v.z := by omega
    have j : 5∣v.x+2*v.y := by omega
    have k : 5∣v.y := by
      apply det
      rw [show test 2 u*v.y=(-u.z)*v.z+(-3*u.x)*(v.x+2*v.y) by simp [test];linarith only [h]]
      exact dvd_add (dvd_mul_of_dvd_right i _) (dvd_mul_of_dvd_right j _)
    exact ⟨by omega,k,i⟩

lemma digits_dvd {d e : ℕ} {u v w z : Vec} {p : ℤ} (hp : p≠0) (hd : d<3) (_he : e<3)
    (hu : test d u%5≠0) (h : pair u v=0)
    (a : act (rev d) v=sm 5 w) (b : act (T e) v=sm 5 z)
    (hv : Dvd p v) (hw : Dvd p w) (hz : Dvd p z) : Dvd (5*p) v := by
  have aux {q : Vec} (s : Dvd p q) : ∃ r, q=sm p r := by
    obtain ⟨⟨i,r⟩,⟨j,t⟩,⟨k,l⟩⟩ := s
    exact ⟨⟨i,j,k⟩,by rw [sm,← r,← t,← l]⟩
  obtain ⟨x,rfl⟩ := aux hv
  obtain ⟨y,rfl⟩ := aux hw
  obtain ⟨z,rfl⟩ := aux hz
  have cancel {M : Mat} {r s : Vec} (g : act M (sm p r)=sm 5 (sm p s)) :
      act M r=sm 5 s := by
    rw [act_sm,show sm 5 (sm p s)=sm p (sm 5 s) by simp only [sm];congr 1 <;> ring] at g
    generalize act M r=c at *
    cases c;simp only [sm,Vec.mk.injEq,mul_right_inj' hp] at *
    exact g
  have c : pair u x=0 := by
    apply (mul_eq_zero.mp (show p*pair u x=0 by simp only [pair,sm] at h ⊢;linarith)).resolve_left hp
  have r := step_mod hd _he hu c (cancel a) (cancel b)
  rw [mul_comm]
  exact ⟨mul_dvd_mul_left _ r.1,mul_dvd_mul_left _ r.2.1,mul_dvd_mul_left _ r.2.2⟩


/-- Restrict a nonempty family to successors. A two-sided step gives another
    factor of five in the component perpendicular to the recorded axis. -/
structure Follows (m K : ℤ) (R : Vec → Vec → Prop) : Prop where
  init : ∃ u v, R u v
  bounds : ∀ {u v}, R u v → 0 < mass u ∧ mass u ≤ K ∧ Clean v ∧ mass v=m
  more : ∀ {u v}, R u v → ∃ d y w, (d<3 ∧ act (T d) v=sm 5 w ∧ test d y%5≠0) ∧ act (T d) u=sm 5 y ∧ R y w

variable {m K : ℤ} {R : Vec → Vec → Prop}

theorem arbitrarily (f : Follows m K R) (n : ℕ) :
    ∃ P : Vec → Vec → Prop, Follows m K P ∧ ∀ u v, P u v → Dvd (5^n) (delta u v) := by
  induction n with
  | zero => exact ⟨R,f,by simp [Dvd]⟩
  | succ n ih =>
    obtain ⟨P,g,h⟩ := ih
    let Q := fun y w => P y w ∧ ∃ d u v, P u v ∧ (d<3 ∧ act (T d) v=sm 5 w ∧ test d y%5≠0) ∧ act (T d) u=sm 5 y
    refine ⟨Q,⟨?_,fun s => g.bounds s.1,?_⟩,?_⟩
    · obtain ⟨u,v,a⟩ := g.init
      obtain ⟨d,y,w,e,b,c⟩ := g.more a
      exact ⟨y,w,c,d,u,v,a,e,b⟩
    · intro u v s
      obtain ⟨d,y,w,e,b,c⟩ := g.more s.1
      exact ⟨d,y,w,e,b,c,d,u,v,s.1,e,b⟩
    · rintro y w ⟨a,d,u,v,b,e,c⟩
      obtain ⟨j,z,r,l,o,i⟩ := g.more a
      rw [pow_succ']
      exact digits_dvd (pow_ne_zero n (by decide)) e.1 l.1 e.2.2
        (orthogonal _ _) (push_delta e.1 c e.2.1).2 (push_delta l.1 o l.2.1).1
        (h _ _ a) (h _ _ b) (h _ _ i)

theorem no_follow (f : Follows m K R) (hi : K < m) : False := by
  let n := (K^2*m).toNat
  obtain ⟨P,g,h⟩ := arbitrarily f n
  obtain ⟨x,v,a⟩ := g.init
  obtain ⟨pos,k,hc,hv⟩ := g.bounds a
  have high : 0 < m := pos.trans_le (k.trans hi.le)
  have D := h _ _ a
  have lower : 5^n ≤ mass (delta x v) := by
    by_cases r : delta x v=⟨0,0,0⟩
    · have dv : Dvd (pair x v) (sm (mass x) v) := by
        simp only [delta,sub,sm,Vec.mk.injEq,sub_eq_zero] at r
        exact ⟨⟨x.x,r.1⟩,⟨x.y,r.2.1⟩,⟨x.z,r.2.2⟩⟩
      have posv : 0<N v := by
        simp only [N,dot,mass] at hv ⊢
        nlinarith only [hv,high,sq_nonneg v.x,sq_nonneg v.y,sq_nonneg v.z]
      have di := Grid.State.clean_dvd hc posv dv.1 dv.2.1 dv.2.2
      have eq := delta_mass x v
      rw [hv,r,show mass ⟨0,0,0⟩=0 by decide] at eq
      have eq' := sub_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_left pos.ne')
      have le : |pair x v|≤ mass x := Int.le_of_dvd pos (by rcases abs_choice (pair x v) with e|e <;> simpa [e] using di)
      have u : mass x*m ≤ mass x*mass x := by
        rw [eq']
        nlinarith only [sq_abs (pair x v),abs_nonneg (pair x v),le]
      have := le_of_mul_le_mul_left u pos
      omega
    have big {p : ℤ} {u : Vec} (hp : 0 < p) (d : Dvd p u) (r : u≠⟨0,0,0⟩) : p ≤ mass u := by
      have low {a : ℤ} (ha : p∣a) (hn : a≠0) : p≤a^2 := by
        have e := Int.le_of_dvd (abs_pos.mpr hn) (by rcases abs_choice a with e|e <;> simpa [e] using ha)
        nlinarith [sq_abs a]
      obtain ⟨i,j,k⟩ := d
      by_cases h : u.x=0
      · by_cases s : u.y=0
        · have u' : u.z≠0 := by intro l;cases u; simp_all
          unfold mass;nlinarith only [low k u',sq_nonneg u.x,sq_nonneg u.y,hp]
        · unfold mass;nlinarith only [low j s,sq_nonneg u.x,sq_nonneg u.z,hp]
      · unfold mass;nlinarith only [low i h,sq_nonneg u.y,sq_nonneg u.z,hp]
    exact big (by positivity) D r
  have hp : (n:ℤ)<5^n := by exact_mod_cast (Nat.lt_pow_self (by decide : 1<5) (n:=n))
  have Hn : K^2*m ≤ (n:ℤ) := Int.self_le_toNat _
  apply (hp.not_ge)
  refine lower.trans (le_trans ?_ Hn)
  rw [delta_mass,hv]
  calc
    _ ≤ mass x*(mass x*m) := mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) pos.le
    _ = (mass x)^2*m := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (by omega)


end PowerEight.Fan.Lane.Shore

namespace PowerEight.Fan.Lane.Shore
open Weave.Num.Zed
abbrev NVec := Weave.Num.Vec
abbrev NMat := Weave.Num.Mat
def pull (r : NVec) : Vec := ⟨r.x,r.y,r.z⟩
def mat (m : NMat) : Mat := ⟨pull m.a,pull m.b,pull m.c⟩
def Y (B : Book) (k : ℕ) : Mat := mat (B.entry k).m
lemma turn_eq (d : ℕ) : mat (turn d)=T d := by
  unfold turn T
  split_ifs <;> rfl

variable {B : Book} {n q i k d : ℕ} {v w : Vec}

/-- Parametrizing the isotropic lines of the dual form reduces the
    existence of a companion rotation to a single quadratic equation. -/
lemma line_field {F : Type} [Field F] (x y z a b r : F)
    (hu : 2+3*a^2+6*b^2=0) (hr : r^2+6*(3*x^2+2*y^2+z^2)=0)
    (h6 : (6:F)≠0) (h18 : (18:F)≠0) :
    x+a*y+b*z=0 ∨ ∃ s : F, (-1-2*s^2)*x+((1-2*s^2)*a-4*b*s)*y+
      ((1-2*s^2)*b+2*a*s)*z=0 := by
  by_cases h : x+a*y+b*z=0
  · exact .inl h
  let L := x+a*y+b*z
  let J := a*z-2*b*y
  let s := (3*J+r)/(6*L)
  have e : r=6*L*s-3*J := by
    rw [show 6*L*s=3*J+r from mul_div_cancel₀ _ (mul_ne_zero h6 h)]
    ring
  refine .inr ⟨s,?_⟩
  apply (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero h18 h)
  rw [e] at hr
  unfold L J at hr
  linear_combination 3*(2*y^2+z^2)*hu - hr

def Split (q n : ℕ) := ∃ r : ℕ, q∣r^2+6*n

lemma line_exists (pr : B.q.Prime) (big : 18<B.q ∨ B.q=11 ∨ B.q=13 ∨ B.q=17)
    (hu : (2+3*B.u^2+6*B.v^2)%Int.ofNat B.q=0)
    (hr : Split B.q n) (h : mass v=n) :
    ∃ i : ℕ, i≤B.q ∧ (B.q:ℤ) ∣ dot (pull (P B i)) v := by
  let : Fact B.q.Prime := ⟨pr⟩
  obtain ⟨r,hr⟩ := hr
  have a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ B.q).mpr (Int.dvd_of_emod_eq_zero hu)
  have b := (ZMod.natCast_eq_zero_iff _ B.q).mpr hr
  push_cast at a b
  have hv : 3*(v.x : ZMod B.q)^2+2*(v.y : ZMod B.q)^2+(v.z : ZMod B.q)^2=n := by
    have e := congrArg (fun i : ℤ => (i : ZMod B.q)) h
    simpa [mass] using e
  rw [← hv] at b
  have c : (6 : ZMod B.q)≠0 := by
    have u : ¬ B.q ∣ 6 := by intro d;have := Nat.le_of_dvd (by decide) d;omega
    simpa using mt (ZMod.natCast_eq_zero_iff 6 B.q).mp u
  have t : (18 : ZMod B.q)≠0 := by
    have u : ¬ B.q ∣ 18 := by
      intro d
      have := Nat.le_of_dvd (by decide) d
      rcases big with e|e|e|e
      · omega
      all_goals rw [e] at d; revert d;decide
    simpa using mt (ZMod.natCast_eq_zero_iff 18 B.q).mp u
  rcases line_field _ _ _ _ _ _ a b c t with e|⟨s,e⟩
  · refine ⟨B.q,le_rfl,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
    simpa [dot,pull,P] using e
  · refine ⟨s.val,(ZMod.val_lt s).le,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
    simpa [dot,pull,P,(ZMod.val_lt s).ne,ZMod.natCast_zmod_val] using e

lemma force {p r : NVec} {t : ℤ}
    (a : Weave.Num.Zed.divisible q (Weave.Num.sub r (Weave.Num.sm t p))=true)
    (b : (q:ℤ)∣dot (pull p) v) : (q:ℤ)∣dot (pull r) v := by
  simp only [Weave.Num.Zed.divisible,decide_eq_true_eq] at a
  have e : Dvd q (sub (pull r) (sm t (pull p))) :=
    ⟨Int.dvd_of_emod_eq_zero a.1,Int.dvd_of_emod_eq_zero a.2.1,Int.dvd_of_emod_eq_zero a.2.2⟩
  have d : (q:ℤ) ∣ dot (sub (pull r) (sm t (pull p))) v :=
    dvd_add (dvd_add (dvd_mul_of_dvd_left e.1 _) (dvd_mul_of_dvd_left e.2.1 _))
      (dvd_mul_of_dvd_left e.2.2 _)
  rw [dot_sub,dot_sm] at d
  exact (dvd_sub_left (dvd_mul_of_dvd_right b t)).mp d

lemma preserves {m : NMat} {q : ℤ}
    (a : Weave.Num.Zed.mass ⟨m.a.x,m.b.x,m.c.x⟩=3*q^2)
    (b : Weave.Num.Zed.mass ⟨m.a.y,m.b.y,m.c.y⟩=2*q^2)
    (c : Weave.Num.Zed.mass ⟨m.a.z,m.b.z,m.c.z⟩=q^2)
    (ab : Weave.Num.Zed.pair ⟨m.a.x,m.b.x,m.c.x⟩ ⟨m.a.y,m.b.y,m.c.y⟩=0)
    (ac : Weave.Num.Zed.pair ⟨m.a.x,m.b.x,m.c.x⟩ ⟨m.a.z,m.b.z,m.c.z⟩=0)
    (bc : Weave.Num.Zed.pair ⟨m.a.y,m.b.y,m.c.y⟩ ⟨m.a.z,m.b.z,m.c.z⟩=0) (v : Vec) :
    mass (act (mat m) v)=q^2*mass v := by
  simp only [Weave.Num.Zed.mass,Weave.Num.Zed.pair] at a b c ab ac bc
  simp only [mass,act,mat,pull,dot]
  linear_combination v.x^2*a + v.y^2*b + v.z^2*c + 2*v.x*v.y*ab + 2*v.x*v.z*ac + 2*v.y*v.z*bc

structure Place (B : Book) (n k : ℕ) (v : Vec) : Prop where
  lt : k<2*(B.q+1)
  base : Walk n v
  mate : ∃ w, mass w=n ∧ 0<w.x ∧ act (Y B k) v=sm B.q w

lemma start (g : Stuck n) (hq : 0<B.q) (h : Walk n v) (hi : i≤B.q)
    (hit : (B.q:ℤ) ∣ dot (pull (P B i)) v) {r : NVec} (a : seed B i r=true) :
    ∃ k, Place B n k v := by
  simp only [seed,Bool.and_eq_true,decide_eq_true_eq] at a
  obtain ⟨⟨⟨⟨s,A⟩,D⟩,C⟩,x,y,z,t,u,p⟩ := a
  have dv : Dvd B.q (act (Y B (2*i)) v) := ⟨force A hit,force D hit,force C hit⟩
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := dv
  let w : Vec := ⟨a,b,c⟩
  have E : act (Y B (2*i)) v=sm B.q w := by rw [sm];dsimp only [w];rw [← ha,← hb,← hc]
  have H := preserves (m:=(B.entry (2*i)).m) (q:=B.q) x y z t u p v
  rw [show mat (B.entry (2*i)).m=Y B (2*i) from rfl,E,h.mass_eq] at H
  have hm : mass w=n := by
    apply mul_left_cancel₀ (show (B.q:ℤ)^2≠0 by positivity)
    simp only [mass,sm] at H ⊢;linarith only [H]
  rcases lt_or_ge 0 w.x with b|b
  · exact ⟨2*i,by omega,h,w,hm,b,E⟩
  have r := tilt g hm
  have p := abs_nonneg w.y
  rw [abs_of_nonpos b] at r
  refine ⟨2*i+1,by omega,h,neg w,by simpa [neg,sm,mass] using hm,by simp [neg,sm];omega,?_⟩
  rw [Y,s]
  change act ⟨neg (Y B (2*i)).a,neg (Y B (2*i)).b,neg (Y B (2*i)).c⟩ v=_
  simp only [act,dot_neg] at E ⊢
  simp only [neg,sm,Vec.mk.injEq] at E ⊢
  obtain ⟨e,f,l⟩ := E
  rw [e,f,l];simp

end PowerEight.Fan.Lane.Shore

namespace PowerEight.Fan.Lane.Shore
open Weave.Num.Zed
variable {B : Book} {n k d : ℕ} {v w : Vec}

structure Board (B : Book) (n : ℕ) : Prop where
  stuck : Stuck n
  pos : 0<B.q
  unit5 : ¬(5:ℤ) ∣ B.q
  checked : Weave.Num.Zed.Checked B

lemma Board.read (g : Board B n) (hk : k<2*(B.q+1)) :
    licensed B k=true ∧ ∃ t, audit B k [] t=true := by
  obtain ⟨_,a,b⟩ := g.checked (k/2) (by omega)
  rcases (show k=2*(k/2) ∨ k=2*(k/2)+1 by omega) with e|e
  · exact e.symm ▸ a
  · exact e.symm ▸ b

lemma pass5 {r : NVec} (h : Weave.Num.Zed.parallel r=true) (p : plane v) :
    5 ∣ dot (pull r) v := by
  simp only [Weave.Num.Zed.parallel,decide_eq_true_eq] at h
  have a := Int.dvd_of_emod_eq_zero h.1
  have b := Int.dvd_of_emod_eq_zero h.2
  have z := dvd_add (dvd_add (dvd_mul_of_dvd_right p r.x)
    (dvd_mul_of_dvd_left a v.y)) (dvd_mul_of_dvd_left b v.z)
  simp only [dot,pull]
  unfold plane at p
  rw [show r.x*v.x+r.y*v.y+r.z*v.z = r.x*(v.x+2*v.y+v.z)+(r.y-2*r.x)*v.y+
    (r.z-r.x)*v.z by ring]
  exact z

lemma Board.reduce (g : Board B n) {a : ℤ} (h : 5 ∣ (B.q:ℤ)*a) : 5 ∣ a :=
  ((show Prime (5:ℤ) by norm_num).dvd_or_dvd h).resolve_left g.unit5

lemma stays (g : Board B n) (p : Place B n k v) :
    stray (B.entry k).m ≠ true := by
  obtain ⟨w,t,_,e⟩ := p.mate
  intro s
  rw [stray,Bool.or_eq_true] at s
  rcases s with s|s
  · have h := pass5 s p.base.up.2
    change 5∣dot (add (Y B k).a (Y B k).b) v at h
    rw [dot_add] at h
    change 5∣(act (Y B k) v).x+(act (Y B k) v).y at h
    rw [e] at h
    exact bad_add g.stuck t (g.reduce (by rw [mul_add];exact h))
  · have h := pass5 s p.base.up.2
    change 5∣dot (sub (Y B k).a (Y B k).b) v at h
    rw [dot_sub] at h
    change 5∣(act (Y B k) v).x-(act (Y B k) v).y at h
    rw [e] at h
    exact bad_sub g.stuck t (g.reduce (by rw [mul_sub];exact h))

lemma info (g : Board B n) (p : Place B n k v) :
    Weave.Num.Zed.parallel (Weave.Num.lin ⟨1,2,1⟩ (B.entry k).m)=true ∧
    ∀ d, d<3 → ticket B k d=true := by
  have h := (g.read p.lt).1
  simp only [licensed,Bool.or_eq_true,Bool.and_eq_true] at h
  obtain ⟨⟨⟨a,b⟩,c⟩,e⟩ := h.resolve_left (stays g p)
  refine ⟨a,?_⟩
  intro d hd
  interval_cases d <;> assumption

lemma from_plane (g : Board B n) (p : Place B n k v)
    (e : act (Y B k) v=sm B.q w) : plane w := by
  have a := pass5 (info g p).1 p.base.up.2
  change 5 ∣ dot (lin ⟨1,2,1⟩ (Y B k)) v at a
  rw [dot_lin,e,dot_right] at a
  simpa [dot,plane] using g.reduce a

lemma other_step (g : Stuck n) (t : mass v=n) (a : upright v) (i : ℕ) :
    ∃ w, mass w=n ∧ 0<w.x ∧ act (mat (other i)) v=sm 5 w := by
  obtain ⟨u,r,h⟩ := rot t a.2
  have j := (rotate_positive g t a.1 h r).1
  simp only [T,act,sm,dot,Vec.mk.injEq] at r
  let s : Vec := ⟨u.x,if i/2%2=1 then -u.y else u.y,if i%2=1 then -u.z else u.z⟩
  refine ⟨s,?_,j,?_⟩
  · unfold s
    split_ifs <;> simpa [mass] using h
  · unfold other s
    split_ifs <;> simp [mat,pull,act,dot,sm] at r ⊢ <;> omega

lemma next (g : Board B n) (p : Place B n k v) (hd : d<3) (a : act (T d) v=sm 5 w)
    (b : Walk n w) : Place B n (move B k d) w := by
  have h := (info g p).2 d hd
  simp only [ticket,decide_eq_true_eq] at h
  obtain ⟨u,t,l,e⟩ := p.mate
  obtain ⟨z,f,j,r⟩ := other_step g.stuck t ⟨l,from_plane g p e⟩ (link B k d)
  refine ⟨h.1,b,z,f,j,?_⟩
  have c := congrArg mat h.2
  change comp (Y B (move B k d)) (mat (turn d)) =
    comp (mat (other (link B k d))) (Y B k) at c
  rw [turn_eq] at c
  have x := congrArg (fun M => act M v) c
  rw [act_comp,act_comp,a,e,act_sm,act_sm,r] at x
  generalize act (Y B (move B k d)) w=m at *
  cases m
  simp only [sm,Vec.mk.injEq] at x ⊢
  obtain ⟨i,o,p⟩ := x
  exact ⟨by linarith,by linarith,by linarith⟩

lemma zone_pos (g : Board B n) (p : Place B n k v) :
    ∀ r ∈ zone B k, 0<dot (pull r) v := by
  obtain ⟨u,t,l,e⟩ := p.mate
  have h := room g.stuck t ⟨l,from_plane g p e⟩
  intro r hr
  rcases List.mem_append.mp hr with a|a
  · exact room g.stuck p.base.mass_eq p.base.up _ (List.mem_map.mpr ⟨r,a,rfl⟩ :
      pull r ∈ walls.map pull)
  obtain ⟨s,b,rfl⟩ := List.mem_map.mp a
  change 0<dot (lin (pull s) (Y B k)) v
  rw [dot_lin,e,dot_right]
  exact mul_pos (by exact_mod_cast g.pos) (h _ (List.mem_map.mpr ⟨s,b,rfl⟩ :
    pull s ∈ walls.map pull))

end PowerEight.Fan.Lane.Shore

namespace PowerEight.Fan.Lane.Shore
open Weave.Num.Zed
variable {B : Book} {n k d : ℕ} {v w : Vec} {ds : List ℕ}

inductive Trail (B : Book) (n : ℕ) : ℕ → Vec → List ℕ → Prop where
  | nil {k : ℕ} {v : Vec} : Place B n k v → Trail B n k v []
  | cons {k : ℕ} {v : Vec} {d : ℕ} {w : Vec} {ds : List ℕ} : Place B n k v → d<3 → act (T d) v=sm 5 w →
      Trail B n (move B k d) w ds → Trail B n k v (d::ds)

lemma Trail.beginAt (a : Trail B n k v ds) : Place B n k v := by
  cases a with
  | nil h => exact h
  | cons h _ _ _ => exact h

lemma Trail.ends (a : Trail B n k v ds) : ∃ w, Place B n (finish B k ds) w := by
  induction a with
  | nil h => exact ⟨_,h⟩
  | cons _ _ _ _ ih => exact ih

lemma Trail.left {xs ys : List ℕ} (a : Trail B n k v (xs++ys)) : Trail B n k v xs := by
  induction xs generalizing k v with
  | nil => exact .nil a.beginAt
  | cons d xs ih =>
    cases a with
    | cons p hd r h => exact .cons p hd r (ih h)

lemma Trail.append_one (g : Board B n) (a : Trail B n k v ds) :
    ∃ d, Trail B n k v (ds++[d]) := by
  induction a with
  | nil p =>
    obtain ⟨d,w,h,e,b⟩ := step g.stuck p.base
    exact ⟨d,.cons p h e (.nil (next g p h e b))⟩
  | cons p hd r _ ih =>
    obtain ⟨j,h⟩ := ih
    exact ⟨j,.cons p hd r h⟩

lemma Trail.make (g : Board B n) (p : Place B n k v) (s : ℕ) :
    ∃ ds, Trail B n k v ds ∧ ds.length=s := by
  induction s with
  | zero => exact ⟨[],.nil p,rfl⟩
  | succ s ih =>
    obtain ⟨ds,a,e⟩ := ih
    obtain ⟨d,h⟩ := a.append_one g
    exact ⟨_,h,by simp [e]⟩

lemma Trail.inside (g : Board B n) (a : Trail B n k v ds) :
    ∀ r ∈ rows B k ds, 0<dot (pull r) v := by
  induction a with
  | nil p => exact zone_pos g p
  | @cons k v d w ds p _ e _ ih =>
    intro r hr
    rw [rows] at hr
    rcases List.mem_append.mp hr with h|h
    · exact zone_pos g p _ h
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
    change 0<dot (lin (pull s) (mat (turn d))) v
    rw [turn_eq,dot_lin,e,dot_right]
    exact mul_pos (by decide) (ih _ hs)

lemma Trail.get (g : Board B n) (a : Trail B n k v ds) (i : ℕ) :
    0<dot (pull ((rows B k ds).getD i ⟨1,1,0⟩)) v := by
  have h : (⟨1,1,0⟩ : NVec) ∈ rows B k ds := by
    cases ds <;> simp [rows,zone,walls]
  apply a.inside g
  simp only [List.getD]
  cases e : (rows B k ds)[i]? with
  | none => exact h
  | some r => exact List.mem_of_getElem? e

lemma Trail.safe (g : Board B n) (a : Trail B n k v ds) (c : ℕ)
    (b : blocked (rows B k ds) c=true) : False := by
  let r := fun i : ℕ => pull ((rows B k ds).getD ((c >>> i)%64) ⟨1,1,0⟩)
  exact Grid.incompatible (a:=r 0) (b:=r 6) (c:=r 12) (d:=r 18) (v:=v) b
    (a.get g _) (a.get g _) (a.get g _) (a.get g _)

lemma travel (g : Board B n) (t : Weave.Num.Zed.Tree) (xs ys : List ℕ)
    (h : audit B k xs t=true) (a : Trail B n k v (xs++ys))
    (l : (xs++ys).length=B.depth+1) : falls B k (xs++ys)=true := by
  induction t generalizing xs ys with
  | endAt =>
    simp only [audit,Bool.and_eq_true,decide_eq_true_eq] at h
    have e : ys=[] := by rw [← List.length_eq_zero_iff];rw [List.length_append] at l;omega
    simpa [e] using h.2
  | cut c => exact False.elim (a.left.safe g c h)
  | lost =>
    obtain ⟨w,p⟩ := a.left.ends
    exact False.elim (stays g p h)
  | fork x y z ix iy iz =>
    simp only [audit,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨len,b⟩,c⟩,e⟩ := h
    cases ys with
    | nil => simp at l;omega
    | cons d ys =>
      have small {j u} {xs : List ℕ} (a : Trail B n j u (xs++d::ys)) : d<3 := by
        induction xs generalizing j u with
        | nil => cases a with | cons _ hd _ _ => exact hd
        | cons _ _ ih => cases a with | cons _ _ _ h => exact ih h
      have hd := small a
      rw [show xs++d::ys=xs++[d]++ys by simp] at a l ⊢
      interval_cases d
      · exact ix _ _ b a l
      · exact iy _ _ c a l
      · exact iz _ _ e a l

lemma Trail.check (g : Board B n) (a : Trail B n k v ds) (l : ds.length=B.depth+1) :
    falls B k ds=true := by
  obtain ⟨t,h⟩ := (g.read a.beginAt.lt).2
  exact travel g t [] ds h a l

end PowerEight.Fan.Lane.Shore

namespace PowerEight.Fan.Lane.Shore
open Weave.Num.Zed
variable {B : Book} {n k d m : ℕ} {u v w x y : Vec} {ds : List ℕ}

def Seen (B : Book) (n m : ℕ) : Prop :=
  ∃ k v ds, Trail B n k v ds ∧ ds.length=B.depth ∧ level B k ds=m
def AlongAxis (B : Book) (n m : ℕ) (u v : Vec) : Prop :=
  ∃ k ds, Trail B n k v ds ∧ ds.length=B.depth ∧ level B k ds=m ∧
    (u=pull (axis B k ds) ∨ u=neg (pull (axis B k ds)))

lemma orient (h : u=x ∨ u=neg x) (p : test d y%5≠0)
    (a : act (T d) x=sm 5 y ∨ act (T d) x=sm (-5) y) :
    mass u=mass x ∧
    ∃ t, test d t%5≠0 ∧ act (T d) u=sm 5 t ∧ (t=y ∨ t=neg y) := by
  have r : test d (neg y)%5≠0 := by
    have e : test d (neg y)= -test d y := by
      unfold test
      split_ifs <;> simp only [neg,sm] <;> ring
    rw [e];omega
  rcases h with rfl|rfl
  · refine ⟨rfl,?_⟩
    rcases a with a|a
    · exact ⟨_,p,a,.inl rfl⟩
    · exact ⟨_,r,by rw [a];simp [neg,sm],.inr rfl⟩
  · refine ⟨by simp [neg,sm,mass],?_⟩
    rcases a with a|a
    · exact ⟨_,r,by rw [neg,act_sm,a];simp [neg,sm],.inr rfl⟩
    · exact ⟨_,p,by rw [neg,act_sm,a];simp [sm],.inl rfl⟩

lemma descend (g : Board B n) (low : ∀ j, Seen B n j → m≤j) (p : AlongAxis B n m u v) :
    (0 < mass u ∧ mass u ≤ 99999999 ∧ Clean v ∧ mass v=n) ∧
    ∃ d y w, (d<3 ∧ act (T d) v=sm 5 w ∧ test d y%5≠0) ∧
      act (T d) u=sm 5 y ∧ AlongAxis B n m y w := by
  obtain ⟨k,ds,h,l,e,s⟩ := p
  obtain ⟨b,r⟩ := h.append_one g
  have len : (ds++[b]).length=B.depth+1 := by simp [l]
  have f := r.check g len
  have H : (ds++[b]).take B.depth=ds := by rw [← l,List.take_left]
  simp only [falls,H,e,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at f
  generalize ds++[b]=word at len f r
  cases word with
  | nil => simp at len
  | cons d a =>
    have z : a.length=B.depth := by simpa using len
    cases r with
    | @cons _ _ _ w _ p hd t path =>
      have b := low _ ⟨_,_,_,path,z,rfl⟩
      obtain ⟨eq,R⟩ := f.resolve_left (not_lt.mpr b)
      simp only [List.headD_cons,List.tail_cons] at R eq
      obtain ⟨a1,a2,a3,a4⟩ := of_decide_eq_true R
      have r : act (T d) (pull (axis B k ds))=sm 5 (pull (axis B (move B k d) a)) ∨
          act (T d) (pull (axis B k ds))=sm (-5) (pull (axis B (move B k d) a)) := by
        rw [← turn_eq]
        rcases a4 with f|f
        · exact .inl (congrArg pull f)
        · exact .inr (congrArg pull f)
      obtain ⟨he,y,hy,ty,oy⟩ := orient (d:=d) (y:=pull (axis B (move B k d) a)) s a3 r
      have bound : 0 < mass u ∧ mass u ≤ 99999999 := by
        rw [he]
        exact ⟨a1,by change mass (pull (axis B k ds))<100000000 at a2;omega⟩
      exact ⟨⟨bound.1,bound.2,p.base.prim,p.base.mass_eq⟩,d,y,w,⟨hd,t,hy⟩,ty,
        _,_,path,z,eq,oy⟩

lemma impossible (g : Board B n) (h : Place B n k v) (hn : 100000000≤n) : False := by
  classical
  obtain ⟨ds,t,l⟩ := Trail.make g h B.depth
  have seen : ∃ m, Seen B n m := ⟨_,k,v,ds,t,l,rfl⟩
  obtain ⟨i,w,a,e,f,j⟩ := Nat.find_spec seen
  have low : ∀ r, Seen B n r → Nat.find seen≤r := fun _ p => Nat.find_min' seen p
  have follows : Follows n 99999999 (AlongAxis B n (Nat.find seen)) := by
    exact ⟨⟨_,_,_,_,e,f,j,Or.inl rfl⟩,fun p => (descend g low p).1,fun p => (descend g low p).2⟩
  exact no_follow follows (by omega)

theorem ordered {q : ℕ} (ok : Accepted q) (pr : q.Prime)
    (big : 18<q ∨ q=11 ∨ q=13 ∨ q=17)
    (ho : n%2=1) (hn : 100000000≤n) (hm : n%5=1 ∨ n%5=4) (hs : Split q n) :
    Ordered n := by
  obtain ⟨B,rfl,hb,hc⟩ := ok
  by_contra bad
  have g : Stuck n := ⟨hm,bad⟩
  have h5 : ¬(5:ℤ) ∣ B.q := by
    intro d
    have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) pr).mp
      (by exact_mod_cast d)
    omega
  have G : Board B n := ⟨g,pr.pos,h5,hc⟩
  obtain ⟨v,a⟩ := init OMAmo302465R1H1Legendre.legendre_three_squares ho g
  obtain ⟨i,b,r⟩ := line_exists pr big hb hs a.mass_eq
  obtain ⟨c,t⟩ := (hc i b).1
  obtain ⟨k,hk⟩ := start g pr.pos a b r t
  exact impossible G hk hn

#print axioms ordered
end PowerEight.Fan.Lane.Shore

namespace PowerEight.Fan.Lane.Shore
open Weave.Num.Zed
def primeList : List ℕ := [11, 13, 17, 19, 23, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199]
lemma inventory {q : ℕ} (h : q ∈ primeList) : Accepted q := by
  simp only [primeList,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok11
  · exact ok13
  · exact ok17
  · exact ok19
  · exact ok23
  · exact ok31
  · exact ok37
  · exact ok41
  · exact ok43
  · exact ok47
  · exact ok53
  · exact ok59
  · exact ok61
  · exact ok67
  · exact ok71
  · exact ok73
  · exact ok79
  · exact ok83
  · exact ok89
  · exact ok97
  · exact ok101
  · exact ok103
  · exact ok107
  · exact ok109
  · exact ok113
  · exact ok127
  · exact ok131
  · exact ok137
  · exact ok139
  · exact ok149
  · exact ok151
  · exact ok157
  · exact ok163
  · exact ok167
  · exact ok173
  · exact ok179
  · exact ok181
  · exact ok191
  · exact ok193
  · exact ok197
  · exact ok199

theorem zero_split {q n : ℕ} (h : q ∈ primeList)
    (ho : n%2=1) (hn : 100000000≤n) (hm : n%5=1 ∨ n%5=4) (hs : Split q n) :
    Ordered n := by
  have p : ∀ q ∈ primeList, Nat.Prime q ∧ (18<q ∨ q=11 ∨ q=13 ∨ q=17) := by
    intro a h
    simp only [primeList,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals decide +kernel
  exact ordered (inventory h) (p q h).1 (p q h).2 ho hn hm hs
#print axioms zero_split
end PowerEight.Fan.Lane.Shore
