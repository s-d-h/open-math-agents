import Tall
open Finset
namespace PowerEight.Fan.Ham
namespace Rows

/-- A spinor with prescribed eigenvalue modulo the prime. -/
def Eigen (p : ℕ) (k : ZMod p) (v : Vec) (a : Q) : Prop :=
  let b := mul a (pureQ v)
  (b.r : ZMod p) = -k*a.r ∧ (b.x : ZMod p) = -k*a.x ∧
  (b.y : ZMod p) = -k*a.y ∧ (b.z : ZMod p) = -k*a.z

lemma eigen_poly {F : Type*} [Field F] (x y z A B r s t u k : F)
    (h : -B*x+A*y+z=0) (ha : A*x+B*y=k)
    (hb : A*z-y=k*B) (hc : B*z+x= -k*A)
    (hr : r=A*s+B*t) (hu : u=B*s-A*t) :
    s*x+t*y+u*z= -k*r ∧ r*x-t*z+u*y=k*s ∧
    r*y+s*z-u*x=k*t ∧ r*z-s*y+t*x=k*u := by
  rw [hr,hu]
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination s*hc - t*hb
  · linear_combination s*ha - t*h
  · linear_combination t*ha + s*h
  · linear_combination s*hb + t*hc

lemma eigen_plane {F : Type*} [Field F] (x y z k : F)
    (h : x^2+y^2≠0) (g : k^2+(x^2+y^2+z^2)=0) :
    ∃ A B, A^2+B^2+1=0 ∧ -B*x+A*y+z=0 ∧ A*x+B*y=k ∧ A*z-y=k*B ∧ B*z+x= -k*A := by
  refine ⟨(-y*z+k*x)/(x^2+y^2),(x*z+k*y)/(x^2+y^2),?_,?_,?_,?_,?_⟩
  · field_simp
    linear_combination (x^2+y^2)*g
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    linear_combination -y*g
  · field_simp
    linear_combination x*g

def ToPoint (p : ℕ) (v : Vec) (k : ZMod p) :=
  ∃ (w : Vec) (a : Q), N w=N v ∧ mag a=p ∧ spin a v w ∧ Eigen p k v a

def cycle (a : Q) : Q := ⟨a.r,a.y,a.z,a.x⟩

lemma cycle_point {p : ℕ} {v : Vec} {k : ZMod p} (H : ToPoint p v k) :
    ToPoint p (cyc v) k := by
  obtain ⟨w,a,e,b,g,h⟩ := H
  refine ⟨cyc w,cycle a,by rw [cyc_mag,cyc_mag,e],?_,?_,?_⟩
  · simp only [mag,cycle] at *;linarith
  · simp only [spin,mul,pureQ,cyc,cycle,Q.mk.injEq] at g ⊢
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  · have rot : mul (cycle a) (pureQ (cyc v)) = cycle (mul a (pureQ v)) := by
      simp only [mul,pureQ,cycle,cyc];congr 1; ring
    unfold Eigen at h ⊢
    rw [rot]
    exact ⟨h.1,h.2.2.1,h.2.2.2,h.2.1⟩
lemma turns_eigen {p : ℕ} (hp : 0<p) (r s t u : ℤ)
    (hq : r^2+s^2+t^2+u^2=(p:ℤ)) {v : Vec} (e : Dvd p (turn r s t u v)) :
    ∃ w, N w=N v ∧ spin (bar ⟨r,s,t,u⟩) v w := by
  obtain ⟨w,hw⟩ := Bound.mul_witness e
  have p0 : (p:ℤ)≠0 := by omega
  let a := bar ⟨r,s,t,u⟩
  refine ⟨w,?_,?_⟩
  · have eq : N (turn r s t u v)=(r^2+s^2+t^2+u^2)^2*N v := by
      simp only [turn,N,dot];ring
    rw [hw,hq] at eq
    apply mul_left_cancel₀ (pow_ne_zero 2 p0)
    rw [← eq];simp only [N,dot,sm];ring
  have eq : sizeQ (r^2+s^2+t^2+u^2) (mul a (pureQ v)) =
      mul (pureQ (turn r s t u v)) a := by
    simp only [a,sizeQ,bar,mul,pureQ,turn];congr 1 <;> ring
  rw [hw,hq] at eq
  have e : sizeQ p (mul a (pureQ v))=sizeQ p (mul (pureQ w) a) := by
    rw [eq];simp only [sizeQ,mul,pureQ,sm];congr 1 <;> ring
  simp only [sizeQ,Q.mk.injEq,mul_right_inj' p0] at e
  simp only [spin,mul,Q.mk.injEq]
  exact e

lemma eigen_source (L : Lift) {p : ℕ} (hp : p.Prime) (ho : 2<p)
    (k : ZMod p) (hk : k≠0) {v : Vec} (g : k^2+(N v:ZMod p)=0) :
    ToPoint p v k := by
  let _ : Fact p.Prime := ⟨hp⟩
  have aux (u : Vec) (e : N u=N v) (h : (u.x:ZMod p)^2+(u.y:ZMod p)^2≠0) :
      ToPoint p u k := by
    have eu : k^2+((u.x:ZMod p)^2+(u.y:ZMod p)^2+(u.z:ZMod p)^2)=0 := by
      rw [← e] at g
      simpa [N,dot,sq] using g
    obtain ⟨A,B,a,b,b1,b2,b3⟩ := eigen_plane _ _ _ _ h eu
    have cast (z : ZMod p) : ((z.val:ℤ):ZMod p)=z := by simp
    obtain ⟨r,s,t,f,n,m,o⟩ := L p hp.pos A.val B.val (by rw [cast,cast];exact a)
    rw [cast,cast] at m o
    obtain ⟨w,g1,g2⟩ := turns_eigen hp.pos r s t f n (turn_div u r s t f a b m o)
    refine ⟨w,bar ⟨r,s,t,f⟩,g1,by simpa [mag,bar] using n,g2,?_⟩
    have H := eigen_poly _ _ _ _ _ _ _ _ _ _ b b1 b2 b3 m o
    simp only [Eigen,mul,pureQ,bar]
    push_cast
    refine ⟨?_,?_,?_,?_⟩
    · convert H.1 using 1;ring
    · convert H.2.1 using 1 <;> ring
    · convert H.2.2.1 using 1 <;> ring
    · convert H.2.2.2 using 1 <;> ring
  by_cases a : (v.x:ZMod p)^2+(v.y:ZMod p)^2≠0
  · exact aux v rfl a
  by_cases b : (v.y:ZMod p)^2+(v.z:ZMod p)^2≠0
  · exact cycle_point (cycle_point (aux (cyc v) (cyc_mag _) b))
  have c : (v.z:ZMod p)^2+(v.x:ZMod p)^2≠0 := by
    intro f
    have two : (2:ZMod p)≠0 := by
      have h := ZMod.natCast_eq_zero_iff 2 p
      exact_mod_cast mt h.mp (Nat.not_dvd_of_pos_of_lt (by decide) ho)
    have j : k^2+((v.x:ZMod p)^2+(v.y:ZMod p)^2+(v.z:ZMod p)^2)=0 := by
      simpa [N,dot,sq] using g
    apply (mul_ne_zero two (pow_ne_zero 2 hk))
    push Not at a b
    linear_combination 2*j-a-b-f
  exact cycle_point (aux (cyc (cyc v)) (by rw [cyc_mag,cyc_mag]) c)

/-- The eight integral units act on the left. -/
def base (i : Fin 4) : Q :=
  if i.val=0 then ⟨1,0,0,0⟩ else if i.val=1 then ⟨0,1,0,0⟩ else
  if i.val=2 then ⟨0,0,1,0⟩ else ⟨0,0,0,1⟩

def unit (i : Fin 4 × Bool) := sizeQ (if i.2 then 1 else -1) (base i.1)
def flipU (i : Fin 4 × Bool) (w : Vec) : Vec :=
  ⟨if i.1.val=0 ∨ i.1.val=1 then w.x else -w.x,
   if i.1.val=0 ∨ i.1.val=2 then w.y else -w.y,
   if i.1.val=0 ∨ i.1.val=3 then w.z else -w.z⟩

lemma unit_good (i : Fin 4 × Bool) (w : Vec) :
    spin (unit i) w (flipU i w) ∧ N (flipU i w)=N w ∧ mag (unit i)=1 := by
  rcases i with ⟨i,j⟩
  fin_cases i <;> cases j <;> norm_num [spin,mul,unit,base,flipU,sizeQ,mag,N,dot,pureQ,Q.mk.injEq]

lemma unit_unique {i j : Fin 4 × Bool} (e : unit i=unit j) : i=j := by
  have chk : ∀ a b : Fin 4 × Bool,
      (unit a).r=(unit b).r → (unit a).x=(unit b).x →
      (unit a).y=(unit b).y → (unit a).z=(unit b).z → a=b := by decide +kernel
  exact chk _ _ (congrArg Q.r e) (congrArg Q.x e) (congrArg Q.y e) (congrArg Q.z e)

lemma eigen_unit {p : ℕ} {k : ZMod p} {v : Vec} {a : Q} (h : Eigen p k v a)
    (i : Q) : Eigen p k v (mul i a) := by
  unfold Eigen
  rw [assoc]
  let b := mul a (pureQ v)
  change (b.r : ZMod p) = -k*a.r ∧ (b.x : ZMod p) = -k*a.x ∧
    (b.y : ZMod p) = -k*a.y ∧ (b.z : ZMod p) = -k*a.z at h
  change ((mul i b).r : ZMod p) = _ ∧ ((mul i b).x : ZMod p) = _ ∧
    ((mul i b).y : ZMod p) = _ ∧ ((mul i b).z : ZMod p) = _
  simp only [mul]
  push_cast
  rw [h.1,h.2.1,h.2.2.1,h.2.2.2]
  exact ⟨by ring,by ring,by ring,by ring⟩

lemma eigen_unique {p : ℕ} (hp : p.Prime) {k l : ZMod p} {v : Vec} {a : Q}
    (m : mag a = p) (h : Eigen p k v a) (g : Eigen p l v a) : k=l := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_contra z
  have step {x : ℤ} (e : -k*(x:ZMod p) = -l*x) : (p:ℤ)∣x := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    by_contra hx
    exact z (neg_injective (mul_right_cancel₀ hx e))
  obtain ⟨a1,e1⟩ := step (h.1.symm.trans g.1)
  obtain ⟨a2,e2⟩ := step (h.2.1.symm.trans g.2.1)
  obtain ⟨a3,e3⟩ := step (h.2.2.1.symm.trans g.2.2.1)
  obtain ⟨a4,e4⟩ := step (h.2.2.2.symm.trans g.2.2.2)
  have b : (p:ℤ)^2 ∣ p := by
    refine ⟨a1^2+a2^2+a3^2+a4^2,?_⟩
    unfold mag at m
    rw [e1,e2,e3,e4] at m
    linear_combination -m
  have u := Int.le_of_dvd (show (0:ℤ)<p by exact_mod_cast hp.pos) b
  nlinarith [show (2:ℤ)≤p by exact_mod_cast hp.two_le]

lemma cancel_spin (a b c : Q) (h : 0 < mag c) (e : mul a c = mul b c) : a=b := by
  have inv (q : Q) : mul (mul q c) (bar c)=sizeQ (mag c) q := by
    simp only [mul,sizeQ,bar,mag];congr 1 <;> ring
  have u := inv a
  rw [e,inv] at u
  cases a;cases b
  simp only [sizeQ,Q.mk.injEq,mul_right_inj' h.ne'] at u
  symm; simp only [Q.mk.injEq]; exact u

abbrev Label := Bool × Fin 4 × Bool

theorem supply (L : Lift) {v : Vec} {D p : ℕ} (hv : N v=D)
    (sp : A004432PrimeMass.Split D p) :
    ∃ (W : Label → Vec) (A : Label → Q), Function.Injective A ∧
    ∀ i, N (W i)=D ∧ mag (A i)=p ∧ spin (A i) v (W i) := by
  obtain ⟨hp,ho,k,hk,h⟩ := sp
  let _ : Fact p.Prime := ⟨hp⟩
  let l : Bool → ZMod p := fun d => if d then k else -k
  have inj : Function.Injective l := by
    have h2 : (2:ZMod p)≠0 := by
      have e := ZMod.natCast_eq_zero_iff 2 p
      exact_mod_cast mt e.mp (Nat.not_dvd_of_pos_of_lt (by decide) ho)
    have g : k≠ -k := fun e => mul_ne_zero h2 hk (by rw [two_mul];exact add_eq_zero_iff_eq_neg.mpr e)
    rintro (_|_) (_|_) e <;> first | rfl | exact (g e).elim | exact (g e.symm).elim
  have pnt (b : Bool) : ToPoint p v (l b) := by
    apply eigen_source L hp ho
    · cases b <;> simpa [l] using hk
    · rw [hv]
      cases b <;> simpa [l] using h
  unfold ToPoint at pnt
  choose W A hs using pnt
  let a (i : Label) := mul (unit i.2) (A i.1)
  have eq (i : Label) : mag (a i)=p := by
    have g := factor (bar (unit i.2)) (A i.1)
    rw [show bar (bar (unit i.2))=unit i.2 by simp [bar],
      show mag (bar (unit i.2))=1 by simpa [bar,mag] using (unit_good i.2 v).2.2,
      one_mul,(hs i.1).2.1] at g
    exact g
  refine ⟨fun i => flipU i.2 (W i.1),a,?_,?_⟩
  · rintro ⟨b,i⟩ ⟨c,j⟩ e
    have e1 : b=c := by
      apply inj
      apply eigen_unique hp (eq (b,i)) (eigen_unit (hs b).2.2.2 (unit i))
      rw [e]
      exact eigen_unit (hs c).2.2.2 (unit j)
    subst c
    have e2 : i=j := unit_unique (cancel_spin _ _ (A b)
      (by rw [(hs b).2.1];exact_mod_cast hp.pos) e)
    rw [e2]
  · intro i
    have hU := unit_good i.2 (W i.1)
    exact ⟨hU.2.1.trans ((hs _).1.trans hv),eq i,together hU.1 (hs _).2.2.1⟩

#print axioms supply

def drift (r b c d : ℤ) (v : Vec) : Vec :=
  ⟨-(c^2+d^2)*v.x+(b*c-r*d)*v.y+(b*d+r*c)*v.z,
   (b*c+r*d)*v.x-(b^2+d^2)*v.y+(c*d-r*b)*v.z,
   (b*d-r*c)*v.x+(c*d+r*b)*v.y-(b^2+c^2)*v.z⟩

def total (v : Vec) := v.x+v.y+v.z
lemma drift_sum (r b c d : ℤ) {v : Vec} (x : v.x%2=1) (y : v.y%2=1) (z : v.z%2=1) :
    2 ∣ total (drift r b c d v) := by
  let u := Vec.mk (v.x/2) (v.y/2) (v.z/2)
  have eq : v=⟨2*u.x+1,2*u.y+1,2*u.z+1⟩ := by
    cases v; simp only [u, Vec.mk.injEq] at *;omega
  refine ⟨total (drift r b c d u)+b*c+b*d+c*d-b^2-c^2-d^2,?_⟩
  conv => lhs; rw [eq]
  simp only [drift,total]
  ring

lemma drift_eq {a : Q} {v w : Vec} (h : spin a v w) :
    sm (mag a) (sub w v)=sm 2 (drift a.r a.x a.y a.z v) := by
  have g := congrArg (fun b => mul b (bar a)) h
  unfold spin at h
  change mul (mul a (pureQ v)) (bar a) = mul (mul (pureQ w) a) (bar a) at g
  simp only [mul,bar,pureQ,Q.mk.injEq] at g
  simp only [sm,sub,mag,drift,Vec.mk.injEq]
  refine ⟨?_,?_,?_⟩
  · linear_combination -g.2.1
  · linear_combination -g.2.2.1
  · linear_combination -g.2.2.2

def congruent (v w : Vec) := w.x%2=v.x%2 ∧ w.y%2=v.y%2 ∧ w.z%2=v.z%2 ∧
    (v.x%2=1 → v.y%2=1 → v.z%2=1 → total w%4=total v%4)

lemma odd_spin {a : Q} {v w : Vec} (h : spin a v w) (o : mag a%2=1) : congruent v w := by
  let u := drift a.r a.x a.y a.z v
  have g : sm (mag a) (sub w v)=sm 2 u := drift_eq h
  simp only [sm,sub,Vec.mk.injEq] at g
  have h1 {x y : ℤ} (e : mag a*x=2*y) : 2 ∣ x := by
    have k : (mag a*x)%2=0 := by rw [e];omega
    rw [Int.mul_emod,o,one_mul] at k
    omega
  have p := h1 g.1
  have q := h1 g.2.1
  have r := h1 g.2.2
  refine ⟨by omega,by omega,by omega,?_⟩
  intro x y z
  have b : 2∣total u := drift_sum _ _ _ _ x y z
  have e : mag a * (total w-total v)=2*total u := by
    unfold total;linear_combination g.1 + g.2.1 + g.2.2
  have k : (mag a * (total w-total v))%4=0 := by rw [e];omega
  rw [Int.mul_emod] at k
  rcases (by omega : mag a%4=1 ∨ mag a%4=3) with t | t <;> rw [t] at k <;> omega
set_option maxHeartbeats 600000 in

/-- Each odd-norm image occupies at most half of the unrestricted sphere.
In the case of three odd coordinates the sum has fixed residue modulo four.
Otherwise the position of the even coordinate is fixed. -/
lemma larger {v : Vec} {D : ℕ} (hv : N v=D)
    (hd : D%8=3 ∨ D%8=6) (W : Finset Vec)
    (hW : ∀ w∈W, N w=D ∧ congruent v w) :
    ∃ U : Finset Vec, (∀ u∈U, N u=D) ∧ U.card=2*W.card := by
  let f : Vec → Vec := if D%8=3 then neg else cyc
  have fi : Function.Injective f := by
    intro x y
    cases x;cases y;unfold f
    split <;> simp [neg,sm,cyc,and_left_comm,and_comm]
  have norm (x : Vec) : N (f x)=N x := by
    unfold f;split
    · simp only [N,dot,neg,sm];ring
    · exact cyc_mag _
  have b : v.x^2+v.y^2+v.z^2=D := by simpa only [N,dot,sq] using hv
  have a1 := sq_four v.x
  have a2 := sq_four v.y
  have a3 := sq_four v.z
  have pattern : v.x%2+v.y%2+v.z%2=(D:ℤ)%4 := by omega
  clear b a1 a2 a3
  have dist : Disjoint W (W.image f) := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw'
    obtain ⟨_,wx,wy,wz,te⟩ := hW _ hw
    obtain ⟨_,zx,zy,zz,tz⟩ := hW _ hz
    unfold f at wx wy wz te
    split at wx <;> rename_i hg
    · have hx : v.x%2=1 := by omega
      have hy : v.y%2=1 := by omega
      have hz1 : v.z%2=1 := by omega
      have e := te hx hy hz1
      have g := tz hx hy hz1
      simp only [if_pos hg,total,neg,sm] at e g
      omega
    · simp only [if_neg hg,cyc] at wx wy wz
      have ey : v.y%2=v.x%2 := zy.symm.trans wx
      have ez : v.z%2=v.x%2 := (zz.symm.trans wy).trans ey
      rw [ey,ez] at pattern
      clear wx wy wz zx zy zz
      omega
  refine ⟨W ∪ W.image f,?_,?_⟩
  · intro u hu
    rcases mem_union.mp hu with h | h
    · exact (hW _ h).1
    obtain ⟨w,hw,rfl⟩ := mem_image.mp h
    exact (norm w).trans (hW _ hw).1
  · rw [card_union_of_disjoint dist, card_image_of_injective _ fi, two_mul]

lemma half_cap {v : Vec} {D : ℕ} (hv : N v=D)
    (hd : D%8=3 ∨ D%8=6) (W : Finset Vec)
    (hW : ∀ w∈W, N w=D ∧ congruent v w)
    {t m k : ℤ} (ht : t%3≠0) (hm : m%3=2)
    (hscale : m=k^2*D) (hk : k≠0)
    {B : ℕ} (cap : ∀ X : Finset Vec, (∀ v ∈ X, Fr m t v) → X.card≤B) :
    W.card ≤ 6*B := by
  obtain ⟨u,hu,he⟩ := larger hv hd W hW
  have g := sphere_cap ht hm hscale hk cap u hu
  omega

#print axioms half_cap

end Rows
end PowerEight.Fan.Ham
