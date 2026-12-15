import Mirror
namespace PowerEight.Fan.FanPrime
open PowerEight.Fan.Bound Mirror

variable {m t : ℤ} {p : ℕ} {v w : Vec}

/-- The projective parameters of the isotropic lines.
Index p denotes the point at infinity. -/
def normal (a b : ℤ) (p i : ℕ) : Vec :=
  if i=p then ⟨1,a,b⟩
  else ⟨1+(i:ℤ)^2,((i:ℤ)^2-1)*a-2*i*b,((i:ℤ)^2-1)*b+2*i*a⟩

lemma quadratic {K : Type*} [Field K] (h2 : (2:K)≠0)
    (x y z k : K) (e : k^2=z^2-(x+y)*(x-y)) (h : x+y≠0) :
    ∃ i j : K, (x+y)*i^2-2*z*i+(x-y)=0 ∧
      (x+y)*j^2-2*z*j+(x-y)=0 ∧ (k≠0 → i≠j) := by
  refine ⟨(z+k)/(x+y),(z-k)/(x+y),?_,?_,?_⟩
  · field_simp
    linear_combination e
  · field_simp
    linear_combination e
  intro hk eq
  have H := (div_left_inj' h).mp eq
  apply (mul_ne_zero h2 hk)
  linear_combination H

lemma params (hp : p.Prime) (p3 : 3<p) {a b : ℤ}
    (hab : (p:ℤ)∣1+a^2+b^2) (v : Vec) (k : ZMod p)
    (he : k^2+(N v:ZMod p)=0) :
    ∃ i j : ℕ, i≤p ∧ j≤p ∧ (p:ℤ)∣dot (normal a b p i) v ∧
      (p:ℤ)∣dot (normal a b p j) v ∧ (k≠0 → i≠j) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h2 : (2:ZMod p) ≠ 0 := by
    have h : ¬(p:ℤ)∣2 := fun q => by have := Int.le_of_dvd (by decide) q;omega
    simpa using (mt (ZMod.intCast_zmod_eq_zero_iff_dvd (2:ℤ) p).mp h)
  let x := (v.x:ZMod p)
  let y := (a:ZMod p)*v.y+b*v.z
  let z := (b:ZMod p)*v.y-a*v.z
  have e : k^2=z^2-(x+y)*(x-y) := by
    have u := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hab
    unfold x y z
    simp only [N,dot] at he
    push_cast at he u
    linear_combination he - ((v.y:ZMod p)^2+v.z^2)*u
  have aux {s : ZMod p} (h : (x+y)*s^2-2*z*s+(x-y)=0) :
      (p:ℤ)∣dot (normal a b p s.val) v := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    simp only [normal,if_neg (ne_of_lt s.val_lt),dot]
    push_cast
    rw [ZMod.natCast_zmod_val]
    unfold x y z at h
    linear_combination h
  by_cases h : x+y=0
  · have inf : (p:ℤ)∣dot (normal a b p p) v := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      simp only [normal,if_pos,dot]
      push_cast
      unfold x y at h
      linear_combination h
    by_cases hz : z=0
    · exact ⟨p,p,le_rfl,le_rfl,inf,inf,fun hk => (hk (sq_eq_zero_iff.mp
        (by rw [e,h,hz];ring))).elim⟩
    let s := (x-y)/(2*z)
    refine ⟨p,s.val,le_rfl,s.val_lt.le,inf,aux ?_,fun _ => s.val_lt.ne'⟩
    rw [h,zero_mul,zero_sub,show 2*z*s=x-y from mul_div_cancel₀ _ (mul_ne_zero h2 hz)]
    ring
  obtain ⟨i,j,q,r,s⟩ := quadratic h2 x y z k e h
  refine ⟨i.val,j.val,i.val_lt.le,j.val_lt.le,aux q,aux r,fun hk eq => s hk ?_⟩
  simpa using congrArg (fun n : ℕ => (n:ZMod p)) eq

#print axioms params

structure Wheel where
  a : ℤ
  b : ℤ
  mat : ℕ → Mat
  mult : ℕ → Vec
  next : ℕ → ℕ → ℕ
  side : ℕ → ℕ → ℕ
  prev : ℕ → ℕ → ℕ
  inv : ℕ → ℕ

namespace Wheel
variable {F : Wheel}

def rowOK (p : ℕ) (r u : Vec) (c : ℤ) := Dvd p (sub r (sm c u))

def nodeOK (F : Wheel) (p i : ℕ) :=
  let R := F.mat i
  let s := F.mult i
  let u := normal F.a F.b p i
  Rotation p R ∧ rowOK p R.a u s.x ∧ rowOK p R.b u s.y ∧ rowOK p R.c u s.z ∧
    F.inv i ≤ p ∧ F.mat (F.inv i)=transpose R

def edgeOK (F : Wheel) (p i d : ℕ) :=
  F.next i d ≤ p ∧ F.side i d < 3 ∧ F.prev i d ≤ p ∧
  F.next (F.prev i d) d=i ∧
  comp (F.mat (F.next i d)) (tr3 d) = comp (tr3 (F.side i d)) (F.mat i)

structure Sound (F : Wheel) (p : ℕ) : Prop where
  prime : p.Prime
  large : 3<p
  iso : (p:ℤ)∣1+F.a^2+F.b^2
  nodes : ∀ i, i≤p → F.nodeOK p i
  edges : ∀ i, i≤p → ∀ d, d<3 → F.edgeOK p i d

def Label (F : Wheel) (p i : ℕ) (v : Vec) := i≤p ∧ Dvd p (act (F.mat i) v)

lemma row_dvd {r u : Vec} {c : ℤ} (h : rowOK p r u c)
    (f : (p:ℤ)∣dot u v) : (p:ℤ)∣dot r v := by
  have e : dot r v=dot (sub r (sm c u)) v+c*dot u v := by simp only [dot,sub,sm];ring
  rw [e]
  exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_left h.1 _) (dvd_mul_of_dvd_left h.2.1 _))
    (dvd_mul_of_dvd_left h.2.2 _)) (dvd_mul_of_dvd_right f _)

lemma Sound.label (s : F.Sound p) {i : ℕ} (h : i≤p)
    (f : (p:ℤ)∣dot (normal F.a F.b p i) v) : F.Label p i v := by
  obtain ⟨_,x,y,z,_⟩ := s.nodes i h
  exact ⟨h,row_dvd x f,row_dvd y f,row_dvd z f⟩

lemma Sound.cover (s : F.Sound p) (f : Fr m t v) {k : ZMod p}
    (h : k^2+(m:ZMod p)=0) :
    ∃ i j, F.Label p i v ∧ F.Label p j v ∧ (k≠0 → i≠j) := by
  have e : N v=m := by simpa only [N,dot,sq] using f.norm
  obtain ⟨i,j,hi,hj,x,y,z⟩ := params s.prime s.large s.iso v k (by rwa [e])
  exact ⟨i,j,s.label hi x,s.label hj y,z⟩

lemma Sound.pr (s : F.Sound p) : Prime (p:ℤ) :=
  Int.prime_iff_natAbs_prime.mpr (by simpa using s.prime)

lemma Sound.not_three (s : F.Sound p) : ¬(p:ℤ)∣3 := by
  intro h
  have := Int.le_of_dvd (by decide) h
  have := s.large
  omega

lemma Sound.rotate (s : F.Sound p) {i : ℕ} (f : Fr m t v) (g : F.Label p i v) :
    ∃ w, Fr m t w ∧ act (F.mat i) v=sm p w := by
  apply f.rotate (s.nodes i g.1).1 _ g.2
  intro h
  have t := Int.dvd_iff_emod_eq_zero.mpr h
  have e : 3 ∣ p := by exact_mod_cast t
  exact (Nat.ne_of_lt s.large) ((Nat.dvd_prime s.prime).mp e |>.resolve_left (by decide))

#print axioms Sound.cover

lemma Sound.cancel (s : F.Sound p) (e : Dvd p (sm 3 v)) : Dvd p v :=
  ⟨(s.pr.dvd_mul.mp e.1).resolve_left s.not_three,
   (s.pr.dvd_mul.mp e.2.1).resolve_left s.not_three,
   (s.pr.dvd_mul.mp e.2.2).resolve_left s.not_three⟩

lemma left_right (i : Fin 3) (v : Vec) :
    act (transpose (tr3 i.val)) (act (tr3 i.val) v) = sm 3 (sm 3 v) := by
  fin_cases i <;> norm_num [act,dot,tr3,transpose,sm,Vec.mk.injEq] <;> constructor
  all_goals first | ring1 | constructor <;> ring

variable {d : Fin 3} {i : ℕ}

lemma Sound.comm (s : F.Sound p) (l : i ≤ p) (e : forward d v w) :
    act (tr3 (F.side i d.val)) (act (F.mat i) v) =
      sm 3 (act (F.mat (F.next i d.val)) w) := by
  rw [← act_comp,← (s.edges i l d.val d.isLt).2.2.2.2,act_comp,
    show act (tr3 d.val) v=sm 3 w from e,act_sm]

lemma Sound.advance (s : F.Sound p) (e : forward d v w) (a : F.Label p i v) :
    F.Label p (F.next i d.val) w := by
  refine ⟨(s.edges i a.1 d.val d.isLt).1,s.cancel ?_⟩
  rw [← s.comm a.1 e]
  exact dvd_act _ a.2

lemma Sound.retreat (s : F.Sound p) (e : forward d v w) (a : F.Label p i w) :
    F.Label p (F.prev i d.val) v := by
  obtain ⟨_,_,l,j,_⟩ := s.edges i a.1 d.val d.isLt
  let r : Fin 3 := ⟨_,(s.edges _ l d.val d.isLt).2.1⟩
  have h := s.comm l e
  rw [j] at h
  refine ⟨l,s.cancel (s.cancel ?_)⟩
  rw [← left_right r,h]
  have h1 : Dvd p (sm 3 (act (F.mat i) w)) :=
    ⟨dvd_mul_of_dvd_right a.2.1 _,dvd_mul_of_dvd_right a.2.2.1 _,dvd_mul_of_dvd_right a.2.2.2 _⟩
  exact dvd_act _ h1

lemma cancel_sm {q : ℤ} {v w : Vec} (h : q≠0) (e : sm q v=sm q w) : v=w := by
  cases v;cases w
  simpa only [sm,Vec.mk.injEq,mul_right_inj' h] using e

lemma Sound.image_forward (s : F.Sound p) (l : i≤p) (e : forward d v w) {a b : Vec}
    (a1 : act (F.mat i) v = sm p a)
    (b1 : act (F.mat (F.next i d.val)) w = sm p b) :
    forward ⟨_,(s.edges i l d.val d.isLt).2.1⟩ a b := by
  unfold forward
  apply cancel_sm (q:=(p:ℤ)) (by exact_mod_cast s.prime.ne_zero)
  have t := s.comm l e
  rw [a1,b1,act_sm,show sm 3 (sm p b)=sm p (sm 3 b) by simp only [sm];congr 1 <;> ring] at t
  exact t

lemma Sound.inverse (s : F.Sound p) {u : Vec} (a : F.Label p i v)
    (e : act (F.mat i) v=sm p u) : F.Label p (F.inv i) u ∧
      act (F.mat (F.inv i)) u=sm p v := by
  obtain ⟨r,_,_,_,l,j⟩ := s.nodes i a.1
  have h : act (F.mat (F.inv i)) u=sm p v := by
    apply cancel_sm (q:=(p:ℤ)) (by exact_mod_cast s.prime.ne_zero)
    rw [← act_sm,j,← e,← act_comp,r.1]
    simp only [act,dot,diag,sm,Vec.mk.injEq]
    constructor
    · ring
    constructor <;> ring
  refine ⟨⟨l,?_⟩,h⟩
  rw [h]
  exact ⟨dvd_mul_right _ _,dvd_mul_right _ _,dvd_mul_right _ _⟩

#print axioms Sound.rotate
#print axioms Sound.inverse
#print axioms Sound.advance
#print axioms Sound.retreat
#print axioms Sound.image_forward
end Wheel
end PowerEight.Fan.FanPrime
