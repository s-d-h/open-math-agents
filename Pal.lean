import Mirror
open Finset
namespace PowerEight.Fan.Mirror
open PowerEight.Fan.Bound
variable {m t : ℤ} {i j : Fin 3} {v w u z : Vec}
namespace Walk

end Walk

/-- All odd primes below the cutoff, other than three, are inert. -/
def Dry (m : ℤ) (L : ℕ) := ∀ p : ℕ, p.Prime → 3 < p → p < L →
  ∀ k : ZMod p, k^2 + (m:ZMod p) ≠ 0

lemma tangent_square {F : Type*} [Field F] (x y z a b c : F)
    (h : x^2+y^2+z^2=0) (g : x*a+y*b+z*c=0) (e : z≠0) :
    ∃ k : F, k^2+(a^2+b^2+c^2)=0 := by
  refine ⟨(x*b-y*a)/z,?_⟩
  field_simp
  linear_combination (a^2+b^2)*h + (z*c-x*a-y*b)*g

lemma all_tangent {F : Type*} [Field F] (x y z a b c : F)
    (h : x^2+y^2+z^2=0) (g : x*a+y*b+z*c=0)
    (e : ∀ k : F, k^2+(a^2+b^2+c^2)≠0) : x=0 ∧ y=0 ∧ z=0 := by
  refine ⟨?_,?_,?_⟩ <;> by_contra k
  · obtain ⟨s,f⟩ := tangent_square y z x b c a (by linear_combination h)
      (by linear_combination g) k
    exact e s (by linear_combination f)
  · obtain ⟨s,f⟩ := tangent_square z x y c a b (by linear_combination h)
      (by linear_combination g) k
    exact e s (by linear_combination f)
  · obtain ⟨s,f⟩ := tangent_square x y z a b c h g k
    exact e s f

lemma inert_divisor {L p : ℕ} (d : Dry m L) (hp : p.Prime)
    (ho : 3 < p) (hl : p < L) (hv : N v=m) (hn : (p:ℤ)∣N u)
    (hx : (p:ℤ)∣dot u v) : Dvd p u := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hn hx
  have y := d p hp ho hl
  rw [← hv] at y
  simp only [Dvd,N,dot,←sq,←ZMod.intCast_zmod_eq_zero_iff_dvd] at y hn hx ⊢
  push_cast at y hn hx
  exact all_tangent _ _ _ _ _ _ hn hx y

lemma norm_scale (a : ℤ) (v : Vec) : N (sm a v)=a^2*N v := by simp only [N,dot,sm];ring

def Short (u : Vec) := ∀ p : ℕ, 1<p → ¬Dvd p u

lemma get_short (h : 0<N u) : ∃ (k : ℤ) (v : Vec), 0<k ∧ u=sm k v ∧ Short v := by
  let f := fun n : ℕ => ∃ (k : ℤ) (v : Vec), 0<k ∧ u=sm k v ∧ N v=n
  have e : ∃ n, f n := ⟨(N u).toNat,1,u,by decide,by simp [sm],by omega⟩
  classical
  let n := Nat.find e
  obtain ⟨k,v,g,q,b⟩ := (Nat.find_spec e : f n)
  refine ⟨k,v,g,q,?_⟩
  intro p hp hd
  obtain ⟨w,rfl⟩ := mul_witness hd
  rw [q,norm_scale,norm_scale] at h
  rw [norm_scale] at b
  have p0 : (1:ℤ)<p := by omega
  have w0 : 0<N w := by
    by_contra! t
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg k)
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) t))) h
  have lt : (N w).toNat < n := by
    have t : 1<(p:ℤ)^2 := by nlinarith
    have e1 := mul_lt_mul_of_pos_right t w0
    omega
  apply Nat.find_min e lt
  refine ⟨k*p,w,by positivity,?_,by omega⟩
  rw [q]
  simp only [sm];congr 1 <;> ring

lemma small_factor {n : ℤ} (pos : 0<n) (h4 : ¬4 ∣ n) (h9 : ¬9∣n)
    (h : ∀ p : ℕ, p.Prime → 3<p → ¬(p:ℤ)∣n) :
    n=1 ∨ n=2 ∨ n=3 ∨ n=6 := by
  have part {a : ℕ} (e : 0<a) (hn : (a:ℤ) ∣ n) (f : ¬2 ∣ a) (g : ¬3 ∣ a) :
      a=1 := by
    by_contra ha
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd ha
    have p3 : 3<p := by
      have := hp.two_le
      by_contra! t
      rcases (show p=2 ∨ p=3 by omega) with rfl|rfl <;> contradiction
    exact h p hp p3 (dvd_trans (by exact_mod_cast d : (p:ℤ)∣a) hn)
  by_cases e : 2∣n <;> by_cases f : 3∣n
  · have := part (a:=(n/6).toNat) (by omega) (by exact ⟨6,by omega⟩) (by omega) (by omega);omega
  · have := part (a:=(n/2).toNat) (by omega) (by exact ⟨2,by omega⟩) (by omega) (by omega);omega
  · have := part (a:=(n/3).toNat) (by omega) (by exact ⟨3,by omega⟩) (by omega) (by omega);omega
  · have := part (a:=n.toNat) (by omega) (by exact ⟨1,by omega⟩) (by omega) (by omega);omega

def Smooth (u : Vec) (L : ℕ) := ∀ p : ℕ, p.Prime → 3<p → (p:ℤ)∣N u → p<L

lemma reduce_dir {L : ℕ} (d : Dry m L) (hv : N v=m) (n : 0<N u)
    (h9 : ¬9∣N u) (s : Smooth u L) {a : ℤ} (e : 2*dot u v=a*N u) :
    ∃ (b : ℤ) (w : Vec), 0<b ∧ u=sm b w ∧ ¬3 ∣ b ∧
      (N w=1 ∨ N w=2 ∨ N w=3 ∨ N w=6) := by
  obtain ⟨b,w,hb,rfl,hw⟩ := get_short n
  unfold Smooth at s
  rw [norm_scale] at s n h9
  have h3 : ¬3∣b := by
    intro g
    apply h9
    exact dvd_mul_of_dvd_left (show 9∣b^2 by exact pow_dvd_pow_of_dvd g 2) _
  have hw0 : 0<N w := pos_of_mul_pos_right n (sq_nonneg _)
  refine ⟨b,w,hb,rfl,h3,small_factor hw0 ?_ ?_ ?_⟩
  · intro h
    apply hw 2 (by decide)
    simp only [Dvd]
    simp only [N,dot,←sq] at h
    have := sq_four w.x;have := sq_four w.y;have := sq_four w.z;omega
  · exact fun g => h9 (dvd_mul_of_dvd_right g _)
  intro p hp ho hv'
  have hl := s p hp ho (dvd_mul_of_dvd_right hv' _)
  apply hw p (by omega)
  apply inert_divisor d hp ho hl hv hv'
  rw [norm_scale] at e
  have e2 : 2*dot w v = a*b*N w := by
    apply mul_left_cancel₀ hb.ne'
    simp only [sm,dot] at e ⊢
    linear_combination e
  have p2 : ¬(p:ℤ)∣2 := by
    intro u
    have := Int.le_of_dvd (by decide : (0:ℤ)<2) u
    omega
  have pf : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  apply (pf.dvd_mul.mp (show (p:ℤ)∣2*dot w v by rw [e2];exact dvd_mul_of_dvd_right hv' _)).resolve_left p2

/-- The direction at the middle of a maximal match is one of six lines. -/
def Ax (w : Vec) :=
  (w.x=0 ∧ w.y=0 ∧ (w.z=1 ∨ w.z= -1)) ∨
  (w.z=0 ∧ w.y= -w.x ∧ (w.x=1 ∨ w.x= -1))

def Mid (w : Vec) :=
  (w.x=w.z ∧ w.y= -w.z ∧ (w.z=1 ∨ w.z= -1)) ∨
  (w.x= -2*w.z ∧ w.y= -w.z ∧ (w.z=1 ∨ w.z= -1)) ∨
  (w.x=w.z ∧ w.y=2*w.z ∧ (w.z=1 ∨ w.z= -1)) ∨
  (w.y= -w.x ∧ w.z= -2*w.x ∧ (w.x=1 ∨ w.x= -1))

lemma classify {w : Vec} (h : N w=1 ∨ N w=2 ∨ N w=3 ∨ N w=6)
    (t : 3 ∣ w.x+w.y) (p : 3∣N w → 3∣plus w) :
    (¬3 ∣ N w ∧ Ax w) ∨ (3 ∣ N w ∧ Mid w) := by
  have check : ∀ i j k : Fin 5, let u : Vec := ⟨(i.val:ℤ)-2,(j.val:ℤ)-2,(k.val:ℤ)-2⟩
      (N u=1 ∨ N u=2 ∨ N u=3 ∨ N u=6) → (3 ∣ u.x+u.y) → (3∣N u → 3∣plus u) →
      (¬3 ∣ N u ∧ Ax u) ∨ (3 ∣ N u ∧ Mid u) := by
    unfold Ax Mid
    decide +kernel
  obtain ⟨x,y,z⟩ := w
  have bound {a : ℤ} (h : a^2≤6) : -2≤a ∧ a≤2 := by
    constructor <;> by_contra! g <;> nlinarith
  have b : x^2+y^2+z^2 ≤ 6 := by
    simp only [N,dot,←sq] at h;omega
  have bx := bound (a:=x) (by linarith [sq_nonneg y,sq_nonneg z])
  have by' := bound (a:=y) (by linarith [sq_nonneg x,sq_nonneg z])
  have bz := bound (a:=z) (by linarith [sq_nonneg x,sq_nonneg y])
  have c := check ⟨(x+2).toNat,by omega⟩ ⟨(y+2).toNat,by omega⟩ ⟨(z+2).toNat,by omega⟩
  dsimp only at c
  rw [show (↑(x+2).toNat:ℤ)-2=x by omega,show (↑(y+2).toNat:ℤ)-2=y by omega,
    show (↑(z+2).toNat:ℤ)-2=z by omega] at c
  exact c h t p

lemma ax_reflect (h : Ax u) {a : ℤ} (g : 2*dot u v=a*N u) (e : sub v w=sm a u) :
    ∃ b, w=rev b v := by
  cases w
  rcases h with ⟨x,y,z⟩|⟨z,y,x⟩
  · use true
    rcases z with z|z <;>
      simp only [sub,sm,Vec.mk.injEq,rev,dot,N,x,y,z,↓reduceIte] at g e ⊢ <;> omega
  · use false
    rcases x with x|x <;>
      simp only [sub,sm,Vec.mk.injEq,rev,dot,N,x,y,z,Bool.false_eq_true,↓reduceIte] at g e ⊢ <;> omega

lemma mid_reflect (h : Mid u) {a : ℤ} (g : 2*dot u v=a*N u) (e : sub v w=sm a u) :
    ∃ b, ∃ j, forward j v (rev b w) := by
  rcases h with ⟨x,y,z⟩ | ⟨x,y,z⟩ | ⟨x,y,z⟩ | ⟨y,z,x⟩
  · refine ⟨true,0,?_⟩
    rcases z with z|z <;> norm_num [sub,sm,Vec.mk.injEq,rev,dot,N,x,y,z,forward,tr3,act] at g e ⊢ <;> omega
  · refine ⟨false,1,?_⟩
    rcases z with z|z <;> norm_num [sub,sm,Vec.mk.injEq,rev,dot,N,x,y,z,forward,tr3,act] at g e ⊢ <;> omega
  · refine ⟨false,2,?_⟩
    rcases z with z|z <;> norm_num [sub,sm,Vec.mk.injEq,rev,dot,N,x,y,z,forward,tr3,act] at g e ⊢ <;> omega
  · refine ⟨false,0,?_⟩
    rcases x with x|x <;> norm_num [sub,sm,Vec.mk.injEq,rev,dot,N,x,y,z,forward,tr3,act] at g e ⊢ <;> omega

#print axioms reduce_dir
#print axioms classify
#print axioms mid_reflect

namespace Walk
variable {P Q : Walk m t} {a b i : ℤ}

lemma mirror_all (ht : t%3≠0) {s : Bool} {c : ℤ}
    (h : Q.x i=rev s (P.x (c-i))) :
    ∀ j, Q.x j=rev s (P.x (c-j)) := by
  let jmp := fun j => Q.x j=rev s (P.x (c-j))
  have nxt (j : ℤ) (e : jmp j) : jmp (j+1) := by
    have h1 := reverse s (P.move (c-(j+1)))
    rw [show c-(j+1)+1=c-j by omega,← show Q.x j=_ from e] at h1
    exact (right_unique ht (Q.fr j) (Q.fr _) (fr_rev _ (P.fr _)) (Q.move j) h1).2
  have prev (j : ℤ) (e : jmp (j+1)) : jmp j := by
    have h1 := reverse s (P.move (c-(j+1)))
    rw [show c-(j+1)+1=c-j by omega,← show Q.x (j+1)=_ from e] at h1
    exact (left_unique ht (Q.fr j) (Q.fr _) (fr_rev _ (P.fr _)) (Q.move j) h1).2
  intro j
  rcases le_total i j with g|g
  · induction j,g using Int.leInduction with
    | base => exact h
    | succ j _ ih => exact nxt j ih
  · have aux : ∀ k, -i ≤ k → jmp (-k) := by
      intro k l
      induction k,l using Int.leInduction with
      | base => rwa [neg_neg]
      | succ k _ ih => exact prev _ (by rwa [show -(k+1)+1=-k by omega])
    simpa only [neg_neg] using aux (-j) (by omega)

def Mirrors (P : Walk m t) (a b c : ℤ) :=
  ∃ s, ∀ j, a ≤ j → j < b → P.d j = barD s (P.d (c-1-j))

lemma mirror_word (ht : t%3≠0) (g : P.Same Q a b) {s : Bool} {c : ℤ}
    (h : Q.x i=rev s (P.x (c-i))) : P.Mirrors a b c := by
  refine ⟨s,?_⟩
  intro j l r
  have q := reverse s (P.move (c-1-j))
  rw [show c-1-j+1=c-j by omega,← mirror_all ht h j] at q
  exact (g j l r).trans (right_unique ht (Q.fr j) (Q.fr _) (fr_rev _ (P.fr _)) (Q.move j) q).1

lemma orth {p : ℤ} {u : Vec} (hp : 0<p) (e : P.diff Q i=sm p u) :
    2*dot u (P.x i)=p*N u := by
  have q := scaled_orthogonal hp e
  have f := congrArg (dot u) e
  simp only [diff,sub,add,sm,dot,N] at f q ⊢
  linarith only [q,f]

lemma dir_case {L : ℕ} (d : Dry m L) (ht : t%3≠0)
    {p : ℤ} {u : Vec} (hp : 0<p) (e : P.diff Q i=sm p u) (n : 0<N u)
    (h9 : ¬9∣N u) (s : Smooth u L) (h : 3∣N u → 3∣plus u) :
    (¬3∣N u ∧ ∃ B, Q.x i=rev B (P.x i)) ∨
    (3∣N u ∧ ∃ B, Q.x i=rev B (P.x (i+1))) := by
  have hn : N (P.x i)=m := by simpa only [N,dot,←sq] using (P.fr i).norm
  have t1 := tangent ht hp e
  have f := orth hp e
  obtain ⟨b,w,hb,rfl,h3,hw⟩ := reduce_dir d hn n h9 s f
  have fac {a : ℤ} : 3∣b*a ↔ 3∣a := by
    rw [(by decide : Prime (3:ℤ)).dvd_mul,or_iff_right h3]
  have tv : 3∣w.x+w.y := by
    rw [← fac,mul_add]
    exact t1
  have fac2 : 3∣N (sm b w) ↔ 3∣N w := by rw [norm_scale,sq,mul_assoc,fac,fac]
  have pv : 3∣N w → 3∣plus w := by
    intro k
    rw [← fac]
    simpa only [plus,sm,mul_add,mul_sub] using h (fac2.mpr k)
  have e' : P.diff Q i=sm (p*b) w := by rw [e];simp only [sm,mul_assoc]
  have f' := orth (mul_pos hp hb) e'
  rw [fac2]
  rcases classify hw tv pv with ⟨q,c⟩|⟨q,c⟩
  · exact .inl ⟨q,ax_reflect c f' e'⟩
  obtain ⟨B,j,mv⟩ := mid_reflect c f' e'
  have z := (right_unique ht (P.fr i) (P.fr _) (fr_rev B (Q.fr i)) (P.move i) mv).2
  exact .inr ⟨q,B,by rw [z,rev_rev]⟩

#print axioms dir_case
#print axioms mirror_word
end Walk
end PowerEight.Fan.Mirror
