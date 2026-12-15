import Pal
open Finset
namespace PowerEight.Fan.Mirror
open PowerEight.Fan.Bound
variable {m t : ℤ} {i j : Fin 3} {v w u z : Vec}

namespace Walk
variable {P Q : Walk m t} {a b i : ℤ}

lemma lower_pow (ht : t%3≠0) (g : P.Same Q a b) (le : a ≤ b)
    (h : 0<N (P.diff Q a)) : 3^(b-a).toNat ≤ N (P.diff Q a) := by
  let r := (b-a).toNat/2
  have hi : a+(r:ℤ)+r ≤ b := by dsimp [r];omega
  obtain ⟨u,hv⟩ := mul_witness (same_dvd ht g r (i:=a+r) le_rfl hi)
  have l := same_norm g (i:=a+r) (by omega) (by omega)
  rw [hv,norm_scale] at l
  have t1 : 1 ≤ N u := by
    by_contra! e
    have q := mul_nonpos_of_nonneg_of_nonpos
      (sq_nonneg ((3:ℤ)^(r+1))) (show N u ≤ 0 by omega)
    omega
  rw [← l]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) t1)
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by decide) (by dsimp [r];omega)

lemma extend (ht : t%3≠0) (g : P.Same Q a b) (le : a ≤ b)
    (h : 0<N (P.diff Q a)) : ∃ A B, A ≤ a ∧ b ≤ B ∧ P.Maximal Q A B := by
  suffices H : ∀ n : ℕ, N (P.diff Q a) < 3^((b-a).toNat+n) →
      ∃ A B, A ≤ a ∧ b ≤ B ∧ P.Maximal Q A B by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (N (P.diff Q a)) (by decide : (1:ℤ)<3)
    exact H n (lt_of_lt_of_le hn (pow_le_pow_right₀ (by decide) (by omega)))
  intro n
  induction n generalizing a b with
  | zero => exact fun q => absurd q (not_lt.mpr (lower_pow ht g le h))
  | succ n ih =>
    intro bound
    by_cases l : P.d (a-1) = Q.d (a-1)
    · have G : P.Same Q (a-1) b := by
        intro i i1 i2
        rcases i1.eq_or_lt with rfl|hh
        · exact l
        exact g _ (by omega) i2
      have E := same_norm G (i:=a) (by omega) le
      rw [E] at h bound
      rw [show (b-a).toNat+n.succ=(b-(a-1)).toNat+n by omega] at bound
      obtain ⟨A,B,j,k,q⟩ := ih G (by omega) h bound
      exact ⟨A,B,by omega,k,q⟩
    by_cases r : P.d b = Q.d b
    · have G : P.Same Q a (b+1) := by
        intro i i1 i2
        rcases (show i ≤ b by omega).eq_or_lt with rfl|hh
        · exact r
        exact g _ i1 hh
      rw [show (b-a).toNat+n.succ=(b+1-a).toNat+n by omega] at bound
      obtain ⟨A,B,j,k,q⟩ := ih G (by omega) h bound
      exact ⟨A,B,j,by omega,q⟩
    exact ⟨a,b,le_rfl,le_rfl,le,g,l,r⟩
#print axioms extend

def cost (m : ℤ) : ℤ := if m%4=3 then 4 else 2

lemma cost_pos (m : ℤ) : 0<cost m := by unfold cost;split <;> decide

lemma four (h : m%4=3) (f : Fr m t v) :
    v.x%2=1 ∧ v.y%2=1 ∧ v.z%2=1 := by
  have a := sq_four v.x
  have b := sq_four v.y
  have c := sq_four v.z
  have e := f.norm
  omega

lemma diff_cost (P Q : Walk m t) (i : ℤ) : cost m ∣ N (P.diff Q i) := by
  unfold cost
  split
  next q =>
    obtain ⟨a,b,c⟩ := four q (P.fr i)
    obtain ⟨d,e,f⟩ := four q (Q.fr i)
    have x := sq_four ((P.x i).x - (Q.x i).x)
    have y := sq_four ((P.x i).y - (Q.x i).y)
    have z := sq_four ((P.x i).z - (Q.x i).z)
    simp only [N,dot,diff,sub,←sq]
    omega
  refine ⟨m-dot (P.x i) (Q.x i),?_⟩
  simp only [N,dot,diff,sub]
  linear_combination (P.fr i).norm + (Q.fr i).norm

lemma strip (k : ℕ) {x : ℤ} (h : cost m ∣ 3^k*x) : cost m ∣ x := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ',mul_assoc] at h
    apply ih
    unfold cost at h ⊢
    by_cases q : m%4=3 <;> simp only [q,if_false,if_true] at h ⊢ <;> omega

lemma smooth_of_small {L : ℕ} {u : Vec} {x : ℤ} (e : N u=x ∨ N u=3*x)
    (h : 0<x) (l : x < cost m * L) (d : cost m ∣ x) : Smooth u L := by
  obtain ⟨y,rfl⟩ := d
  have cm := cost_pos m
  have hy : 0<y := pos_of_mul_pos_right h cm.le
  have hl := lt_of_mul_lt_mul_left l cm.le
  intro p hp p3 hd
  have pf : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have np : ¬(p:ℤ)∣3 := fun g => by have := Int.le_of_dvd (by decide) g;omega
  have nc : ¬(p:ℤ)∣cost m := by
    intro g
    have dv : (p:ℤ)∣2*2 := by
      unfold cost at g
      split at g
      · exact g
      · exact dvd_mul_of_dvd_left g _
    rcases pf.dvd_mul.mp dv with v|v <;> have := Int.le_of_dvd (by decide) v <;> omega
  have h1 : (p:ℤ)∣cost m*y := by
    rcases e with e|e <;> rw [e] at hd
    · exact hd
    exact (pf.dvd_mul.mp hd).resolve_left np
  have := Int.le_of_dvd hy ((pf.dvd_mul.mp h1).resolve_left nc)
  omega

lemma midpoint (ht : t%3≠0) (g : P.Maximal Q a b) (h : 0<N (P.diff Q a)) :
    ∃ (i : ℤ) (p x : ℤ) (u : Vec), 0<p ∧ P.diff Q i=sm p u ∧
    0<x ∧ N (P.diff Q a)=3^((b-a).toNat+2)*x ∧
    ((N u=x ∧ ¬3∣N u ∧ a+b=2*i) ∨
     (N u=3*x ∧ 3∣N u ∧ ¬9∣N u ∧ 3∣plus u ∧ a+b=2*i+1)) := by
  have le := g.1
  let r := (b-a).toNat/2
  let i := a+(r:ℤ)
  have l : a+r=i := rfl
  have q : i+r=b ∨ i+1+r=b := by dsimp [i,r];omega
  obtain ⟨u,hv⟩ := mul_witness (same_dvd ht g.2.1 r l.le (by omega))
  have n := same_norm g.2.1 (i:=i) (by omega) (by omega)
  rw [hv,norm_scale,← pow_mul] at n
  have pos : 0<N u := pos_of_mul_pos_right (n.symm ▸ h : 0<3^((r+1)*2)*N u) (by positivity)
  rcases q with q|q
  · refine ⟨i,_,N u,u,by positivity,hv,pos,?_,.inl ⟨rfl,exact_even ht g r l q hv,by omega⟩⟩
    rw [← n,show (r+1)*2=(b-a).toNat+2 by omega]
  obtain ⟨b3,d3,d9⟩ := exact_odd ht g r l q hv
  obtain ⟨x,e⟩ := d3
  refine ⟨i,_,x,u,by positivity,hv,by omega,?_,.inr ⟨e,⟨x,e⟩,d9,b3,by omega⟩⟩
  rw [← n,e,←mul_assoc,←pow_succ,show (r+1)*2+1=(b-a).toNat+2 by omega]

lemma at_max {L : ℕ} (d : Dry m L) (ht : t%3≠0)
    (g : P.Maximal Q a b) (h : 0<N (P.diff Q a)) :
    3^((b-a).toNat+2)*cost m ≤ N (P.diff Q a) ∧
    (3^((b-a).toNat+2)*(cost m * L) ≤ N (P.diff Q a) ∨ P.Mirrors a b (a+b)) := by
  obtain ⟨j,p,x,u,hp,hv,pos,n,co⟩ := midpoint ht g h
  have dv := diff_cost P Q a
  rw [n] at dv ⊢
  have dd := strip _ dv
  refine ⟨mul_le_mul_of_nonneg_left (Int.le_of_dvd pos dd) (by positivity),?_⟩
  rcases le_or_gt (cost m * L) x with e|e
  · exact .inl (mul_le_mul_of_nonneg_left e (by positivity))
  right
  have s : Smooth u L := smooth_of_small (co.imp And.left And.left) pos e dd
  have nn : 0<N u := by rcases co with f|f <;> rw [f.1] <;> omega
  have nine : ¬9∣N u := by
    rcases co with f|f
    · exact fun z => f.2.1 (dvd_trans (by decide : (3:ℤ)∣9) z)
    exact f.2.2.1
  have pl : 3∣N u → 3∣plus u := by
    rcases co with f|f
    · exact fun y => (f.2.1 y).elim
    exact fun _ => f.2.2.2.1
  rcases dir_case d ht hp hv nn nine s pl with ⟨u3,B,q⟩|⟨u3,B,q⟩
  · have j2 := (co.resolve_right (fun z => u3 z.2.1)).2.2
    apply mirror_word ht g.2.1 (s:=B) (i:=j)
    rw [show a+b-j=j by omega,q]
  have j2 := (co.resolve_left (fun z => z.2.1 u3)).2.2.2.2
  apply mirror_word ht g.2.1 (s:=B) (i:=j)
  rw [show a+b-j=j+1 by omega,q]
#print axioms at_max

/-- Compare two different walks on any interval where their digits agree.
Below the inert-prime threshold, the common word has a reflection symmetry.
The distance also bounds the displacement of its center. -/
theorem separation {L : ℕ} (d : Dry m L) (ht : t%3≠0) (g : P.Same Q a b)
    (l : a ≤ i) (r : i ≤ b) (h : P.x i ≠ Q.x i) :
    3^((b-a).toNat+2)*(cost m * L) ≤ N (P.diff Q i) ∨
      ∃ c, P.Mirrors a b c ∧
        3^((b-a).toNat+2+(c-(a+b)).natAbs)*cost m ≤ N (P.diff Q i) := by
  have pos : 0<N (P.diff Q i) := by
    simp only [diff,N,dot,sub,←sq]
    by_contra! bad
    have e : ∀ x y z : ℤ, x^2+y^2+z^2 ≤ 0 → x=0 ∧ y=0 ∧ z=0 := by
      intro x y z e1
      have u := sq_nonneg x
      have v := sq_nonneg y
      have w := sq_nonneg z
      exact ⟨sq_eq_zero_iff.mp (by omega),sq_eq_zero_iff.mp (by omega),sq_eq_zero_iff.mp (by omega)⟩
    obtain ⟨x,y,z⟩ := e _ _ _ bad
    apply h
    have ext : ∀ v w : Vec, v.x-w.x=0 → v.y-w.y=0 → v.z-w.z=0 → v=w := by
      rintro ⟨x,y,z⟩ ⟨a,b,c⟩
      simp only [Vec.mk.injEq,sub_eq_zero]
      exact fun u v w => ⟨u,v,w⟩
    exact ext _ _ x y z
  rw [same_norm g l r] at pos
  obtain ⟨A,B,ha,hb,f⟩ := extend ht g (by omega) pos
  have u := same_norm f.2.1 (i:=a) ha (by omega)
  rw [u] at pos
  rw [same_norm f.2.1 (i:=i) (by omega) (by omega)]
  have ⟨v,w⟩ := at_max d ht f pos
  rcases w with w|⟨s,w⟩
  · left
    refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by decide) ?_)
      (mul_nonneg (cost_pos m).le (by positivity))) w
    omega
  right
  refine ⟨A+B,⟨s,fun j hj kj => w j (by omega) (by omega)⟩,?_⟩
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by decide) ?_) (cost_pos m).le) v
  omega

#print axioms separation
end Walk
end PowerEight.Fan.Mirror
