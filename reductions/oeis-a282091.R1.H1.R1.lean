import OMAReductions.R_oeis_a282091_R1

/-! A three-square inverse for A282091.
If x+y+z=t, the squares of w+x-y, w+y-z, w+z-x sum to 3n-t².
Choose signs and an order for the three roots modulo 3 to invert this.
The parity and order conditions then follow in specific residue classes.
-/
namespace OMA.R_oeis_a282091_R1_H1_R1

open OMA.S_oeis_a282091

private theorem pick_sign (a : ℤ) :
    ∃ b : ℤ, b^2 = a^2 ∧ (b%3=0 ∨ b%3=1) ∧ b^2%3 = b%3 := by
  have h : ∃ b : ℤ, b^2 = a^2 ∧ (b%3=0 ∨ b%3=1) := by
    by_cases ha : a%3=2
    · exact ⟨-a, by ring, by omega⟩
    · exact ⟨a,rfl,by omega⟩
  obtain ⟨b,hb,hr⟩ := h
  refine ⟨b,hb,hr,?_⟩
  rw [sq, Int.mul_emod]
  rcases hr with h|h <;> rw [h] <;> decide

private theorem orient {a b c t n : ℤ} (ht : t=1 ∨ t=2)
    (ha : a%3=0) (hb : b%3=1) (hc : c%3=1) (hn : a^2+b^2+c^2+t^2=3*n) :
    ∃ u v r : ℤ, u^2+v^2+r^2+t^2=3*n ∧
      (t+u-r)%3=0 ∧ (t+v-u)%3=0 ∧ (t+r-v)%3=0 ∧ (u+v+r)%3=0 := by
  rcases ht with h|h
  · exact ⟨a,-b,c, by rw [neg_sq]; exact hn, by omega, by omega, by omega, by omega⟩
  · exact ⟨a,b,-c, by rw [neg_sq]; exact hn, by omega, by omega, by omega, by omega⟩

private theorem aligned {n t : ℤ} (ht : t=0 ∨ t=1 ∨ t=2)
    (h : ∃ a b c : ℤ, a^2+b^2+c^2+t^2=3*n) :
    ∃ u v r : ℤ, u^2+v^2+r^2+t^2=3*n ∧
      (t+u-r)%3=0 ∧ (t+v-u)%3=0 ∧ (t+r-v)%3=0 ∧ (u+v+r)%3=0 := by
  obtain ⟨x,y,z,hn⟩ := h
  obtain ⟨a,ha,ra,sa⟩ := pick_sign x
  obtain ⟨b,hb,rb,sb⟩ := pick_sign y
  obtain ⟨c,hc,rc,sc⟩ := pick_sign z
  rw [← ha, ← hb, ← hc] at hn
  rcases ht with ht|ht
  · subst t
    norm_num at hn
    have he : a%3=b%3 ∧ b%3=c%3 := by omega
    exact ⟨a,b,c,by simpa using hn, by omega, by omega, by omega, by omega⟩
  · have ht' : t^2=1 ∨ t^2=4 := by rcases ht with h|h <;> rw [h] <;> decide
    rcases ra with ha|ha
    · exact orient ht ha (by omega) (by omega) hn
    rcases rb with hb|hb
    · exact orient (c := c) ht hb ha (by omega) (by rw [add_comm (b^2)]; exact hn)
    exact orient ht (show c%3=0 by omega) ha hb (by linarith)

/-- The existence direction of Legendre's three-square theorem. -/
def H1 : Prop := ∀ m : ℕ, (¬ ∃ r k : ℕ, m = 4^r * (8*k+7)) →
    ∃ a b c : ℤ, a^2+b^2+c^2 = m

/-- Classes in which the three signed roots need not all have the same parity. -/
def H2 : Prop := ∀ n : ℕ, (n % 4 = 2 ∨ n % 8 = 5) → ∃ x y z w, P n x y z w

/-- The thin set on which the unit signed sum is arithmetically obstructed. -/
def H3 : Prop := ∀ n : ℕ, n % 4 = 3 → (∃ r k : ℕ, 3*n-1 = 4^r * (8*k+7)) →
    ∃ x y z w, P n x y z w

/-- Invert the three differences, including the common offset w. -/
theorem inverse {n t : ℤ} (ht : t=0 ∨ t=1 ∨ t=2)
    (h : ∃ a b c : ℤ, a^2+b^2+c^2+t^2=3*n) :
    ∃ x y z w : ℤ, x+y+z=t ∧ x^2+y^2+z^2+w^2=n := by
  obtain ⟨a,b,c,hn,hx,hy,hz,hw⟩ := aligned ht h
  let x := (t+a-c)/3
  let y := (t+b-a)/3
  let z := (t+c-b)/3
  let w := (a+b+c)/3
  have ex : 3*x=t+a-c := by unfold x; omega
  have ey : 3*y=t+b-a := by unfold y; omega
  have ez : 3*z=t+c-b := by unfold z; omega
  have ew : 3*w=a+b+c := by unfold w; omega
  refine ⟨x,y,z,w,by omega,?_⟩
  have e : 9*(x^2+y^2+z^2+w^2)=9*n := by
    calc
      _ = (3*x)^2+(3*y)^2+(3*z)^2+(3*w)^2 := by ring
      _ = 3*(a^2+b^2+c^2+t^2) := by rw [ex,ey,ez,ew]; ring
      _ = 9*n := by rw [hn]; ring
  omega


private theorem parity_sq (u : ℤ) : u^2%4=u%2 := by
  have h : u%2=u%4%2 := by omega
  rw [h, sq, Int.mul_emod]
  have h₀ : 0 ≤ u%4 := by omega
  have h₁ : u%4 < 4 := by omega
  generalize u%4 = r at *
  interval_cases r <;> decide

private theorem parities {x y z w t n : ℤ}
    (ht : (t=0 ∧ (n%4=0 ∨ n%4=1)) ∨ (t=1 ∧ (n%4=0 ∨ n%4=3)) ∨ (t=2 ∧ n%4=1))
    (hs : x+y+z=t) (hn : x^2+y^2+z^2+w^2=n) :
    x%2=y%2 ∧ y%2=z%2 ∧ (t=2 → x%2=0) := by
  have a := parity_sq x
  have b := parity_sq y
  have c := parity_sq z
  have d := parity_sq w
  rcases ht with ⟨r,h|h⟩|⟨r,h|h⟩|⟨r,h⟩ <;> omega

set_option maxHeartbeats 600000 in
/-- The exceptional signed sum 2 will be scaled by 4, so it also gives a cube. -/
private theorem ordered {x y z w t : ℤ} {n e : ℕ} (hn : x^2+y^2+z^2+w^2=n)
    (hs : x+y+z=t) (ht : t=0 ∨ t=1 ∨ t=2)
    (hp : x%2=y%2) (he : t=2 → x%2=0)
    (ho : (0≤x ∧ 0≤y ∧ z≤0) ∨ (x≤0 ∧ y≤0 ∧ 0≤z))
    (hc : ∃ c : ℤ, (e:ℤ)*t=c^3) : ∃ a b c d, P (e^2*n) a b c d := by
  let u := max x.natAbs y.natAbs
  let v := min x.natAbs y.natAbs
  have swap : (u=x.natAbs ∧ v=y.natAbs) ∨ (u=y.natAbs ∧ v=x.natAbs) := by
    unfold u v
    omega
  have h₁ : v≤u ∧ v≤z.natAbs ∧ u%2=v%2 := by
    rcases ho with h|h <;> rcases swap with h'|h' <;> omega
  have h₂ : (u:ℤ)+v-z.natAbs=t ∨ (u:ℤ)+v-z.natAbs= -t := by
    rcases ho with h|h <;> rcases swap with h'|h' <;> omega
  have h₃ : u^2+v^2+z.natAbs^2+w.natAbs^2=n := by
    have eq : (u:ℤ)^2+(v:ℤ)^2+(z.natAbs:ℤ)^2+(w.natAbs:ℤ)^2=n := by
      rcases swap with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> simp only [Int.natAbs_sq] <;> linarith only [hn]
    exact_mod_cast eq
  refine ⟨e*u,e*v,e*z.natAbs,e*w.natAbs,Nat.mul_le_mul_left e h₁.1,
    Nat.mul_le_mul_left e h₁.2.1,?_,?_,?_⟩
  · rw [Nat.mul_mod, Nat.mul_mod e v, h₁.2.2]
  · obtain ⟨c,hc⟩ := hc
    simp only [Nat.cast_mul]
    rw [← mul_add, ← mul_sub]
    rcases h₂ with h|h
    · exact ⟨c,by rw [h,hc]⟩
    · exact ⟨-c,by rw [h,mul_neg,hc]; ring⟩
  · calc
      _ = e^2*(u^2+v^2+z.natAbs^2+w.natAbs^2) := by ring
      _ = e^2*n := by rw [h₃]


private theorem recover (leg : H1) (n m e : ℕ) (t : ℤ)
    (sum : (m:ℤ)+t^2=3*n)
    (ht : (t=0 ∧ ((n:ℤ)%4=0 ∨ (n:ℤ)%4=1)) ∨ (t=1 ∧ ((n:ℤ)%4=0 ∨ (n:ℤ)%4=3)) ∨
      (t=2 ∧ (n:ℤ)%4=1)) (hc : ∃ c : ℤ, (e:ℤ)*t=c^3)
    (ok : ¬ ∃ r k : ℕ, m = 4^r * (8*k+7)) : ∃ a b c d, P (e^2*n) a b c d := by
  obtain ⟨a,b,c,h⟩ := leg m ok
  have ht' : t=0 ∨ t=1 ∨ t=2 := by omega
  obtain ⟨x,y,z,w,hs,hn⟩ := inverse (n:=(n:ℤ)) ht' ⟨a,b,c,by rw [h,sum]⟩
  obtain ⟨p,q,r⟩ := parities ht hs hn
  have signs : ((0≤x ∧ 0≤y ∧ z≤0) ∨ (x≤0 ∧ y≤0 ∧ 0≤z)) ∨
      ((0≤x ∧ 0≤z ∧ y≤0) ∨ (x≤0 ∧ z≤0 ∧ 0≤y)) ∨
      ((0≤y ∧ 0≤z ∧ x≤0) ∨ (y≤0 ∧ z≤0 ∧ 0≤x)) := by omega
  rcases signs with h₁|h₂|h₃
  · exact ordered hn hs ht' p r h₁ hc
  · exact ordered (w:=w) (by linarith) (by omega) ht' (p.trans q) r h₂ hc
  · exact ordered (w:=w) (by linarith) (by omega) ht' q (by omega) h₃ hc

private theorem good_three {m : ℕ} (hm : m%8=3) : ¬ ∃ r k : ℕ, m = 4^r * (8*k+7) := by
  rintro ⟨_|r,k,h⟩
  · simp only [pow_zero,one_mul] at h
    omega
  · rw [pow_succ', mul_assoc] at h
    omega

private theorem scale {n : ℕ} (h : ∃ a b c d, P n a b c d) : ∃ a b c d, P (64*n) a b c d := by
  obtain ⟨x,y,z,w,hx,hz,_,⟨t,ht⟩,hn⟩ := h
  refine ⟨8*x,8*y,8*z,8*w,by omega,by omega,by omega,⟨2*t,?_⟩,?_⟩
  · push_cast
    calc
      _ = 8*((x:ℤ)+y-z) := by ring
      _ = _ := by rw [ht]; ring
  · rw [← hn]
    ring


private theorem unit_sum (leg : H1) {n : ℕ} (hn : 0<n)
    (h : n%4=0 ∨ n%4=3) (ok : ¬ ∃ r k : ℕ, 3*n-1 = 4^r * (8*k+7)) :
    ∃ a b c d, P n a b c d := by
  simpa only [one_pow, one_mul] using
    recover leg n (3*n-1) 1 1 (by norm_num; omega) (by omega) ⟨1,by norm_num⟩ ok

/-- A failure of the three-square test for 3n forces the exact 2-adic order.
Before the next descent by 64 the only troublesome orders are 2 and 4.
Use a unit signed sum for order 2 and a doubled signed sum on n/16 for order 4. -/
private theorem descend (leg : H1) (mixed : H2) (obstructed : H3) (n : ℕ) :
    ∃ a b c d, P n a b c d := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n=0
    · subst n
      exact ⟨0,0,0,0,le_rfl,le_rfl,rfl,⟨0,by norm_num⟩,rfl⟩
    by_cases hd : n%64=0
    · have eq : 64*(n/64)=n := by omega
      rw [← eq]
      exact scale (ih (n/64) (by omega))
    by_cases hm : n%4=2 ∨ n%8=5
    · exact mixed n hm
    by_cases h₃ : n%4=3
    · by_cases bad : ∃ r k : ℕ, 3*n-1 = 4^r * (8*k+7)
      · exact obstructed n h₃ bad
      exact unit_sum leg (by omega) (Or.inr h₃) bad
    by_cases bad : ∃ r k : ℕ, 3*n = 4^r * (8*k+7)
    · obtain ⟨r,k,eq⟩ := bad
      match r with
      | 0 =>
        norm_num at eq
        omega
      | 1 =>
        norm_num at eq
        exact unit_sum leg (by omega) (by omega) (good_three (by omega))
      | 2 =>
        norm_num at eq
        let u := n/16
        have hu : n=16*u ∧ u%8=5 := by unfold u; omega
        have h := recover leg u (3*u-4) 4 2 (by norm_num; omega) (by omega)
          ⟨2,by norm_num⟩ (good_three (by omega))
        rw [hu.1]
        exact h
      | r+3 =>
        rw [pow_add, mul_comm (4^r), mul_assoc] at eq
        norm_num at eq
        omega
    simpa only [one_pow, one_mul] using
      recover leg n (3*n) 1 0 (by simp) (by omega) ⟨0,by simp⟩ bad

private theorem bounded (n : ℕ) :
    Set.Finite {t : ℕ×ℕ×ℕ×ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2} := by
  let B := {j : ℕ | j<n+1}
  have finite : B.Finite := Set.finite_lt_nat _
  apply (finite.prod (finite.prod (finite.prod finite))).subset
  rintro ⟨x,y,z,w⟩ ⟨_,_,_,_,eq⟩
  change x<n+1 ∧ y<n+1 ∧ z<n+1 ∧ w<n+1
  have hx : x≤x^2 := Nat.le_self_pow (by decide : (2:ℕ)≠0) x
  have hy : y≤y^2 := Nat.le_self_pow (by decide : (2:ℕ)≠0) y
  have hz : z≤z^2 := Nat.le_self_pow (by decide : (2:ℕ)≠0) z
  have hw : w≤w^2 := Nat.le_self_pow (by decide : (2:ℕ)≠0) w
  change x^2+y^2+z^2+w^2=n at eq
  omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a282091_R1.H1 := by
  intro leg mixed obstructed n
  obtain ⟨x,y,z,w,h⟩ := descend leg mixed obstructed n
  exact (Set.ncard_pos (bounded n)).mpr ⟨(x,y,z,w),h⟩

end OMA.R_oeis_a282091_R1_H1_R1
