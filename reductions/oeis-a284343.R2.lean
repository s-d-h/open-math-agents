import OMAStatements.S_oeis_a284343

-- Credit: @s-d-h
-- The form 2 A² + 3 B² + 6 W² comes from fixing 2 x + y - z = s,
-- with A = 3 x - s and B = y + z. The two inequalities encode
-- nonnegativity and ordering. For s = 0 the simpler form in H2 suffices.
namespace OMA.R_oeis_a284343_R2

-- Nonzero shifts for odd n when 6 n - s² is a nonzero square modulo 5.
def H1 : Prop := ∀ n : ℕ, 2500000 ≤ n → n%2=1 →
  ∀ s : ℤ, 0<s → s%3≠0 → s≤32 → ((6*(n:ℤ)-s^2)%5=1 ∨ (6*(n:ℤ)-s^2)%5=4) →
  ∃ A B W : ℤ, 6*(n:ℤ)-s^2=2*A^2+3*B^2+6*W^2 ∧
    3 ∣ A+s ∧ B%2=s%2 ∧ 0 ≤ 2*A-s ∧ 2*A-s ≤ 3*B

-- The remaining odd residues prime to three have a zero shift.
def H2 : Prop := ∀ n : ℕ, 2500000 ≤ n →
  (n%30=1 ∨ n%30=11 ∨ n%30=19 ∨ n%30=29) →
  ∃ u v w : ℕ, u ≤ v ∧ n=w^2+2*v^2+3*u^2

-- The exceptional even residue needs only the smallest shifts.
def H3 : Prop := ∀ n : ℕ, n%16=10 → ∀ s : ℤ, (s=1 ∨ s=2 ∨ s=4) →
  ∃ A B W : ℤ, 6*(n:ℤ)-s^2=2*A^2+3*B^2+6*W^2 ∧
    3 ∣ A+s ∧ B%2=s%2 ∧ 0 ≤ 2*A-s ∧ 2*A-s ≤ 3*B

-- The small range, multiples of three and ordinary even residues.
def H4 : Prop := ∀ n : ℕ, ¬4 ∣ n → n%16≠10 →
  (n<2500000 ∨ 3 ∣ n ∨ n%2=0) → ¬(n ∈ ({7,13,23,65,127,157,322,407} : Finset ℕ)) →
  (∃ u v w : ℕ, u ≤ v ∧ n=w^2+2*v^2+3*u^2) ∨
  ∀ t : ℤ, (t=8 ∨ t=16 ∨ t=32) → ∃ s : ℤ, (s=t ∨ s=8*t) ∧
    ∃ A B W : ℤ, 6*(n:ℤ)-s^2=2*A^2+3*B^2+6*W^2 ∧
    3 ∣ A+s ∧ B%2=s%2 ∧ 0 ≤ 2*A-s ∧ 2*A-s ≤ 3*B

lemma shift {n c : ℕ} {s : ℤ} (hs : 0 ≤ s)
    (ht : ∃ j : ℕ, (c:ℤ)*s=8^j) (h : ∃ A B W : ℤ, 6*(n:ℤ)-s^2=2*A^2+3*B^2+6*W^2 ∧
    3 ∣ A+s ∧ B%2=s%2 ∧ 0 ≤ 2*A-s ∧ 2*A-s ≤ 3*B) :
    ∃ x y z w : ℕ, y ≤ z ∧ x^2+y^2+z^2+w^2 = n ∧
    ((c:ℤ)*(2*x+y-z)=0 ∨ ∃ j : ℕ, (c:ℤ)*(2*x+y-z)=8^j) := by
  obtain ⟨A,B,W,hn,ha,hb,hl,hu⟩ := h
  let x := (A+s)/3
  let y := (B+s)/2-x
  let z := B-y
  have h1 : A=3*x-s := by unfold x; omega
  have h2 : 2*x+y-z=s := by unfold z y; omega
  have h3 : B=y+z := by unfold z;omega
  have h4 : 0 ≤ x := by omega
  have h5 : 0 ≤ y := by omega
  have h6 : y ≤ z := by omega
  refine ⟨x.toNat,y.toNat,z.toNat,W.natAbs,by omega,?_,?_⟩
  · apply Int.ofNat_inj.mp
    push_cast
    rw [Int.toNat_of_nonneg h4,Int.toNat_of_nonneg h5,Int.toNat_of_nonneg (h5.trans h6),
      sq_abs]
    rw [h1,h3,← h2] at hn
    linarith only [hn]
  · right
    rwa [show 2*(x.toNat:ℤ)+y.toNat-z.toNat=s by omega]

lemma unshifted {n c : ℕ} (p : ∃ u v w : ℕ, u ≤ v ∧ n=w^2+2*v^2+3*u^2) :
    ∃ x y z w : ℕ, y ≤ z ∧ x^2+y^2+z^2+w^2 = n ∧
    ((c:ℤ)*(2*x+y-z)=0 ∨ ∃ j : ℕ, (c:ℤ)*(2*x+y-z)=8^j) := by
  obtain ⟨u,v,w,hu,rfl⟩ := p
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hu
  refine ⟨u,y,2*u+y,w,by omega,by ring,Or.inl ?_⟩
  rw [show 2*(u:ℤ)+y-↑(2*u+y:ℕ)=0 by omega,mul_zero]

lemma sporadic {n c : ℕ} (hn : n ∈ ({7,13,23,65,127,157,322,407} : Finset ℕ)) (hc : c=1 ∨ c=2 ∨ c=4) : ∃ x y z w : ℕ, y ≤ z ∧ x^2+y^2+z^2+w^2 = n ∧
    ((c:ℤ)*(2*x+y-z)=0 ∨ ∃ j : ℕ, (c:ℤ)*(2*x+y-z)=8^j) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hc with rfl|rfl|rfl
  · exact ⟨1,1,2,1,by decide,by decide,Or.inr ⟨0,by decide⟩⟩
  · exact ⟨2,1,1,1,by decide,by decide,Or.inr ⟨1,by decide⟩⟩
  · exact ⟨1,1,1,2,by decide,by decide,Or.inr ⟨1,by decide⟩⟩
  · exact ⟨2,0,3,0,by decide,by decide,Or.inr ⟨0,by decide⟩⟩
  · exact ⟨2,0,0,3,by decide,by decide,Or.inr ⟨1,by decide⟩⟩
  · exact ⟨1,2,2,2,by decide,by decide,Or.inr ⟨1,by decide⟩⟩
  · exact ⟨1,2,3,3,by decide,by decide,Or.inr ⟨0,by decide⟩⟩
  · exact ⟨2,3,3,1,by decide,by decide,Or.inr ⟨1,by decide⟩⟩
  · exact ⟨1,3,3,2,by decide,by decide,Or.inr ⟨1,by decide⟩⟩
  · exact ⟨2,3,6,4,by decide,by decide,Or.inr ⟨0,by decide⟩⟩
  · exact ⟨3,2,4,6,by decide,by decide,Or.inr ⟨1,by decide⟩⟩
  · exact ⟨1,0,0,8,by decide,by decide,Or.inr ⟨1,by decide⟩⟩
  · exact ⟨1,1,2,11,by decide,by decide,Or.inr ⟨0,by decide⟩⟩
  · exact ⟨2,1,1,11,by decide,by decide,Or.inr ⟨1,by decide⟩⟩
  · exact ⟨2,5,7,7,by decide,by decide,Or.inr ⟨1,by decide⟩⟩
  · exact ⟨2,0,3,12,by decide,by decide,Or.inr ⟨0,by decide⟩⟩
  · exact ⟨2,4,4,11,by decide,by decide,Or.inr ⟨1,by decide⟩⟩
  · exact ⟨4,4,10,5,by decide,by decide,Or.inr ⟨1,by decide⟩⟩
  · exact ⟨1,10,11,10,by decide,by decide,Or.inr ⟨0,by decide⟩⟩
  · exact ⟨16,1,1,8,by decide,by decide,Or.inr ⟨2,by decide⟩⟩
  · exact ⟨1,4,4,17,by decide,by decide,Or.inr ⟨1,by decide⟩⟩
  · exact ⟨1,9,10,15,by decide,by decide,Or.inr ⟨0,by decide⟩⟩
  · exact ⟨3,5,7,18,by decide,by decide,Or.inr ⟨1,by decide⟩⟩
  · exact ⟨2,13,15,3,by decide,by decide,Or.inr ⟨1,by decide⟩⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a284343.R1.lean (via LTS Wiki)
/-- Doubling the witnesses multiplies their squared sum by four. The coefficient
cycles through 2, 4 and 1 when choosing the corresponding smaller case. -/
lemma scale_two (c c' : ℕ) (k : ℕ) (hcc : (2 : ℤ) * c = 8 ^ k * c')
    {n : ℕ}
    (h : ∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      ((c' : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, (c' : ℤ) * (2 * x + y - z) = 8 ^ j)) :
    ∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 4 * n ∧
      ((c : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, (c : ℤ) * (2 * x + y - z) = 8 ^ j) := by
  obtain ⟨x, y, z, w, hyz, hn, hlin⟩ := h
  refine ⟨2 * x, 2 * y, 2 * z, 2 * w, by omega, ?_, ?_⟩
  · rw [← hn]
    ring
  · have heq :
        (c : ℤ) * (2 * (↑(2 * x) : ℤ) + ↑(2 * y) - ↑(2 * z)) =
          8 ^ k * ((c' : ℤ) * (2 * x + y - z)) := by
      push_cast
      calc
        _ = ((2 : ℤ) * c) * (2 * x + y - z) := by ring
        _ = _ := by rw [hcc, mul_assoc]
    rw [heq]
    rcases hlin with hzero | ⟨j, hj⟩
    · exact Or.inl (by rw [hzero, mul_zero])
    · exact Or.inr ⟨k + j, by rw [hj, pow_add]⟩


lemma primitive (o : H1) (z : H2) (e : H3) (b : H4)
    {c n : ℕ} (hc : c=1 ∨ c=2 ∨ c=4) (hd : ¬4 ∣ n) :
    ∃ x y z w : ℕ, y ≤ z ∧ x^2+y^2+z^2+w^2 = n ∧
    ((c:ℤ)*(2*x+y-z)=0 ∨ ∃ j : ℕ, (c:ℤ)*(2*x+y-z)=8^j) := by
  by_cases te : n%16=10
  · rcases hc with rfl|rfl|rfl
    · exact shift (by decide) ⟨0,by decide⟩ (e n te 1 (by decide))
    · exact shift (by decide) ⟨1,by decide⟩ (e n te 4 (by decide))
    · exact shift (by decide) ⟨1,by decide⟩ (e n te 2 (by decide))
  by_cases a : n<2500000 ∨ 3 ∣ n ∨ n%2=0
  · by_cases x : n ∈ ({7,13,23,65,127,157,322,407} : Finset ℕ)
    · exact sporadic x hc
    rcases b n hd te a x with h|h
    · exact unshifted h
    rcases hc with rfl|rfl|rfl
    · obtain ⟨s,rfl|rfl,v⟩ := h 8 (by decide)
      · exact shift (by decide) ⟨1,by decide⟩ v
      · exact shift (by decide) ⟨2,by decide⟩ v
    · obtain ⟨s,rfl|rfl,v⟩ := h 32 (by decide)
      · exact shift (by decide) ⟨2,by decide⟩ v
      · exact shift (by decide) ⟨3,by decide⟩ v
    · obtain ⟨s,rfl|rfl,v⟩ := h 16 (by decide)
      · exact shift (by decide) ⟨2,by decide⟩ v
      · exact shift (by decide) ⟨3,by decide⟩ v
  by_cases h : n%5=0 ∨ n%5=2 ∨ n%5=3
  · suffices ∃ t : ℤ, 0<t ∧ t%3≠0 ∧ t≤32 ∧
        ((6*(n:ℤ)-t^2)%5=1 ∨ (6*(n:ℤ)-t^2)%5=4) ∧ ∃ j : ℕ, (c:ℤ)*t=8^j by
      obtain ⟨t,p,q,r,u,v⟩ := this
      exact shift p.le v (o n (by omega) (by omega) t p q r u)
    rcases hc with rfl|rfl|rfl
    · by_cases r : n%5=3
      · exact ⟨8,by decide,by decide,by decide,by norm_num;omega,1,by decide⟩
      exact ⟨1,by decide,by decide,by decide,by norm_num;omega,0,by decide⟩
    · by_cases r : n%5=3
      · exact ⟨32,by decide,by decide,by decide,by norm_num;omega,2,by decide⟩
      exact ⟨4,by decide,by decide,by decide,by norm_num;omega,1,by decide⟩
    by_cases r : n%5=2
    · exact ⟨16,by decide,by decide,by decide,by norm_num;omega,2,by decide⟩
    exact ⟨2,by decide,by decide,by decide,by norm_num;omega,1,by decide⟩
  exact unshifted (z n (by omega) (by omega))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a284343.main := by
  intro o z e b c hc n
  induction n using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    by_cases h0 : n=0
    · exact unshifted ⟨0,0,0,by decide,by simp [h0]⟩
    by_cases hd : 4 ∣ n
    · obtain ⟨m,rfl⟩ := hd
      have hm : m < 4*m := by omega
      rcases hc with rfl|rfl|rfl
      · exact scale_two 1 2 0 (by decide) (ih m hm 2 (by decide))
      · exact scale_two 2 4 0 (by decide) (ih m hm 4 (by decide))
      · exact scale_two 4 1 1 (by decide) (ih m hm 1 (by decide))
    · exact primitive o z e b hc hd

end OMA.R_oeis_a284343_R2
