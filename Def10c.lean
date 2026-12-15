import Def10
namespace PowerEight

def Cutoff : ℕ := 49152*9^86

def OpenSet10 (m c : ℕ) : Prop :=
  25000000 ≤ m ∧
    ((m%2=1 ∧ ¬3∣m ∧ m<3381951118576109748225 ∧
        (m%5=1 ∨ m%5=4 ∨ m<132117317193564161)) ∨
     (m%16=10 ∧ m<Cutoff ∧ ¬Wide.Five (6*(m:ℤ)-(required c)^2) ∧
      ¬Fan.P11.Split (6*(m:ℤ)-(required c)^2) ∧
      ∀ p : ℕ, p%2=1 → p≠1 → ¬(p:ℤ)^2 ∣ 6*(m:ℤ)-(required c)^2))

theorem restrict10 {m c : ℕ} (hm : ¬4∣m) (hc : Coeff c) (no : ¬Good m c) :
    OpenSet10 m c := by
  have lo : 25000000 ≤ m := le_of_not_gt fun h => no (verified25 h hc)
  have three : Three := OMAmo302465R1H1Legendre.legendre_three_squares
  refine ⟨lo,?_⟩
  by_cases h : m%16=10
  · right
    have ht : Shift (required c) := by unfold required Shift;split_ifs <;> simp
    have no' := mt (shifted_iff h hc).mpr no
    refine ⟨h,lt_of_not_ge (fun k => no (even10 (by omega) k hc)),?_,?_,?_⟩
    · rintro (f|f)
      · exact no' (shifted_ram three h ht f)
      · exact no' (shifted_five three h ht f)
    · exact fun g => no' (Fan.P11.cone three h ht g)
    · exact fun _ a b e => no' (Fan.square_factor three h ht a b e)
  left
  have odd : m%2=1 := by
    by_contra e
    exact no (Wide.largeEven three (by omega) h hc (by unfold Wide.Large;omega))
  refine ⟨odd,?_,lt_of_not_ge (fun k => no (odd9 odd k hc)),?_⟩
  · exact fun u => no (good_of_rep (zero_iff.mpr (ordered_three three hm h u)) (Or.inl (mul_zero _)))
  · by_contra! k
    exact no (smallerOdd odd k.2.2 k.1 k.2.1 hc)

theorem descent10 {n c : ℕ} (hc : Coeff c) (no : ¬Good n c) :
    ∃ a m d : ℕ, n=4^a*m ∧ Coeff d ∧ ¬Good m d ∧ OpenSet10 m d := by
  induction n using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    by_cases h : 4∣n
    · obtain ⟨k,rfl⟩ := h
      have x : k<4*k := by
        have : ¬4*k<25000000 := fun e => no (verified25 e hc)
        omega
      have g : ∃ d, Coeff d ∧ ¬Good k d := by
        rcases hc with rfl|rfl|rfl
        · exact ⟨2,by unfold Coeff;decide,fun u => no (scale_two 1 2 0 (by decide) u)⟩
        · exact ⟨4,by unfold Coeff;decide,fun u => no (scale_two 2 4 0 (by decide) u)⟩
        · exact ⟨1,by unfold Coeff;decide,fun u => no (scale_two 4 1 1 (by decide) u)⟩
      obtain ⟨d,hd,nd⟩ := g
      obtain ⟨a,m,b,eq,q⟩ := ih k x hd nd
      exact ⟨a+1,m,b,by rw [eq,pow_succ',mul_assoc],q⟩
    exact ⟨0,n,c,by simp,hc,no,restrict10 h hc no⟩

def Misses (n : ℕ) := ∃ c : ℕ, Coeff c ∧ ¬Good n c

theorem finite_test : Target ↔ ∀ m c : ℕ, Coeff c → OpenSet10 m c → Good m c := by
  constructor
  · exact fun t m c hc _ => t c hc m
  · intro h c hc n
    by_contra e
    obtain ⟨_,m,d,_,hd,bad,k⟩ := descent10 hc e
    exact bad (h m d hd k)

theorem exceptions10 (N : ℕ) [DecidablePred Misses] :
    ((Finset.range N).filter Misses).card ≤ (Nat.log 4 N + 1)*Cutoff := by
  classical
  let E := (Finset.range (Nat.log 4 N + 1)) ×ˢ (Finset.range Cutoff)
  let f := fun x : ℕ × ℕ => 4^x.1*x.2
  have e : (Finset.range N).filter Misses ⊆ E.image f := by
    intro n hn
    obtain ⟨l,c,hc,u⟩ := Finset.mem_filter.mp hn
    obtain ⟨a,m,d,eq,_,_,lo,g⟩ := descent10 hc u
    have hi : m<Cutoff := by
      rcases g with g|g
      · unfold Cutoff;omega
      · exact g.2.1
    have y : 4^a≤N := by
      apply le_trans _ (Finset.mem_range.mp l).le
      rw [eq]
      exact Nat.le_mul_of_pos_right _ (by omega)
    have x : a≤Nat.log 4 N := Nat.le_log_of_pow_le (by decide) y
    exact Finset.mem_image.mpr ⟨(a,m),Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by exact Nat.lt_succ_of_le x),Finset.mem_range.mpr hi⟩,eq.symm⟩
  refine (Finset.card_le_card e).trans (Finset.card_image_le.trans ?_)
  simp [E]

#print axioms cubes_of_powers
#print axioms restrict10
#print axioms descent10
#print axioms finite_test
#print axioms exceptions10
end PowerEight
