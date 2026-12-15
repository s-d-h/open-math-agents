import Counting

namespace PowerEight.Fan.FanPrime
variable {D p n : ℕ} {t m k : ℤ}
def Inert (D p : ℕ) := ∀ u : ZMod p, u^2+(D:ZMod p)≠0
def Avoid (D p : ℕ) := ∀ u : ZMod p, u^2+(D:ZMod p)=0 → u=0

structure Old (D : ℕ) : Prop where
  lower : 149999996 ≤ D
  five : Inert D 5
  seven : Avoid D 7
  eleven : Avoid D 11
  nineteen : Avoid D 19
  twentyThree : Avoid D 23

lemma push_zero (h : m=k^2*(D:ℤ)) {u : ZMod p} (sq : u^2+D=0) :
    ((k:ZMod p)*u)^2+(m:ZMod p)=0 := by
  rw [h]
  push_cast
  rw [mul_pow,←mul_add,sq,mul_zero]

lemma old_five (h : m=k^2*(D:ℤ)) (g : ¬Wide.Five m) : Inert D 5 := by
  intro u sq
  have aux : ∀ a b : ZMod 5, a^2+b=0 → b=0 ∨ b=1 ∨ b= -1 := by decide +kernel
  exact g (aux _ _ (push_zero h sq))

lemma push_nonzero [Fact p.Prime] (hk : k=1 ∨ k=2) (p2 : (2:ZMod p)≠0)
    {u : ZMod p} (h : u≠0) : (k:ZMod p)*u≠0 := by
  refine mul_ne_zero ?_ h
  rcases hk with rfl|rfl
  · simp
  simpa using p2

lemma old7 (h : m=k^2*(D:ℤ)) (hk : k=1 ∨ k=2) (g : ¬Sieve.P7.Split m) :
    Avoid D 7 := by
  intro u sq
  by_contra e
  have aux : ∀ a b : ZMod 7, a^2+b=0 → a≠0 →
      b.val=3 ∨ b.val=5 ∨ b.val=6 := by decide +kernel
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have j := aux _ _ (push_zero h sq) (push_nonzero (p:=7) hk (by decide) e)
  have l := ZMod.val_intCast (n:=7) m
  apply g
  unfold Sieve.P7.Split
  norm_num only [Nat.cast_ofNat] at l
  omega

lemma old11 (h : m=k^2*(D:ℤ)) (hk : k=1 ∨ k=2) (g : ¬P11.Split m) :
    Avoid D 11 := by
  intro u sq
  by_contra e
  have aux : ∀ a b : ZMod 11, a^2+b=0 → a≠0 →
      b.val=2 ∨ b.val=6 ∨ b.val=7 ∨ b.val=8 ∨ b.val=10 := by decide +kernel
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  have j := aux _ _ (push_zero h sq) (push_nonzero (p:=11) hk (by decide) e)
  have l := ZMod.val_intCast (n:=11) m
  apply g
  unfold P11.Split
  norm_num only [Nat.cast_ofNat] at l
  omega

lemma old19 (h : m=k^2*(D:ℤ)) (hk : k=1 ∨ k=2) (g : ¬Sieve.P19.Split m) :
    Avoid D 19 := by
  intro u sq
  by_contra e
  have aux : ∀ a b : ZMod 19, a^2+b=0 → a≠0 →
      b.val=2 ∨ b.val=3 ∨ b.val=8 ∨ b.val=10 ∨ b.val=12 ∨ b.val=13 ∨ b.val=14 ∨ b.val=15 ∨ b.val=18 := by decide +kernel
  let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
  have j := aux _ _ (push_zero h sq) (push_nonzero (p:=19) hk (by decide) e)
  have l := ZMod.val_intCast (n:=19) m
  apply g
  unfold Sieve.P19.Split
  norm_num only [Nat.cast_ofNat] at l
  omega

lemma old23 (h : m=k^2*(D:ℤ)) (hk : k=1 ∨ k=2) (g : ¬Sieve.P23.Split m) :
    Avoid D 23 := by
  intro u sq
  by_contra e
  have aux : ∀ a b : ZMod 23, a^2+b=0 → a≠0 →
      b.val=5 ∨ b.val=7 ∨ b.val=10 ∨ b.val=11 ∨ b.val=14 ∨ b.val=15 ∨ b.val=17 ∨ b.val=19 ∨ b.val=20 ∨ b.val=21 ∨ b.val=22 := by decide +kernel
  let _ : Fact (Nat.Prime 23) := ⟨by decide⟩
  have j := aux _ _ (push_zero h sq) (push_nonzero (p:=23) hk (by decide) e)
  have l := ZMod.val_intCast (n:=23) m
  apply g
  unfold Sieve.P23.Split
  norm_num only [Nat.cast_ofNat] at l
  omega

lemma by_two (h : AllBad (4*m) t) : AllBad m (-t) := by
  intro v f
  have d := f.norm
  have e := f.a3
  have b := f.b3
  have z := f.e3
  have fv : Fr (4*m) t (sm 2 v) := by
    refine ⟨?_,?_,?_,?_⟩ <;> simp only [sm]
    · nlinarith
    all_goals omega
  have a := h _ fv
  simp only [Bad,Angle,Pass,sm] at a ⊢
  omega

lemma normalized (hn : 100000000 ≤ n) (he : n%16=10) (ht : Shift t) :
    ∃ D : ℕ, ∃ k : ℤ, (k=1 ∨ k=2) ∧ 6*(n:ℤ)-t^2=k^2*D ∧
      (D%8=3 ∨ D%8=6) ∧ 149999996≤D := by
  rcases ht with rfl|rfl|rfl
  · exact ⟨6*n-1,1,.inl rfl,by norm_num;omega,by omega,by omega⟩
  · exact ⟨3*(n/2)-1,2,.inr rfl,by norm_num;omega,by omega,by omega⟩
  · exact ⟨3*(n/2)-4,2,.inr rfl,by norm_num;omega,by omega,by omega⟩

theorem residual {c : ℕ} (hc : Coeff c) (e : EvenRemainder n c)
    (no : ¬Cone n (required c)) : ∃ (D : ℕ) (t : ℤ), Case D t ∧ Old D := by
  have ht : Shift (required c) := by
    rcases hc with rfl|rfl|rfl <;> unfold required Shift <;> decide
  obtain ⟨hn,he,_,f,g,o,b⟩ := e
  obtain ⟨D,k,hk,h,hr,lo⟩ := normalized hn he ht
  have j : Old D := by
    refine ⟨lo,old_five h f,old7 h hk ?_,old11 h hk g,old19 h hk ?_,old23 h hk ?_⟩
    · exact fun a => b (.inl a)
    · exact fun a => b (.inr (.inr (.inr (.inl a))))
    exact fun a => b (.inr (.inr (.inr (.inr a))))
  have sf := Ham.no_square h (by omega) o
  have m : required c%3≠0 ∧ (6*(n:ℤ)-(required c)^2)%3=2 := by
    rcases ht with ht|ht|ht <;> rw [ht] <;> norm_num <;> omega
  have d : D%3=2 := by
    rcases hk with rfl|rfl <;> norm_num at h <;> omega
  have bad := all_bad he ht no
  rw [h] at bad
  rcases hk with rfl|rfl
  · norm_num at bad
    exact ⟨D,_,⟨by omega,sf,d,hr,m.1,bad⟩,j⟩
  norm_num at bad
  exact ⟨D,-(required c),⟨by omega,sf,d,hr,by omega,by_two bad⟩,j⟩
#print axioms residual

def tables : List ℕ :=
  [7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,
    103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197]

def strong (p : ℕ) := !(p==7 || p==11 || p==19 || p==23 || p==107 || p==113)
def Ready := ∀ p ∈ tables, AtPrime p (strong p)

def Sieved (D : ℕ) :=
  Inert D 5 ∧ ∀ p ∈ tables, p≠107 → p≠113 → Avoid D p

lemma screened (ready : Ready) (c : Case D t) (o : Old D) : Sieved D := by
  refine ⟨o.five,?_⟩
  intro p hp a b
  by_cases g : strong p=true
  · exact fun u h => (ready p hp c u h).2 g
  simp only [strong,Bool.not_eq_true'] at g
  have e : p=7 ∨ p=11 ∨ p=19 ∨ p=23 := by
    by_contra! f
    simp [f.1,f.2.1,f.2.2.1,f.2.2.2,a,b] at g
  rcases e with rfl|rfl|rfl|rfl
  · exact o.seven
  · exact o.eleven
  · exact o.nineteen
  exact o.twentyThree

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
lemma prime_list (hp : p.Prime) (a : 3<p) (b : p<199) : p=5 ∨ p∈tables := by
  have h : ∀ i : Fin 199, i.val.Prime → 3 < i.val → i.val=5 ∨ i.val∈tables := by decide +kernel
  exact h ⟨p,b⟩ hp a

theorem dry_large (ready : Ready) (c : Case D t) (o : Old D)
    (h : 250000000000000 ≤ D) : Mirror.Dry D 199 := by
  intro p hp a b u f
  have e : u^2+(D:ZMod p)=0 := by simpa using f
  rcases prime_list hp a b with rfl|i
  · exact o.five u e
  exact (not_lt.mpr h) (ready p i c u e).1

def ShortGoal :=
  ∀ (D : ℕ) (t : ℤ), Case D t → 149999996≤D → D<250000000000000 → Sieved D → False
def LongGoal :=
  ∀ (D : ℕ) (t : ℤ), Case D t → 250000000000000≤D → Mirror.Dry D 199 → False

theorem reduce (ready : Ready) (sm : ShortGoal) (lg : LongGoal) : Target := by
  apply only_even_left.mpr
  intro n c hc e
  by_contra ne
  obtain ⟨D,t,j,o⟩ := residual hc e ne
  rcases lt_or_ge D 250000000000000 with h|h
  · exact sm D t j o.lower h (screened ready j o)
  exact lg D t j h (dry_large ready j o h)
#print axioms reduce
end PowerEight.Fan.FanPrime
