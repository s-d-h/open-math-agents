import Wedge
namespace PowerEight.Fan.Lane.Weave.Num
def Slice (f : Nat → Bool) (s k : Nat) := ∀ i, i<k → f (s+i)=true
def batch (f : Nat → Bool) (s k : Nat) := every k (fun i => f (s+i))
theorem verified {f : Nat → Bool} {s k : Nat} (h : batch f s k = true) : Slice f s k := by
  induction k with
  | zero => intro i l; omega
  | succ n ih =>
    change (batch f s n && f (s+n)) = true at h
    rw [Bool.and_eq_true] at h
    intro i l
    by_cases e : i=n
    · subst i; exact h.2
    exact ih h.1 i (by omega)

theorem paste {f : Nat → Bool} {s n m : Nat} (a : Slice f s n) (b : Slice f (s+n) m) :
    Slice f s (n+m) := by
  intro i l
  by_cases h : i<n
  · exact a i h
  have e := b (i-n) (by omega)
  rw [show s+n+(i-n)=s+i by omega] at e
  exact e
end PowerEight.Fan.Lane.Weave.Num
