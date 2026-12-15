import Drum
import Wheel
namespace PowerEight.Fan.FanPrime
open PowerEight.Fan.Lane.Weave

def V (v : Num.Vec) : Vec := ⟨v.x,v.y,v.z⟩
def M (R : Num.Mat) : Mat := ⟨V R.a,V R.b,V R.c⟩
def toWheel (F : Num.Drum) : Wheel :=
  ⟨F.a,F.b,fun i => M (F.mat i),fun i => V (F.mult i),F.next,F.side,F.prev,F.inv⟩

theorem each {n : ℕ} {f : ℕ → Bool} (e : Num.every n f=true) {i : ℕ} (h : i<n) :
    f i=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (Num.every n f && f n)=true at e
    rw [Bool.and_eq_true] at e
    rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl|l
    · exact e.2
    exact ih e.1 l

lemma split3 (v : Num.Vec) (p : ℤ) (h : Num.divs p v=true) : Dvd p (V v) :=
  of_decide_eq_true h

lemma trit (d : ℕ) : M (Num.trit d)=tr3 d := by
  rcases d with _|_|d <;> rfl

lemma normrow (a b : ℤ) (p i : ℕ) : V (Num.normal a b p i)=normal a b p i := by
  unfold Num.normal normal
  split <;> rfl

theorem sound {F : Num.Drum} {p : ℕ} (hp : p.Prime) (large : 3<p)
    (hv : F.valid p=true) : (toWheel F).Sound p := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp hv
  refine ⟨hp,large,of_decide_eq_true a,?_,?_⟩
  · intro i hi
    have e := each b (Nat.lt_succ_of_le hi)
    simp only [Num.Drum.validAt,Bool.and_eq_true,decide_eq_true_eq] at e
    obtain ⟨⟨⟨⟨⟨⟨⟨t,y⟩,u⟩,v⟩,w⟩,g⟩,k⟩,_⟩ := e
    refine ⟨⟨congrArg M t,split3 _ _ y⟩,?_,?_,?_,g,congrArg M k⟩
    all_goals
      simp only [Wheel.rowOK,toWheel]
      rw [← normrow]
    · exact split3 _ _ u
    · exact split3 _ _ v
    · exact split3 _ _ w
  · intro i hi d hd
    have e := each b (Nat.lt_succ_of_le hi)
    have g := each (Bool.and_eq_true_iff.mp e).2 hd
    obtain ⟨a,b,c,j,k⟩ := of_decide_eq_true g
    refine ⟨a,b,c,j,?_⟩
    simp only [toWheel]
    rw [← trit,← trit (F.side i d)]
    exact congrArg M k

#print axioms sound
end PowerEight.Fan.FanPrime
