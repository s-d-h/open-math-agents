import WeaveNum
namespace PowerEight.Fan.Lane.Weave.Num

def trit : Nat → Mat
| 0 => ⟨⟨1,2,-2⟩,⟨2,1,2⟩,⟨2,-2,-1⟩⟩
| 1 => ⟨⟨-2,2,1⟩,⟨-1,-2,2⟩,⟨2,1,2⟩⟩
| _ => ⟨⟨-2,-1,-2⟩,⟨2,-2,-1⟩,⟨-1,-2,2⟩⟩

def turn (R : Mat) : Mat :=
  ⟨⟨R.a.x,R.b.x,R.c.x⟩,⟨R.a.y,R.b.y,R.c.y⟩,⟨R.a.z,R.b.z,R.c.z⟩⟩

def normal (a b : Int) (p i : Nat) : Vec :=
  if i=p then ⟨1,a,b⟩
  else ⟨1+(i:Int)^2,((i:Int)^2-1)*a-2*i*b,((i:Int)^2-1)*b+2*i*a⟩

def divs (p : Int) (v : Vec) := decide (p∣v.x ∧ p∣v.y ∧ p∣v.z)
def multiple (p : Nat) (r u : Vec) (c : Int) := divs p (sub r (sm c u))

structure Drum where
  a : Int
  b : Int
  mat : Nat → Mat
  mult : Nat → Vec
  next : Nat → Nat → Nat
  side : Nat → Nat → Nat
  prev : Nat → Nat → Nat
  inv : Nat → Nat

def every (n : Nat) (f : Nat → Bool) : Bool :=
  Nat.rec true (fun i b => b && f i) n

def Drum.validAt (F : Drum) (p i : Nat) : Bool :=
  let R := F.mat i
  let s := F.mult i
  let u := normal F.a F.b p i
  decide (comp (turn R) R=diag ((p:Int)^2)) &&
    divs 3 (sub (act R ⟨1,1,0⟩) (sm p ⟨1,1,0⟩)) &&
    multiple p R.a u s.x && multiple p R.b u s.y && multiple p R.c u s.z &&
    decide (F.inv i ≤ p) && decide (F.mat (F.inv i)=turn R) &&
    every 3 (fun d => decide (F.next i d ≤ p ∧ F.side i d < 3 ∧ F.prev i d ≤ p ∧
      F.next (F.prev i d) d=i ∧
      comp (F.mat (F.next i d)) (trit d) = comp (trit (F.side i d)) (F.mat i)))

def Drum.valid (F : Drum) (p : Nat) :=
  decide ((p:Int)∣1+F.a^2+F.b^2) && every (p+1) (F.validAt p)

end PowerEight.Fan.Lane.Weave.Num
