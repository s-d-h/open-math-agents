import Drum
namespace PowerEight.Fan.Lane.Weave.Num

def lane (n j : Nat) := (n >>> (9*j)) % 512

def unpackR (n k : Nat) : Vec :=
  ⟨(lane n k:Int)-256, (lane n (k+1):Int)-256, (lane n (k+2):Int)-256⟩

def readDrum (a b : Int) (code : Nat → Nat) : Drum :=
  ⟨a,b,
   fun i => ⟨unpackR (code i) 0,unpackR (code i) 3,unpackR (code i) 6⟩,
   fun i => unpackR (code i) 9,
   fun i d => lane (code i) (12+d),
   fun i d => (code i >>> (171+2*d))%4,
   fun i d => lane (code i) (15+d),
   fun i => lane (code i) 18⟩

def select (n k i : Nat) : Nat := (n >>> (i*k))%(1 <<< k)

end PowerEight.Fan.Lane.Weave.Num
