import Steps
namespace PowerEight.Fan.Lane.Weave.Num

/-- The code interleaves a three-bit sector and a two-bit digit. -/
def arcs (c : Nat) : List Nat :=
  (List.range 3).flatMap fun d => (moves (3*c+d)).map fun i => d+4*i

def arcFace (i : Nat) : Nat → Nat → Vec
  | 0,w => face (w%8) i
  | n+1,w => lin (arcFace i n (w/32)) (trit (w/8%4))

def wall (w i : Nat) := arcFace (i%8) (i/8) w

def extendArc (n w e : Nat) := w+8*32^n*e

def checkArc (n : Nat) (s t : Shelf) (q w e z : Nat) : Bool :=
  let a := extendArc n w e
  let b := a/32
  let r := s.find b
  !(s.has b) || decide (s.rank q < s.rank r) ||
    ((s.rank q == s.rank r) && t.has a) || contra (wall a) (8*(n+2)) z

def hop (n : Nat) (s t : Shelf) (data : Nat → Nat) (q : Nat) : Bool :=
  let w := s.item q
  (w/8%4==3) || along (checkArc n s t q w) (arcs (w/32^n)) (data q)
end PowerEight.Fan.Lane.Weave.Num
