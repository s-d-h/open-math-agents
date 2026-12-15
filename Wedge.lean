import ReadDrum
namespace PowerEight.Fan.Lane.Weave.Num

def patch : Nat → List Vec
  | 0 => [⟨-1,0,1⟩,⟨-1,0,-1⟩,⟨0,-1,1⟩,⟨0,-1,-1⟩]
  | 1 => [⟨1,0,2⟩,⟨1,0,-2⟩,⟨0,1,2⟩,⟨0,1,-2⟩,⟨2,-1,0⟩,⟨-1,2,0⟩]
  | 2 => [⟨2,-1,0⟩,⟨-1,2,0⟩,⟨-1,0,1⟩,⟨0,-1,1⟩]
  | 3 => [⟨2,-1,0⟩,⟨-1,2,0⟩,⟨-1,0,-1⟩,⟨0,-1,-1⟩]
  | 4 => [⟨1,0,1⟩,⟨-2,0,-1⟩,⟨2,-1,0⟩,⟨0,1,2⟩]
  | 5 => [⟨0,1,1⟩,⟨0,-2,-1⟩,⟨-1,2,0⟩,⟨1,0,2⟩]
  | 6 => [⟨1,0,-1⟩,⟨-2,0,1⟩,⟨2,-1,0⟩,⟨0,1,-2⟩]
  | _ => [⟨0,1,-1⟩,⟨0,-2,1⟩,⟨-1,2,0⟩,⟨1,0,-2⟩]

def face (c i : Nat) : Vec := (patch c).getD (i%8) ((patch c).getD 0 unitA)

def half (F : Drum) (j c i : Nat) : Vec :=
  if i%16<8 then face (c%8) i else lin (face (c/8%8) i) (F.mat j)

def pullback (F : Drum) (i : Nat) : Nat → Nat → Nat → Vec
| 0, j, c => half F j c i
| k+1, j, c =>
   let d := c/64%4
   lin (pullback F i k (F.next j d) (c/256)) (trit d)

def contra (f : Nat → Vec) (B z : Nat) := conflict (f (z%B)) (f (z/B%B))
  (f (z/B/B%B)) (f (z/B/B/B%B))

def clash (F : Drum) (n j w z : Nat) : Bool :=
  contra (fun i => pullback F (i%16) (i/16) j w) (16*(n+1)) z

def key (j w : Nat) := w*256+j

structure Shelf where
  size : Nat
  offset : Nat → Nat
  span : Nat
  item : Nat → Nat
  rank : Nat → Nat

def Shelf.find (s : Shelf) (x : Nat) := (x + s.offset (x%s.span)) % s.size

def Shelf.has (s : Shelf) (x : Nat) : Bool := s.item (s.find x) == x

def headTest (F : Drum) (s : Shelf) (z : Nat → Nat) (r : Nat) : Bool :=
  let j := r/64
  let c := r%64
  (if z r == 0 then s.has (key j c) else contra (half F j c) 16 (z r))

def heads (F : Drum) (p : Nat) (s : Shelf) (z : Nat → Nat) : Bool :=
  every ((p+1)*64) (headTest F s z)

end PowerEight.Fan.Lane.Weave.Num
