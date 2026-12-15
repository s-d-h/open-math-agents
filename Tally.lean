import Steps
namespace PowerEight.Fan.Lane.Weave.Num

def digits3 : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,w => w/64%4+4*digits3 n (w/256)

def gate (n : Nat) (s u : Shelf) (q : Nat) : Bool :=
  let j := s.item q%256
  let w := s.item q/256
  (j==255) || u.has (key j (digits3 n w))

def follow (F : Drum) (n x d : Nat) : Nat :=
  let j := x%256
  let w := x/256
  key (F.next j (w%4)) (w/4+4^(n-1)*d)

structure Plan where
  shelf : Shelf
  cost : Nat → Nat → Nat

def Plan.read (C : Plan) (x k : Nat) : Nat :=
  if C.shelf.has x then C.cost (C.shelf.find x) k else 0

def Plan.total (C : Plan) (F : Drum) (n q k : Nat) : Nat :=
  let val := fun d => C.read (follow F n (C.shelf.item q) d) k
  val 0 + val 1 + val 2

def Plan.valid (C : Plan) (F : Drum) (n k q : Nat) : Bool :=
  let value := C.cost q
  let future := C.total F n q
  (C.shelf.item q%256==255) ||
    (decide (1≤value 0) && every k (fun i => decide (future i ≤ value (i+1))) &&
      decide (3 * future k ≤ 5 * value k))

def Plan.bound (C : Plan) (k : Nat) : Nat :=
  Nat.rec 0 (fun i v => v+C.cost i k) C.shelf.size

end PowerEight.Fan.Lane.Weave.Num
