import Steps
namespace PowerEight.Fan.Lane.Weave.Num

def major : Nat → Nat → Nat
| 0,w => w%8
| n+1,w => w%8+8*(w/64%4+4*major n (w/256))

def minor (F : Drum) : Nat → Nat → Nat → Nat
| 0,_,w => w/8%8
| n+1,j,w => w/8%8+8*(F.side j (w/64%4)+4*minor F n (F.next j (w/64%4)) (w/256))

structure Guard where
  score : Nat → Nat
  mode : Nat → Nat
  lock : Nat → Nat
  part : Nat → Nat
  axis : Nat → Vec
  prim : Nat → Vec

def live (G : Guard) (q : Nat) := decide (65535 ≤ G.score q)

def forbids (G : Guard) (q i a : Nat) :=
  (G.lock a%256 == i) && decide (G.lock a/256 ≤ G.score q)

def localTest (F : Drum) (n : Nat) (b : Bool) (G : Guard) (q j w : Nat) :=
  let a := major n w
  (!b || decide (G.score q < G.lock a/256) || (G.lock a%256 == j)) &&
  (if live G q then
     let v := G.axis q
     decide (dot v v ≤ 1000000 ∧ dot v (G.prim q)=1)
   else
     (G.mode q == 0) || (G.mode q == 1) ||
       (b && (forbids G q j a || forbids G q (F.inv j) (minor F n j w))))

def pairTest (G : Guard) (q r d : Nat) :=
  (live G q || !(G.mode q == 0) || decide (G.score r<G.score q)) &&
  (live G r || !(G.mode r == 1) || decide (G.score q<G.score r)) &&
  (!(live G q && live G r) || decide (G.part q<G.part r) ||
    ((G.part q == G.part r) && decide (act (trit d) (G.axis q)=sm 3 (G.axis r))))

def guardTest (F : Drum) (n : Nat) (s : Shelf) (b : Bool) (G : Guard) (q : Nat) : Bool :=
  let j := s.item q%256
  let w := s.item q/256
  (j==255) || (localTest F n b G q j w &&
    (extensions F n j w).all fun e =>
      let a := prolong n w e
      let d := a/64%4
      let k := key (F.next j d) (a/256)
      !(s.has k) || pairTest G q (s.find k) d)
end PowerEight.Fan.Lane.Weave.Num
