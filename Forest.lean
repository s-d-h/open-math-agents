import Ink
import Network

namespace PowerEight.Fan.Lane.Weave.Num
def rayCross (a b : Vec) : Vec :=
  ⟨a.y*b.z-a.z*b.y, a.z*b.x-a.x*b.z, a.x*b.y-a.y*b.x⟩

def closeRay (d e : Nat) (a b : Vec) :=
  let x := dot a b
  decide (0≤x ∧ ((d:Int)*x)^2 ≥ (e:Int)^2*dot a a*dot b b)

def raysum (f : Nat → Vec) (k : Nat) :=
  Nat.rec (motive:=fun _ => Vec) ⟨0,0,0⟩ (fun i v => add v (f i)) k

def facet (n w z i : Nat) := wall w (select z 8 i % (8*(n+1)))
def spoke (n w z k i : Nat) :=
  rayCross (facet n w z i) (facet n w z ((i+1)%k))

def polygon (n w z k d e : Nat) :=
  let f := spoke n w z k
  let center := raysum f k
  decide (0<k) && every k (fun i =>
    let j := (i+1)%k
    decide (0<dot (facet n w z j) center ∧ 0<dot (rayCross (f i) (f j)) center) &&
    every i (fun h => closeRay d e (f i) (f h)))

def denom (h : Nat) := 250000000000000*(128+h)
def numer (n q k : Nat) := 128*36*factor q*3^(n+k)

def polyTest (n w z k q b h : Nat) :=
  let d := 2 * denom h
  polygon n w z k d (d - numer n q b)

end PowerEight.Fan.Lane.Weave.Num

namespace PowerEight.Fan.Lane.Weave.Num

def charge (C : Costs) (a b f h marks n q k i z : Nat) : Bool :=
  let l := z%16
  let r := z/16%16
  decide (k+i ≤ l+r) && allowed n marks q l r &&
    if k+i<13 then
      let t := C.value a l*C.value b r
      if i=0 then decide (t*256≤f)
      else decide (t*256*384*3^(i-1) ≤ f*(384+h)*5^(i-1))
    else
      decide (C.cap a l*C.cap b r*256*384*3^(i-1) ≤ f*(384+h)*5^(i-1)*1024^2)

def spend (C : Costs) (a b f h w n q k z : Nat) :=
  decide (h≤256 ∧ k<13) &&
  every (15-k) (fun i => charge C a b f h (marks n w) n q k i (select z 8 (k+i)))

def leaf (C : Costs) (a b w n z : Nat) :=
  let f := select z 16 0
  let k := (z >>> 16)%16
  let q := (z >>> 20)%8
  let h := (z >>> 23)%512
  let m := (z >>> 32)%64
  polyTest n w (z >>> 158) m q k h && spend C a b f h w n q k (z >>> 38)

def waste := 1000000000

def march (fn : Nat → Nat → Nat × Nat) : List Nat → Nat → Nat × Nat
  | [],z => (0,z)
  | e::l,z =>
    let t := fn e z
    let u := march fn l t.2
    (t.1+u.1,u.2)

def growL (w e : Nat) := (e%32/4)+8*(e%4)+32*w

def tree (C : Costs) (L R : Net) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat × Nat
  | 0,_,_,_,_,_ => (waste,0)
  | j+1,n,w,a,b,z =>
    let t := z/4
    match z%4 with
    | 0 => (if contra (wall w) (8*(n+1)) (t%4294967296) then 0 else waste,t >>> 32)
    | 1 => (if leaf C (L.color a) (R.color b) w n t then select t 16 0 else waste,
        t >>> (158+8*((t >>> 32)%64)))
    | 2 => march (fun e => tree C L R j (n+1) (extendArc n w (e%32)) a (e/32)) (R.adj b) t
    | _ => march (fun e => tree C L R j (n+1) (growL w e) (e/32) b) (L.adj a) t

def estimate (s : Shelf) (L R : Net) (C : Costs) (q z : Nat) :=
  (tree C L R 20 12 (s.item q) q q z).1
end PowerEight.Fan.Lane.Weave.Num
