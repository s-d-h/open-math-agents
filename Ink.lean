import ArcNum

namespace PowerEight.Fan.Lane.Weave.Num
structure Ink where
  a : Nat
  b : Nat
  c : Nat
  u : Nat
  v : Nat

def Ink.skip (z : Ink) : Nat → Nat
  | 0 => z.a
  | 1 => z.b
  | _ => z.c

def Ink.fail (z : Ink) (s : Bool) := if s then z.v else z.u

def paint (d q x : Nat) := (x <<< 1) ||| (if d=q then 0 else 1)

def swapD (d : Nat) := if d=0 then 0 else 3-d

def Ink.write (z : Ink) (d : Nat) : Ink :=
  let fresh : Ink := ⟨paint d 0 z.a, paint d 1 z.b, paint d 2 z.c,0,0⟩
  ⟨fresh.a,fresh.b,fresh.c,(z.u <<< 2) ||| fresh.skip d,
    (z.v <<< 2) ||| fresh.skip (swapD d)⟩

def ink : Nat → Nat → Ink
  | 0,_ => ⟨0,0,0,0,0⟩
  | n+1,w => (ink n (w/32)).write (w/8%4)

def marks (n w : Nat) :=
  let z := ink n w
  z.u &&& z.v

def allowed (n m k l r : Nat) :=
  let small := (1 <<< (2*k-1))-1
  k==0 || (decide (l+k ≤ n+r) && (((m >>> (n+r-(l+k))) &&& small) == small))

def factor (k : Nat) := min (3^k) 199
end PowerEight.Fan.Lane.Weave.Num
