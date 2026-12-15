import Gate
namespace PowerEight.Fan.Lane.Weave.Num.Ram

def R11 : Nat → Mat
 | 0 => ⟨⟨5,-12,0⟩,⟨8,5,0⟩,⟨0,0,11⟩⟩
 | 1 => ⟨⟨5,12,0⟩,⟨8,-5,0⟩,⟨0,0,-11⟩⟩
 | 2 => ⟨⟨-7,6,12⟩,⟨4,-5,12⟩,⟨4,6,1⟩⟩
 | 3 => ⟨⟨-7,6,-12⟩,⟨4,-5,-12⟩,⟨-4,-6,1⟩⟩
 | 4 => ⟨⟨-7,-6,12⟩,⟨4,5,12⟩,⟨-4,6,-1⟩⟩
 | 5 => ⟨⟨-7,-6,-12⟩,⟨4,5,-12⟩,⟨4,-6,-1⟩⟩
 | 6 => ⟨⟨8,-9,-3⟩,⟨6,7,6⟩,⟨-1,-3,10⟩⟩
 | 7 => ⟨⟨8,-9,3⟩,⟨6,7,-6⟩,⟨1,3,10⟩⟩
 | 8 => ⟨⟨8,9,-3⟩,⟨6,-7,6⟩,⟨1,-3,-10⟩⟩
 | 9 => ⟨⟨8,9,3⟩,⟨6,-7,-6⟩,⟨-1,3,-10⟩⟩
 | 10 => ⟨⟨11,0,0⟩,⟨0,7,-12⟩,⟨0,6,7⟩⟩
 | _ => ⟨⟨11,0,0⟩,⟨0,7,12⟩,⟨0,-6,7⟩⟩


def minus (i : Nat) : Bool := (0xcce >>> i) % 2 == 1
def Z (i : Nat) := if minus i then flipSign (R11 i) else R11 i
def xz (d s : Nat) := (0x324261508100b29011a22170413110722092a10260b18052b0a022011251307182406291 >>> (8*(12*d+s)))%256
def yz (i s : Nat) := (0x6013859541b034715402a32212708494a05161250345b233058120a163733214529044b59104b13062721523804355a49382b3a2243540506574011164754253a5b4839221310010 >>> (8*(12*i+s)))%256
def trans (d s : Nat) := xz d s %16
def descend (d s : Nat) := xz d s /16
def change5 (i s : Nat) := yz i s %16
def change11 (i s : Nat) := yz i s /16
def back (s : Nat) := (0xab8967234501 >>> (4*s))%16
def mirror (s : Nat) := (0xba6789234501 >>> (4*s))%16
def turn (s : Nat) := (0xab8967452310 >>> (4*s))%16

structure Board where
  i : Nat
  s : Nat
  t : Nat
  deriving DecidableEq

def sort (i s t : Nat) : Board := if s<t then ⟨i,s,t⟩ else ⟨i,t,s⟩

def go (d : Nat) (k : Board) := sort (down d k.i) (descend d k.s) (descend d k.t)
def mir (k : Board) := sort (ymirror k.i) (mirror k.s) (mirror k.t)
def rev (k : Board) := sort (yturn k.i) (turn k.s) (turn k.t)
def side (k : Board) := sort k.i (change11 k.i k.s) (change11 k.i k.t)
def pass (k : Board) (s j : Nat) := sort (change5 k.i s) (back s) j

def last : Word → Board → Board
  | [], k => k
  | d::a,k => last a (go d k)
def switch11 : Nat → Word → Word
  | _,[] => []
  | s,d::a => trans d s :: switch11 (descend d s) a

structure Cell where
  k : Board
  a : Word
  deriving DecidableEq

def Cell.mir (b : Cell) : Cell := ⟨Ram.mir b.k,b.a.map xmirror⟩
def Cell.rev (b : Cell) : Cell := ⟨Ram.rev (last b.a b.k),b.a.reverse⟩
def Cell.side (b : Cell) : Cell := ⟨Ram.side b.k,col b.k.i b.a⟩
def Cell.pass (b : Cell) (s j : Nat) : Cell := ⟨Ram.pass b.k s j,switch11 s b.a⟩
def Cell.sym (r : Nat) (b : Cell) :=
  let c := if r%2=1 then b.mir else b
  let h := if r/2%2=1 then c.rev else c
  if r/4%2=1 then h.side else h

def Cell.append (b : Cell) (d : Nat) : Cell := ⟨b.k,b.a++[d]⟩
def Cell.left (b : Cell) : Cell := ⟨b.k,b.a.dropLast⟩
def Cell.right (b : Cell) : Cell := ⟨go (b.a.headD 0) b.k,b.a.tail⟩

def read (n : Nat) : Cell :=
  ⟨⟨n%8,n/8%16,n/128%16⟩, digits 4 6 (n >>> 11)⟩

def point (r : Int) (F : Mat) : Test := (r,sm 3 F.a,sm 3 F.b)

def six (k : Board) (r : Int) (F : Mat) :=
  let p := comp (Y k.i) F
  let q := fun j => comp (Z j) F
  let h := fun j => comp (Z (change11 k.i j)) p
  [point r F, point (5*r) p,
   point (11*r) (q k.s), point (55*r) (h k.s),
   point (11*r) (q k.t), point (55*r) (h k.t)]

def strip : Word → Board → Int → Mat → List Test
  | [],k,r,F => six k r F
  | d::a,k,r,F => six k r F ++ strip a (go d k) (3*r) (comp (X d) F)

def scaled (u : Mat) : Mat := ⟨sm 224 u.a,sm 224 u.b,sm 224 u.c⟩

def verify (b : Cell) (n : Nat) := !(scan (strip b.a b.k 1 (diag 1)) (dirs.map scaled) n == 0)

end PowerEight.Fan.Lane.Weave.Num.Ram
