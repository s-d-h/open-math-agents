namespace PowerEight.Fan.Lane.Weave.Num
structure Vec where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq

def dot (r v : Vec) := r.x*v.x+r.y*v.y+r.z*v.z
def sm (s : Int) (v : Vec) : Vec := ⟨s*v.x,s*v.y,s*v.z⟩
def add (v w : Vec) : Vec := ⟨v.x+w.x,v.y+w.y,v.z+w.z⟩
def sub (v w : Vec) : Vec := ⟨v.x-w.x,v.y-w.y,v.z-w.z⟩
def neg (v : Vec) := sm (-1) v

structure Mat where
  a : Vec
  b : Vec
  c : Vec
  deriving DecidableEq

def act (R : Mat) (v : Vec) : Vec := ⟨dot R.a v,dot R.b v,dot R.c v⟩
def lin (r : Vec) (R : Mat) := add (add (sm r.x R.a) (sm r.y R.b)) (sm r.z R.c)
def comp (R S : Mat) : Mat := ⟨lin R.a S, lin R.b S, lin R.c S⟩


def diag (p : Int) : Mat := ⟨⟨p,0,0⟩,⟨0,p,0⟩,⟨0,0,p⟩⟩

def form (v : Vec) : Int := 2*v.x^2+3*v.y^2+6*v.z^2

def rot (i : Nat) : Mat :=
  if i=0 then ⟨⟨3,0,0⟩,⟨0,1,-4⟩,⟨0,2,1⟩⟩ else
  if i=1 then ⟨⟨0,3,-3⟩,⟨2,1,2⟩,⟨1,-1,-2⟩⟩ else
    ⟨⟨0,-3,3⟩,⟨2,-1,-2⟩,⟨1,1,2⟩⟩

def r5 : Nat → Mat
 | 0 => ⟨⟨5,0,0⟩,⟨0,5,0⟩,⟨0,0,5⟩⟩
 | 1 => ⟨⟨-1,6,0⟩,⟨4,1,0⟩,⟨0,0,-5⟩⟩
 | 2 => ⟨⟨-1,-6,0⟩,⟨4,-1,0⟩,⟨0,0,5⟩⟩
 | 3 => ⟨⟨-4,3,3⟩,⟨2,1,6⟩,⟨1,3,-2⟩⟩
 | 4 => ⟨⟨-4,3,-3⟩,⟨2,1,-6⟩,⟨-1,-3,-2⟩⟩
 | 5 => ⟨⟨-4,-3,3⟩,⟨2,-1,6⟩,⟨-1,3,2⟩⟩
 | _ => ⟨⟨-4,-3,-3⟩,⟨2,-1,-6⟩,⟨1,-3,2⟩⟩


def flipSign (x : Mat) : Mat := ⟨x.a,neg x.b,neg x.c⟩

def X (d : Nat) := if d=2 then flipSign (rot d) else rot d
def alt (i : Nat) := i=1 ∨ 4 ≤ i
instance (i : Nat) : Decidable (alt i) := by unfold alt;infer_instance
def Y (i : Nat) := if alt i then flipSign (r5 (i+1)) else r5 (i+1)
def salt (d i : Nat) := (0x249a80cc22acd804b440a2e >>> (5*(d*6+i))) % 32
def across (d i : Nat) := salt d i % 4
def down (d i : Nat) := salt d i / 4
def xmirror (d : Nat) := if d=0 then 0 else 3-d
def ymirror (i : Nat) := (0x234501 >>> (4*i))%16
def yturn (i : Nat) := (0x452310 >>> (4*i))%16


abbrev Word := List Nat
def row : Nat → Word → Word
 | _, [] => []
 | d, i::b => down d i :: row (across d i) b

def col : Nat → Word → Word
 | _, [] => []
 | i, d::a => across d i :: col (down d i) a

def rows : Word → Word → Word
 | [], b => b
 | d::a,b => rows a (row d b)

def cols : Word → Word → Word
 | [], a => a
 | i::b,a => cols b (col i a)


structure Tile where
  a : Word
  b : Word
  deriving DecidableEq, Repr


def Tile.mir (k : Tile) : Tile := ⟨k.a.map xmirror,k.b.map ymirror⟩
def Tile.turnH (k : Tile) : Tile := ⟨k.a.reverse,(rows k.a k.b).map yturn⟩
def Tile.turnV (k : Tile) : Tile := ⟨cols k.b k.a,k.b.reverse⟩
def Tile.sym (r : Nat) (k : Tile) : Tile :=
  let l := if r%2=1 then k.mir else k
  let p := if r/2%2=1 then l.turnH else l
  if r/4%2=1 then p.turnV else p


def Tile.shrink (r : Nat) (k : Tile) : Tile :=
  if r=0 then ⟨k.a.dropLast,k.b⟩ else
  if r=1 then ⟨k.a,k.b.dropLast⟩ else
  if r=2 then ⟨k.a.tail,row (k.a.headD 0) k.b⟩ else
  ⟨col (k.b.headD 0) k.a,k.b.tail⟩


def Tile.extendH (k : Tile) (d : Nat) : Tile := ⟨k.a++[d], k.b⟩
def Tile.extendV (k : Tile) (i : Nat) : Tile := ⟨k.a, k.b++[i]⟩


def det3 (a b c : Vec) : Int :=
  a.x*(b.y*c.z-b.z*c.y)+a.y*(b.z*c.x-b.x*c.z)+a.z*(b.x*c.y-b.y*c.x)

def conflict (a b c d : Vec) : Bool :=
  decide (0<det3 a b c) && decide (det3 d b c≤0) &&
  decide (det3 a d c≤0) && decide (det3 a b d≤0)


abbrev Test := Int × Vec × Vec


def unitA : Vec := ⟨1,0,0⟩
def unitB : Vec := ⟨0,1,0⟩
def unitC : Vec := ⟨0,0,1⟩

def fallback : Test := (1,unitA,unitB)


def dirs : List Mat :=
  [⟨unitA,unitB,unitC⟩,⟨neg unitA,unitB,unitC⟩,⟨unitB,unitA,unitC⟩,
   ⟨neg unitB,unitA,unitC⟩,⟨unitC,unitA,unitB⟩,⟨neg unitC,unitA,unitB⟩]


def vertical : Word → Int → Mat → List Test
  | [],d,F => [(d,F.a,F.b)]
  | i::b,d,F => (d,F.a,F.b)::vertical b (5*d) (comp (Y i) F)

def tests : Word → Word → Int → Mat → List Test
  | [],b,d,F => vertical b d F
  | i::a,b,d,F => vertical b d F ++ tests a (row i b) (3*d) (comp (X i) F)

def panels (k : Tile) := tests k.a k.b 1 (diag 1)


def assess (L : List Test) (u : Vec) : Nat → Nat → List Vec → Nat
 | 0, _, _ => 0
 | k+1, n, A =>
   if n=0 then 0 else
   let i := n%64
   if i<60 then
     let f := L.getD i fallback
     let r := assess L u k (n/64) (sub (sm f.1 u) (sm 448 f.2.1)::A)
     assess L u k r (add (sm 2 f.2.1) (sm 3 f.2.2)::sub (sm 2 f.2.1) (sm 3 f.2.2)::A)
   else
     let row := fun j => A.getD j u
     if conflict (row (n/64%32)) (row (n/2048%32)) (row (n/65536%32)) (row (i-60)) then
       n/2097152 else 0


def border (u : Mat) : List Vec :=
  let d := sm 2049 u.a
  [add d (sm 2048 u.b), sub d (sm 2048 u.b), add d (sm 2048 u.c),sub d (sm 2048 u.c)]

def scan (L : List Test) : List Mat → Nat → Nat
 | [],n => n
 | u::s,n => scan L s (assess L u.a 20 n (border u))


def valid (k : Tile) (n : Nat) : Bool := !(scan (panels k) dirs n == 0)


end PowerEight.Fan.Lane.Weave.Num
