import WeaveNum

namespace PowerEight.Fan.Lane.Weave.Num.Zed
def mass (a : Vec) : Int := 3*a.x^2+2*a.y^2+a.z^2
def pair (u v : Vec) := 3*u.x*v.x+2*u.y*v.y+u.z*v.z
def test (d : Nat) (u : Vec) : Int :=
  if d=0 then 2*u.y-2*u.z else if d=1 then 3*u.x-u.z else 2*u.y-6*u.x
def turn (d : Nat) : Mat :=
  ⟨⟨4,-2,-1⟩,if d=2 then ⟨-3,-1,-3⟩ else ⟨3,1,3⟩,
             if d=1 then ⟨-3,-6,2⟩ else ⟨3,6,-2⟩⟩
def other (d : Nat) : Mat :=
  ⟨⟨4,-2,-1⟩,if d/2%2=1 then ⟨-3,-1,-3⟩ else ⟨3,1,3⟩,
             if d%2=1 then ⟨-3,-6,2⟩ else ⟨3,6,-2⟩⟩
def minus (m : Mat) : Mat := ⟨neg m.a,neg m.b,neg m.c⟩

structure Label where
  m : Mat
  arrows : Nat
  levels : Nat
structure Book where
  q : Nat
  u : Int
  v : Int
  depth : Nat
  entry : Nat → Label

def P (B : Book) (i : Nat) : Vec :=
  if i=B.q then ⟨1,B.u,B.v⟩ else
  let s := Int.ofNat i
  ⟨-1-2*s^2,(1-2*s^2)*B.u-4*B.v*s,(1-2*s^2)*B.v+2*B.u*s⟩
def divisible (q : Int) (a : Vec) :=
  decide (a.x%q=0 ∧ a.y%q=0 ∧ a.z%q=0)
def seed (B : Book) (i : Nat) (r : Vec) : Bool :=
  let m := (B.entry (2*i)).m
  let p := P B i
  let q := Int.ofNat B.q
  let a : Vec := ⟨m.a.x,m.b.x,m.c.x⟩
  let b : Vec := ⟨m.a.y,m.b.y,m.c.y⟩
  let c : Vec := ⟨m.a.z,m.b.z,m.c.z⟩
  decide ((B.entry (2*i+1)).m=minus m) &&
  divisible q (sub m.a (sm r.x p)) &&
  divisible q (sub m.b (sm r.y p)) &&
  divisible q (sub m.c (sm r.z p)) &&
  decide (mass a=3*q^2 ∧ mass b=2*q^2 ∧ mass c=q^2 ∧
    pair a b=0 ∧ pair a c=0 ∧ pair b c=0)
def parallel (a : Vec) :=
  decide ((a.y-2*a.x)%5=0 ∧ (a.z-a.x)%5=0)
def stray (m : Mat) := parallel (add m.a m.b) || parallel (sub m.a m.b)
def link (B : Book) (k d : Nat) := ((B.entry k).arrows >>> (12*d)) % 4096
def move (B : Book) (k d : Nat) := link B k d / 4
def ticket (B : Book) (k d : Nat) : Bool :=
  let j := move B k d
  decide (j<2*(B.q+1) ∧
    comp (B.entry j).m (turn d) = comp (other (link B k d)) (B.entry k).m)
def licensed (B : Book) (k : Nat) :=
  let m := (B.entry k).m
  stray m || (parallel (lin ⟨1,2,1⟩ m) &&
    ticket B k 0 && ticket B k 1 && ticket B k 2)

def finish (B : Book) : Nat → Word → Nat
 | k,[] => k
 | k,d::ds => finish B (move B k d) ds
def walls : List Vec := [⟨1,1,0⟩,⟨1,-1,0⟩,⟨1,-3,-4⟩,⟨7,-1,2⟩]
def zone (B : Book) (k : Nat) := walls ++ walls.map (fun r => lin r (B.entry k).m)
def rows (B : Book) : Nat → Word → List Vec
  | k,[] => zone B k
  | k,d::ds => zone B k ++ (rows B (move B k d) ds).map (fun r => lin r (turn d))
def blocked (L : List Vec) (c : Nat) :=
  let r := fun i => L.getD ((c >>> i)%64) ⟨1,1,0⟩
  conflict (r 0) (r 6) (r 12) (r 18)

def index : Word → Nat
 | [] => 0
 | d::ds => d+3*index ds
def slot (B : Book) (k : Nat) (ds : Word) :=
  (B.entry k).levels >>> (48 * index ds)
def level (B : Book) (k : Nat) (ds : Word) := slot B k ds % 4096
def axis (B : Book) (k : Nat) (ds : Word) : Vec :=
  let w := slot B k ds
  let r := fun i => Int.ofNat ((w >>> i)%4096)-2048
  ⟨r 12,r 24,r 36⟩
def steady (d : Nat) (x y : Vec) :=
  decide (0 < mass x ∧ mass x<100000000 ∧ test d y%5≠0 ∧
    (act (turn d) x=sm 5 y ∨ act (turn d) x=sm (-5) y))
def falls (B : Book) (k : Nat) (ds : Word) :=
  let d := ds.headD 0
  let j := move B k d
  let a := ds.take B.depth
  let b := ds.tail
  let x := level B k a
  let y := level B j b
  decide (y<x) || (decide (y=x) && steady d (axis B k a) (axis B j b))

inductive Tree where
  | endAt
  | cut (c : Nat)
  | lost
  | fork (x y z : Tree)

def audit (B : Book) (k : Nat) : Word → Tree → Bool
 | ds,.endAt => decide (ds.length=B.depth+1) && falls B k ds
 | ds,.cut c => blocked (rows B k ds) c
 | ds,.lost => stray (B.entry (finish B k ds)).m
 | ds,.fork x y z => decide (ds.length≤B.depth) &&
      audit B k (ds++[0]) x && audit B k (ds++[1]) y && audit B k (ds++[2]) z

def Checked (B : Book) := ∀ i, i≤B.q →
  (∃ r, seed B i r=true) ∧
  (licensed B (2*i)=true ∧ ∃ t, audit B (2*i) [] t=true) ∧
  (licensed B (2*i+1)=true ∧ ∃ t, audit B (2*i+1) [] t=true)

def Accepted (q : Nat) := ∃ B : Book, B.q=q ∧
    (2+3*B.u^2+6*B.v^2)%Int.ofNat B.q=0 ∧ Checked B

def check (B : Book) (i : Nat) (r : Vec) (a b : Tree) :=
  seed B i r && licensed B (2*i) && audit B (2*i) [] a &&
  licensed B (2*i+1) && audit B (2*i+1) [] b

def Segment (B : Book) (s n : Nat) :=
  ∀ i, i<n → ∃ r a b, check B (s+i) r a b=true

theorem one {B : Book} {i : Nat} (r : Vec) (a b : Tree)
    (h : check B i r a b=true) : Segment B i 1 := by
  intro j hj
  have : j=0 := by omega
  subst j; exact ⟨r,a,b,h⟩

theorem join {B : Book} {s a b : Nat}
    (x : Segment B s a) (y : Segment B (s+a) b) : Segment B s (a+b) := by
  intro i hi
  by_cases f : i<a
  · exact x i f
  · have e := y (i-a) (by omega)
    rw [show s+a+(i-a)=s+i by omega] at e
    exact e

theorem accept (B : Book) (h : (2+3*B.u^2+6*B.v^2)%Int.ofNat B.q=0)
    (a : Segment B 0 (B.q+1)) : Accepted B.q := by
  refine ⟨B,rfl,h,?_⟩
  intro i hi
  obtain ⟨r,u,v,f⟩ := a i (by omega)
  simp only [Nat.zero_add,check,Bool.and_eq_true] at f
  exact ⟨⟨r,f.1.1.1.1⟩,⟨f.1.1.1.2,u,f.1.1.2⟩,f.1.2,v,f.2⟩

end PowerEight.Fan.Lane.Weave.Num.Zed
