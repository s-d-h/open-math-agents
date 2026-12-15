
namespace PowerEight.Fan.FanPrime.Quarry
def primes : List Nat := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 109, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197]
def rare : List Nat := [
  18260980171907,
  40521401838107,
  44567604753947,
  45105098359238,
  45810476679038,
  74502790310102,
  80522118921038,
  109906132878782,
  113915473060862,
  121170102657563,
  148520494098827,
  179720045817398,
  188225557306403,
  189010465662923,
  197807685153323,
  210488426856827,
  211404890435627,
  226649852686502,
  234190707120227,
  242606769554363]

def byte (a i : Nat) := (a >>> (8*i))%256

structure Jump where
  q : Nat
  inv : Nat
  count : Nat
  digits : Nat
  proof : Nat

structure Mask where
  q : Nat
  inv : Nat
  bits : Nat
  depth : Nat
  proof : Nat

def all (n : Nat) (p : Nat → Bool) : Bool :=
  Nat.rec true (fun i a => a && p i) n

def jumpValid (S : Nat) (m : Jump) :=
  decide (m.q ∈ primes ∧ S*m.inv%m.q=1 ∧ 0<m.count) &&
  all m.q (fun u =>
    let d := byte m.proof u
    decide (((m.q=5 ∨ (0<d ∧ d<m.q)) ∧ (d^2+S*u)%m.q=0) ∨ (d<m.count ∧ byte m.digits d=u)))
def maskValid (S width : Nat) (m : Mask) :=
  decide (m.q ∈ primes ∧ S*m.inv%m.q=1 ∧ width+m.q≤m.q <<< m.depth) &&
  all m.q (fun u =>
    let d := byte m.proof u
    m.bits.testBit u || decide (((m.q=5 ∨ (0<d ∧ d<m.q)) ∧ (d^2+S*u)%m.q=0)))

def jumpsValid : Nat → List Jump → Bool
  | _,[] => true
  | S,m::ms => jumpValid S m && jumpsValid (S*m.q) ms

def stride : Nat → List Jump → Nat
  | S,[] => S
  | S,m::ms => stride (S*m.q) ms

def size : List Jump → Nat
  | [] => 1
  | m::ms => m.count * size ms

def offset (m : Jump) (r i : Nat) :=
  (byte m.digits (i%m.count)+m.q-(r*m.inv)%m.q)%m.q

def base : Nat → List Jump → Nat → Nat → Nat
  | _,[],r,_ => r
  | S,m::ms,r,i => base (S*m.q) ms (r+S*offset m r i) (i/m.count)

structure Plan where
  jumps : List Jump
  width : Nat
  masks : List Mask

def good (p : Plan) :=
  jumpsValid 24 p.jumps &&
  p.masks.all (maskValid (stride 24 p.jumps) p.width)

def spread (q bits z : Nat) : Nat :=
  Nat.rec bits (fun i a => a ||| (a <<< (q <<< i))) z

def keep (m : Mask) (r : Nat) :=
  spread m.q m.bits m.depth >>> (r*m.inv%m.q)

def sieve (r : Nat) : List Mask → Nat → Nat
  | [],x => x
  | m::ms,x => if x=0 then 0 else sieve r ms (x &&& keep m r)

def safe (S r width x : Nat) : Bool :=
  if x=0 then true else
  rare.any (fun n =>
    let t := n/S
    decide (t<width ∧ r+S*t=n ∧ x=1 <<< t))

def line (p : Plan) (r i : Nat) :=
  let a := base 24 p.jumps r i
  safe (stride 24 p.jumps) a p.width (sieve a p.masks ((1 <<< p.width)-1))

def batch (p : Plan) (r start len : Nat) :=
  all len (fun i => line p r (start+i))

def Covers (p : Plan) (r start len : Nat) :=
  ∀ i, i<len → line p r (start+i)=true

theorem each {len : Nat} {p : Nat → Bool} (h : all len p=true) {i : Nat} (hi : i<len) :
    p i=true := by
  induction len with
  | zero => omega
  | succ n ih =>
    change (all n p && p n)=true at h
    rw [Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l|e
    · exact ih h.1 l
    · subst i;exact h.2

theorem part {p : Plan} {r start len : Nat} (h : batch p r start len=true) :
    Covers p r start len :=
  fun _ hi => each h hi

theorem join {p : Plan} {r s a b : Nat}
    (x : Covers p r s a) (y : Covers p r (s+a) b) : Covers p r s (a+b) := by
  intro i hi
  by_cases f : i<a
  · exact x i f
  · have e := y (i-a) (by omega)
    rw [show s+a+(i-a)=s+i by omega] at e
    exact e

def Clear (r b : Nat) := ∃ p, good p=true ∧ b<stride 24 p.jumps*p.width ∧ Covers p r 0 (size p.jumps)

end PowerEight.Fan.FanPrime.Quarry
