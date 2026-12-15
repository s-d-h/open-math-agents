import GeoKeys
namespace PowerEight.Fan.Lane.Weave.Num

structure File where
  keys : Nat → Nat
  axes : Nat → Nat

def File.tile (B : File) (i : Nat) := unpack (B.keys i)

def File.axis (B : File) (i : Nat) : Vec :=
  let c := B.axes (i-36312)
  let r := fun k => Int.ofNat ((c >>> k)%1024) - 512
  ⟨r 0,r 10,r 20⟩

def fullSides (k : Tile) := !k.a.isEmpty && !k.b.isEmpty
def seq (a b : Tile) := a.a == b.a && a.b == b.b

def matchRef (B : File) (k : Tile) (r : Nat) : Bool :=
  let idx := r % 65536
  let f := (r >>> 16)%8
  let q := (r >>> 19)%8
  if f=0 then seq (k.sym q) (B.tile idx)
  else fullSides k && seq ((k.shrink (f-1)).sym q) (B.tile idx)

def lower (B : File) (i : Nat) (k : Tile) (r : Nat) :=
  Nat.blt (r%65536) i && matchRef B k r

def slot (data j : Nat) := data >>> (4+22*j)
def allH (p : Nat → Bool) := p 0 && p 1 && p 2
def allV (p : Nat → Bool) := p 0 && p 1 && p 2 && p 3 && p 4 && p 5

def leftTest (B : File) (i : Nat) (k : Tile) (data : Nat) :=
  allH (fun d => lower B i (k.extendH d) (slot data d))

def sideTest (B : File) (i : Nat) (k : Tile) (data : Nat) :=
  allV (fun j => j == k.b.getLastD 6 || lower B i (k.extendV j) (slot data j))

def eliminate (B : File) (i data : Nat) :=
  let k := B.tile i
  let op := data%16
  if op=0 then Nat.blt (data/16) 6301 && (B.keys i == geoKey (data/16)) else
  if op=1 then leftTest B i k data else
  if op=2 then sideTest B i k data else
  if op=3 then leftTest B i k.turnH data else
  if op=4 then sideTest B i k.turnV data else
  if op=5 then lower B i k (data/16) else
    fullSides k && lower B i (k.shrink 0) (data/16)

def leads (B : File) (i d r : Nat) : Bool :=
  let k := B.tile i
  let n := r%65536
  if n<36312 then matchRef B (k.extendH d) r else
    Nat.blt n 38836 && seq ((k.extendH d).shrink 2) (B.tile n) &&
    decide (act (X (k.a.headD 0)) (B.axis i) = sm 3 (B.axis n))

def wheel (B : File) (i data : Nat) : Bool :=
  let u := B.axis i
  fullSides (B.tile i) && decide (u.x%3 ≠ 0) && decide (form u ≤ 478934) &&
    allH (fun d => leads B i d (slot data d))

def judge (B : File) (i data : Nat) :=
  if 36312≤i ∧ i<38836 then wheel B i data else eliminate B i data

def block (B : File) (start data count : Nat) : Bool :=
  Nat.rec true (fun i s => s &&
    judge B (start+i) ((data >>> (136*i)) % (1 <<< 136))) count

def Correct (B : File) (start count : Nat) :=
  ∀ i, i<count → ∃ n, judge B (start+i) n = true

theorem part {B : File} {start count : Nat} (data : Nat)
    (h : block B start data count=true) : Correct B start count := by
  intro i hi
  induction count with
  | zero => exact (Nat.not_lt_zero _ hi).elim
  | succ count ih =>
    change (block B start data count && _) = true at h
    rw [Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l|e
    · exact ih h.1 l
    · subst i; exact ⟨_,h.2⟩

theorem join {B : File} {s a b : Nat}
    (x : Correct B s a) (y : Correct B (s+a) b) : Correct B s (a+b) := by
  intro i hi
  by_cases f : i<a
  · exact x i f
  · have e := y (i-a) (by omega)
    rw [show s+a+(i-a)=s+i by omega] at e
    exact e

end PowerEight.Fan.Lane.Weave.Num
