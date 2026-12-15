import RamKeys

namespace PowerEight.Fan.Lane.Weave.Num.Ram

structure Catalog where
  keys : Nat → Nat
  axes : Nat → Nat
  roots : Nat → Nat

def label (B : Catalog) (i : Nat) := read (B.keys i)
def ax (B : Catalog) (i : Nat) : Vec :=
  let c := B.axes (i-19367)
  let r := fun k => Int.ofNat ((c >>> k)%256) - 128
  ⟨r 0,r 8,r 16⟩

def eqCell (u v : Cell) := decide (u.k=v.k) && (u.a==v.a)
def idx (r : Nat) := r%32768
def sub (r d : Nat) := r >>> (4+18*d)
def matchCell (B : Catalog) (u : Cell) (r : Nat) :=
  eqCell (u.sym ((r >>> 15)%8)) (label B (idx r))

def reduces (B : Catalog) (i : Nat) (u : Cell) (r : Nat) :=
  Nat.blt (idx r) i && matchCell B u r

def triple (B : Catalog) (i : Nat) (u : Cell) (r : Nat) :=
  allH (fun d => reduces B i (u.append d) (sub r d))

def twelve (B : Catalog) (i : Nat) (u : Cell) (s r : Nat) :=
  decide (∀ j : Fin 12, j.val≠back s → reduces B i (u.pass s j) (sub r j) = true)

def exclude (B : Catalog) (i r : Nat) :=
  let u := label B i
  let op := r%16
  if op=0 then Nat.blt (r/16) 2680 && (B.keys i == indexGeo (r/16)) else
  if op=1 then triple B i u r else
  if op=2 then triple B i u.rev r else
  if op=3 then twelve B i u u.k.s r else
  if op=4 then twelve B i u u.k.t r else
  if op=5 then reduces B i u.left (r/16) else
    !u.a.isEmpty && reduces B i u.right (r/16)

def transit (B : Catalog) (i d r : Nat) :=
  let u := label B i
  let j := idx r
  if j < 19367 then matchCell B (u.append d) r else
    Nat.blt j 20215 && eqCell (u.append d).right (label B j) &&
      decide (act (X (u.a.headD 0)) (ax B i)=sm 3 (ax B j))

def spin (B : Catalog) (i r : Nat) :=
  let v := ax B i
  !(label B i).a.isEmpty && decide (v.x%3≠0) && decide (form v ≤ 11195) &&
  allH (fun d => transit B i d (sub r d))

def treeStep (B : Catalog) (i d r : Nat) :=
  let u := (label B i).append d
  let j := idx r
  if j < 19367 then matchCell B u r else Nat.blt j i && eqCell u (label B j)

def inspect (B : Catalog) (i r : Nat) :=
  if i<19367 then exclude B i r else
  if i<20215 then spin B i r else
  allH (fun d => treeStep B i d (sub r d))

def audit (B : Catalog) (start data count : Nat) : Bool :=
  Nat.rec true (fun i s => s &&
    inspect B (start+i) ((data >>> (220*i)) % (1 <<< 220))) count

def Approved (B : Catalog) (start count : Nat) :=
  ∀ i, i<count → ∃ n, inspect B (start+i) n = true

theorem checkPiece {B : Catalog} {start count : Nat} (data : Nat)
    (h : audit B start data count=true) : Approved B start count := by
  intro i hi
  induction count with
  | zero => exact (Nat.not_lt_zero _ hi).elim
  | succ count ih =>
    change (audit B start data count && _) = true at h
    rw [Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l|e
    · exact ih h.1 l
    · subst i; exact ⟨_,h.2⟩

theorem combine {B : Catalog} {s a b : Nat}
    (x : Approved B s a) (y : Approved B (s+a) b) : Approved B s (a+b) := by
  intro i hi
  by_cases f : i<a
  · exact x i f
  · have e := y (i-a) (by omega)
    rw [show s+a+(i-a)=s+i by omega] at e
    exact e

def Initial (B : Catalog) : Prop :=
  ∀ i : Fin 6, ∀ s t : Fin 12, s.val<t.val →
    let j := B.roots (i.val*144+s.val*12+t.val)
    20215 ≤ j ∧ j<23611 ∧ label B j = ⟨⟨i,s,t⟩,[]⟩

end PowerEight.Fan.Lane.Weave.Num.Ram
