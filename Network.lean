import Steps
namespace PowerEight.Fan.Lane.Weave.Num

def chunks (b z n : Nat) : List Nat :=
  (List.range n).map fun i => select z b i

structure Costs where
  size : Nat
  children : Nat → List Nat
  exacts : Nat → Nat
  bounds : Nat → Nat

def Costs.value (C : Costs) (q i : Nat) := select (C.exacts q) 17 i
def Costs.cap (C : Costs) (q i : Nat) := select (C.bounds q) 27 i

def Costs.sum (C : Costs) (q i : Nat) :=
  ((C.children q).map (fun k => C.value k i)).sum

def Costs.valid (C : Costs) (q : Nat) : Bool :=
  (C.children q).all (fun k => decide (k < C.size)) &&
  decide (1≤C.value q 0 ∧ 3*C.sum q 19 ≤ 5*C.value q 19 ∧
          1024*C.value q 19 ≤ C.cap q 19) &&
  every 19 (fun i =>
    decide (C.sum q i ≤ C.value q (i+1) ∧ 1024*C.value q i ≤ C.cap q i ∧
        3*C.cap q (i+1) ≤ 5*C.cap q i))

structure Net where
  data : Nat → Nat

def Net.color (G : Net) (q : Nat) := G.data q % 2048
def Net.adj (G : Net) (q : Nat) := chunks 19 (G.data q / 16384) (G.data q / 2048 % 8)
def Net.valid (G : Net) (C : Costs) (size q : Nat) : Bool :=
  decide (G.color q < C.size) &&
  (G.adj q).all (fun e => decide (e/32 < size)) &&
  decide ((G.adj q).map (fun e => G.color (e/32))=C.children (G.color q))

def lanes (s t : Shelf) (L R : Net) (q : Nat) : Bool :=
  let w := t.item q
  let a := s.find (w%(8*32^12))
  let b := s.find (w/32)
  (w/8%4==3) ||
    decide (32*a+(w/8%4+4*(w%8)) ∈ L.adj b ∧ 32*b+w/(8*32^12) ∈ R.adj a)

end PowerEight.Fan.Lane.Weave.Num
