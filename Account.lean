import Forest

namespace PowerEight.Fan.Lane.Weave.Num

def mult (a : Nat) : Nat :=
  match a with
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 4 => 4
  | _ => 0

def payable (s : Shelf) (L R : Net) (C : Costs) (i b z : Nat) : Bool :=
  let r := mult (s.item i%8)
  r == 0 || (let v := estimate s L R C i z
             decide (v<waste ∧ r*v≤b))

inductive Bill (s : Shelf) (L R : Net) (C : Costs) : Nat → Nat → Nat → Prop
  | slot (i b z : Nat) (h : payable s L R C i b z=true) : Bill s L R C i 1 b
  | join {i n x m y : Nat} (a : Bill s L R C i n x) (b : Bill s L R C (i+n) m y) :
      Bill s L R C i (n+m) (x+y)

end PowerEight.Fan.Lane.Weave.Num
