import Piece21
namespace PowerEight.Fan.Lane.Weave.Num

theorem bill_from_tree {s : Shelf} {L R : Net} {C : Costs} {q z w b u : Nat}
    (e : s.item q=w) (a : tree C L R 20 12 w q q z=(b,u))
    (v : mult (w%8)=1) (k : b<waste) : Bill s L R C q 1 b := by
  refine .slot q b z ?_
  unfold payable estimate
  simp [e,a,v,k]

theorem bill10 : Bill arc12 back forth fees 10 1 607843 :=
  bill_from_tree (w:=0) (z:=bag10 0) (u:=bag10 144270)
    (by decide +kernel) node10_0 (by decide +kernel) (by decide +kernel)
theorem subtotal1 : Bill arc12 back forth fees 10 1 607843 := bill10
end PowerEight.Fan.Lane.Weave.Num
