import ArcNum
namespace PowerEight.Fan.Lane.Weave.Num
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000
def arc0Offset (i : Nat) : Nat :=
 select 0x0 1 (i%128)
def arc0Item (i : Nat) : Nat :=
 select 0x7fff398a418820 5 (i%128)
def arc0Rank (i : Nat) : Nat :=
 select 0x0 1 (i%128)
def arc0 : Shelf := ⟨11,arc0Offset,5,arc0Item,arc0Rank⟩
theorem seedArc : ∀ i : Fin 8, arc0.has i.val=true := by decide +kernel
def arc1Offset (i : Nat) : Nat :=
 select 0x2210f510000 4 (i%128)
def arc1Item (i : Nat) : Nat :=
 select 0x73e51f366f125089c0864a68a01f1f1f540b1ff11f07b204211f2dcb00 8 (i%128)
def arc1Rank (i : Nat) : Nat :=
 select 0x0 1 (i%128)
def arc1 : Shelf := ⟨29,arc1Offset,13,arc1Item,arc1Rank⟩
def proof0arc (i : Nat) : Nat :=
 select 0x0 1 (i%128)
theorem leap0_0 : Slice (hop 0 arc0 arc1 proof0arc) 0 11 := verified (by decide +kernel)
theorem leap0 : Slice (hop 0 arc0 arc1 proof0arc) 0 11 := leap0_0
end PowerEight.Fan.Lane.Weave.Num
