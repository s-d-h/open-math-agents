import Paths13
import Guard
namespace PowerEight.Fan.Lane.Weave.Num
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
def g13S (i : Nat) : Nat :=
 select 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 16 (i%128)
def g13T (i : Nat) : Nat :=
 select 0x2aaaaaaaaaaa 2 (i%128)
def g13P (i : Nat) : Nat :=
 select 0x6e0e06e06e00e6e0aaaa0 4 (i%128)
def g13L (_ : Nat) := 0
def g13AN (i : Nat) : Nat :=
 select 0xbad889874badbda2778895aabda277baa5ad5ad8895da847e775da5aabaa874847e77 12 (i%128)
def g13A (q : Nat) : Vec :=
  let t := g13AN q
  ⟨(select t 4 0 : Int)-8,(select t 4 1 : Int)-8,(select t 4 2 : Int)-8⟩
def g13BN (i : Nat) : Nat :=
 select 0x4564b1c8acaa39256e4aa395c8ac564b2a91c7254dcae472471c 9 (i%128)
def g13B (q : Nat) : Vec :=
  let t := g13BN q
  ⟨(select t 3 0 : Int)-4,(select t 3 1 : Int)-4,(select t 3 2 : Int)-4⟩
def g13 : Guard := ⟨g13S,g13T,g13L,g13P,g13A,g13B⟩
theorem close13_0 : Slice (guardTest w13 1 s13_1 false g13) 0 23 := verified (by decide +kernel)
theorem close13 : Slice (guardTest w13 1 s13_1 false g13) 0 23 := close13_0
end PowerEight.Fan.Lane.Weave.Num
