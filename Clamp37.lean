import Paths37
import Guard
namespace PowerEight.Fan.Lane.Weave.Num
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
def g37S (i : Nat) : Nat :=
 select 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 16 (i%128)
def g37T (i : Nat) : Nat :=
 select 0x2aaaaaaaaaaaaaaaaaa 2 (i%128)
def g37P (i : Nat) : Nat :=
 select 0x67d40bfbce1ce6a75d4e03ac15781efc8320ce44f1084b 5 (i%128)
def g37L (_ : Nat) := 0
def g37AN (i : Nat) : Nat :=
 select 0x1d86169f7d19e78e186955576185d8a55d55638618e295a7df74f6ef9e775b3e95558db3e08218cf6dd3db82085d6cf7658a082199f7e38a58e58a082176296082199f7dd9625d55639628cf6ef9e78db3d19e7 18 (i%128)
def g37A (q : Nat) : Vec :=
  let t := g37AN q
  ⟨(select t 6 0 : Int)-32,(select t 6 1 : Int)-32,(select t 6 2 : Int)-32⟩
def g37BN (i : Nat) : Nat :=
 select 0x898878768898dc88988693c88988698788a196881adc881a8898a18a188981a8968898788698968898698898788963c88968a196881a768 12 (i%128)
def g37B (q : Nat) : Vec :=
  let t := g37BN q
  ⟨(select t 4 0 : Int)-8,(select t 4 1 : Int)-8,(select t 4 2 : Int)-8⟩
def g37 : Guard := ⟨g37S,g37T,g37L,g37P,g37A,g37B⟩
theorem close37_0 : Slice (guardTest w37 3 s37_3 false g37) 0 37 := verified (by decide +kernel)
theorem close37 : Slice (guardTest w37 3 s37_3 false g37) 0 37 := close37_0
end PowerEight.Fan.Lane.Weave.Num
