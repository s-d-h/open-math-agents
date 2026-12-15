import Paths151
import Guard
namespace PowerEight.Fan.Lane.Weave.Num
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
def g151S (i : Nat) : Nat :=
 select 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 16 (i%128)
def g151T (i : Nat) : Nat :=
 select 0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaa 2 (i%128)
def g151P (i : Nat) : Nat :=
 select 0x2cb5968612d600058058000084b8618402d62c058b0162d658b02184b01684b5a10212c00210008560002c0 6 (i%128)
def g151L (_ : Nat) := 0
def g151AN (i : Nat) : Nat :=
 select 0x10845bb7b76f3bd39ad72f4cdfb6bf6ddbe108c2113a5f0844e97c21184233dbe6fde6b5ca5f3dbe7b7cdfb6bf677a735ae52fcd6ad7ef2f4b5fb3bd277a5afde6b53d6a7ad66fd9d2f9ede74bcf5ab76f6bf794bf2f4e52f3bd27ad72f49eb5ca5f3dbe7b7e6b5ca5e7ad4ef4c211 15 (i%128)
def g151A (q : Nat) : Vec :=
  let t := g151AN q
  ⟨(select t 5 0 : Int)-16,(select t 5 1 : Int)-16,(select t 5 2 : Int)-16⟩
def g151BN (i : Nat) : Nat :=
 select 0x49647238e3d2391c8e48e4b2591c96472592c8e38f491c8e471c8e471e9237a472391c8e47238f4ba5d2392391c8ee9238e48e39238e5d2397491c8e46f491dd23925 9 (i%128)
def g151B (q : Nat) : Vec :=
  let t := g151BN q
  ⟨(select t 3 0 : Int)-4,(select t 3 1 : Int)-4,(select t 3 2 : Int)-4⟩
def g151 : Guard := ⟨g151S,g151T,g151L,g151P,g151A,g151B⟩
theorem close151_0 : Slice (guardTest w151 2 s151_2 false g151) 0 59 := verified (by decide +kernel)
theorem close151 : Slice (guardTest w151 2 s151_2 false g151) 0 59 := close151_0
end PowerEight.Fan.Lane.Weave.Num
