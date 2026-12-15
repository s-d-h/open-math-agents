import Paths79
import Guard
namespace PowerEight.Fan.Lane.Weave.Num
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
def g79S (i : Nat) : Nat :=
 select 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 16 (i%128)
def g79T (i : Nat) : Nat :=
 select 0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa 2 (i%128)
def g79P (i : Nat) : Nat :=
 select 0x8401376b022c62000311a20dac002000880ec22c584d8a7364c69b08206b74f010a176206b12e34ba74e4d09b2e34da73701db7425dd8000dd8b14300237 7 (i%128)
def g79L (_ : Nat) := 0
def g79AN (i : Nat) : Nat :=
 select 0x3592474f6e071f76d9d1861be79e3b6774c62082182084b92474c623b67ca7aa39eda5555186182085755ba555696d55d555755b5db5607dc3a7aa955bcaa9e38a2a524974928cf6e39ed2e4917555a5b55d6cf8cc632aa7a556d76d53a7a9d60c81c7dd60c81f72f861767b5d8a25d24b59248e288eaa78d831db678cc6119e7be18633db8d831d8a2767b5d6cf4679ef9e73aa9e9492ca7a9d3db8db3e36cf 18 (i%128)
def g79A (q : Nat) : Vec :=
  let t := g79AN q
  ⟨(select t 6 0 : Int)-32,(select t 6 1 : Int)-32,(select t 6 2 : Int)-32⟩
def g79BN (i : Nat) : Nat :=
 select 0x9388a188787a89896887a97a88988973897a87a8b68a7dc889888987adc88a73c887a8a78788b687a86b978568b688a18a77383c88a781a77a86b87a8a78b69a78879a78788988a7778b6893897886b7a787a77a7688988a17a77788a781a76896886b5688b68a181a81a 12 (i%128)
def g79B (q : Nat) : Vec :=
  let t := g79BN q
  ⟨(select t 4 0 : Int)-8,(select t 4 1 : Int)-8,(select t 4 2 : Int)-8⟩
def g79 : Guard := ⟨g79S,g79T,g79L,g79P,g79A,g79B⟩
theorem close79_0 : Slice (guardTest w79 5 s79_5 false g79) 0 71 := verified (by decide +kernel)
theorem close79 : Slice (guardTest w79 5 s79_5 false g79) 0 71 := close79_0
end PowerEight.Fan.Lane.Weave.Num
