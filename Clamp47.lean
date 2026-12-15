import Paths47
import Guard
namespace PowerEight.Fan.Lane.Weave.Num
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
def g47S (i : Nat) : Nat :=
 select 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 16 (i%128)
def g47T (i : Nat) : Nat :=
 select 0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa 2 (i%128)
def g47P (i : Nat) : Nat :=
 select 0x360cd5fc70da3170d8978ad4480b6d9c722451b4d000db1000011a17c48a22a36022c5c440f17dbc0f15d106d7002221e823c203b43 6 (i%128)
def g47L (_ : Nat) := 0
def g47AN (i : Nat) : Nat :=
 select 0x1d962be79dd3dba556d19e782179d6cf46185db678217a955599f7ddb678e58a33db81e85755b8e185a7df99f7e07a181e8638a58217a085e5d55519e78208608218e58af86182086082182086085e5db5696d5a5b563b678e7b5d9625d56dd8a582085d8a5a556e07a181e86082174f6dd9ed8e295d6cf8db3dd9edbe18607a17618636cf82179d8618e7b5a7df8e1863b675db5695554618633dbbe79d7555 18 (i%128)
def g47A (q : Nat) : Vec :=
  let t := g47AN q
  ⟨(select t 6 0 : Int)-32,(select t 6 1 : Int)-32,(select t 6 2 : Int)-32⟩
def g47BN (i : Nat) : Nat :=
 select 0x8969688a187a76889881a89887a898dc887887a8968a187787a8988788788778778698988983c87688898898968988898898898988a78a78a787a8a789687a86988986987a8778778898a18a786981a81a8a789887789881a8988988a787889887a8a7dc88988a19683c8 12 (i%128)
def g47B (q : Nat) : Vec :=
  let t := g47BN q
  ⟨(select t 4 0 : Int)-8,(select t 4 1 : Int)-8,(select t 4 2 : Int)-8⟩
def g47 : Guard := ⟨g47S,g47T,g47L,g47P,g47A,g47B⟩
theorem close47_0 : Slice (guardTest w47 1 s47_1 false g47) 0 71 := verified (by decide +kernel)
theorem close47 : Slice (guardTest w47 1 s47_1 false g47) 0 71 := close47_0
end PowerEight.Fan.Lane.Weave.Num
