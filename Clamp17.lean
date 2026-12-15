import Paths17
import Guard
namespace PowerEight.Fan.Lane.Weave.Num
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
def g17S (i : Nat) : Nat :=
 select 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 16 (i%128)
def g17T (i : Nat) : Nat :=
 select 0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa 2 (i%128)
def g17P (i : Nat) : Nat :=
 select 0x7a69000010680000dc0de9dda6a96900376b3df76b300c8da401ddaa50a4cdf78d08e98c18f3a50401cc00636a93014072e9dda0506901f703768768cdc0 6 (i%128)
def g17L (_ : Nat) := 0
def g17AN (i : Nat) : Nat :=
 select 0x435eecfe3739dfdd81020c08106040824d9b381060c08106040830204181060c08106041827dce381060c08306041839eebf8106093a2e604083020c181060b18f1e04183020c181060bd5eee0408301fbc871614083070b9c6f614581060c083076b36665fdd62568c078fe04183020c174fdf937345ec28bb5cd18cfdfc38515ec58525ab5aa850cf2b470e3730e2c27aed7c08305ec5850e14581060eda2e5ec28519fbf56850c376be04182c689581060c08305d3f7e66ebf81060cfa255bb56b020c181020c08306041833e3c781060c3850a0418302041 21 (i%128)
def g17A (q : Nat) : Vec :=
  let t := g17AN q
  ⟨(select t 7 0 : Int)-64,(select t 7 1 : Int)-64,(select t 7 2 : Int)-64⟩
def g17BN (i : Nat) : Nat :=
 select 0x10925b0f41f084230846108c93084610846108c2118461084611837d0846108c2118420f8461072e108c2308460f742118423084610926108c1f0845d08c27e841d1846108c1c9841f08397083e118423083e105ba0e8c16e83e1074611756909ca1072e70f422e826508c211741d18461072def841f06ca104ca118416e846108c20f8420f846105b97484230842308c211845d0846117c21184211 15 (i%128)
def g17B (q : Nat) : Vec :=
  let t := g17BN q
  ⟨(select t 5 0 : Int)-16,(select t 5 1 : Int)-16,(select t 5 2 : Int)-16⟩
def g17 : Guard := ⟨g17S,g17T,g17L,g17P,g17A,g17B⟩
theorem close17_0 : Slice (guardTest w17 1 s17_1 false g17) 0 83 := verified (by decide +kernel)
theorem close17 : Slice (guardTest w17 1 s17_1 false g17) 0 83 := close17_0
end PowerEight.Fan.Lane.Weave.Num
