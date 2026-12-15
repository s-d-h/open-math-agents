import Paths61
import Guard
namespace PowerEight.Fan.Lane.Weave.Num
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
def g61S (i : Nat) : Nat :=
 select 0xffffffff0000ffffffff0000ffff0000ffffffffffffffff0000ffffffffffff0000ffff00000000ffff0000ffffffffffffffff0000ffff0000ffffffffffffffff0000ffffffffffff0000ffffffffffffffffffffffffffffffffffff0000ffffffffffff0000ffffffff0000ffffffffffff 16 (i%128)
def g61T (i : Nat) : Nat :=
 select 0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaa 2 (i%128)
def g61P (i : Nat) : Nat :=
 select 0x30006001e378189001e00000078d8000060180001a4067806f325890318c00120324c 5 (i%128)
def g61O (i : Nat) : Nat :=
 select 0x200502d0358b 4 (i%128)
def g61V (i : Nat) : Nat :=
 select 0x4000002000001000000000013c0000000000290000008000000000050000067000000800000400000000003100000000000000000020000000000008000004000002000001000000800000000001000001d0000000000024000002000001000000 25 (i%128)
def g61L (a : Nat) := g61V ((a+g61O (a%17))%31)
def g61AN (i : Nat) : Nat :=
 select 0x20821820860821820872aa72e4920821ca7aa082182086085e3aa9e085e8208729ea82178eaa78208607a18208608218208608218208607a1a524b2aa782085d60c82085d60ca5249d31882086082182084e9ea8217a08218d832085e3a7a8b92481e86331881e8633188217a08218d83359245d24a082174c6207a182085749281e875924 18 (i%128)
def g61A (q : Nat) : Vec :=
  let t := g61AN q
  ⟨(select t 6 0 : Int)-32,(select t 6 1 : Int)-32,(select t 6 2 : Int)-32⟩
def g61BN (i : Nat) : Nat :=
 select 0x88988988988986b7388898b688988989886b8988898b689886b88987788988988988988987756886b8899a78899a756897a8898898898b68988897a78988b673887777a87777a8988897a7938b6888997a877889b68877938 12 (i%128)
def g61B (q : Nat) : Vec :=
  let t := g61BN q
  ⟨(select t 4 0 : Int)-8,(select t 4 1 : Int)-8,(select t 4 2 : Int)-8⟩
def g61 : Guard := ⟨g61S,g61T,g61L,g61P,g61A,g61B⟩
theorem close61_0 : Slice (guardTest w61 3 s61_3 true g61) 0 59 := verified (by decide +kernel)
theorem close61 : Slice (guardTest w61 3 s61_3 true g61) 0 59 := close61_0
end PowerEight.Fan.Lane.Weave.Num
