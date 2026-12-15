import Slice
namespace PowerEight.Fan.Lane.Weave.Num

def moves : Nat → List Nat
  | 0 => [0, 5, 6]
  | 1 => [3]
  | 2 => [2]
  | 3 => [1]
  | 4 => [4]
  | 5 => [7]
  | 7 => [2]
  | 8 => [0, 5]
  | 10 => [0, 6]
  | 11 => [3]
  | 12 => [0]
  | 14 => [2]
  | 15 => [7]
  | 16 => [1]
  | 18 => [4]
  | 20 => [1]
  | 21 => [0]
  | 22 => [3]
  | _ => []

def miss (i : Nat) : Nat :=
 select (if i<128 then
 0xa21082108210821082108210a2108120812091209120a1200000912091209120a12091218200812081218200a12182008120b3108120812081209120000092109210821082100000a21082108210821000008210b21092109210a2100000a2109210a210921092109210d2108212801081200000812081208120912000008120812091209120a1200000912091209120a12091228010812081218200a1200000a120b131820081208120c120a1218200b120a150000091509150912091509120915091209130a120a150000091208120b120a9109131a2000000b12192009120a190b13380100001b2008131a2038010000000008120982098209180000 else
 0x182009120a120912091209121b200812091209120812081200000a120812081208120b3108121820091209121820000009210921092109210a210b210000092109210a210b2108210821082108210a21082108210a210000092109210921092108210b210a210921092109210921092109210921092109210a210a2100000821) 16 (i%128)

def one (c d j i : Nat) : Vec :=
  if i%16<8 then face c i else lin (face j i) (trit d)

set_option maxRecDepth 4096 in
theorem moves_ok : ∀ c : Fin 8, ∀ d : Fin 3, ∀ j : Fin 8,
    j.val ∈ moves (3*c.val+d.val) ∨
      contra (one c.val d.val j.val) 16 (miss ((3*c.val+d.val)*8+j.val))=true := by
  decide +kernel

def ending (F : Drum) : Nat → Nat → Nat → Nat
  | 0,j,_ => j
  | n+1,j,w => ending F n (F.next j (w/64%4)) (w/256)

def out (F : Drum) (j c : Nat) :=
  (List.range 3).flatMap fun d =>
    (moves (3*(c%8)+d)).flatMap fun i =>
      (moves (3*(c/8)+F.side j d)).map fun k => d+4*(i+8*k)

def extensions (F : Drum) (n j w : Nat) := out F (ending F n j w) (w/(256^n))

def prolong (n w e : Nat) := w+64*256^n*e

def check (F : Drum) (n : Nat) (s t : Shelf) (q j w e z : Nat) : Bool :=
  let a := prolong n w e
  let b := key (F.next j (a/64%4)) (a/256)
  let r := s.find b
  !(s.has b) || decide (s.rank q < s.rank r) ||
    ((s.rank q == s.rank r) && t.has (key j a)) ||
    clash F (n+1) j a z

def along (f : Nat → Nat → Bool) : List Nat → Nat → Bool
  | [],_ => true
  | e::l,z => f e (z%4294967296) && along f l (z/4294967296)

def test (F : Drum) (n : Nat) (s t : Shelf) (data : Nat → Nat) (q : Nat) : Bool :=
  let j := s.item q%256
  let w := s.item q/256
  (j==255) || along (check F n s t q j w) (extensions F n j w) (data q)

end PowerEight.Fan.Lane.Weave.Num
