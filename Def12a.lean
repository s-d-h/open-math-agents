namespace PowerEight.Num12
def band (f : Nat → Nat) (n : Nat) : Nat := Nat.rec 0 (fun i b => b ||| f i) n

def block (n : Nat) := (1 <<< n) - (1:Nat)

def spread (x : Nat) (i : Nat) : Nat :=
  Nat.rec x (fun j q => q ||| (q <<< (16 <<< j))) i

def lo (a k : Nat) := band (fun j => 1 <<< (3*j^2+a*j)) k
def pair (a b c K : Nat) := band (fun k => lo a (k+1) <<< (2*k^2+b*k+c)) K

def roll (P J i : Nat) : Nat := Nat.rec P (fun j s => P ||| (s >>> (2*(J+j)+1))) i

def line100 (P mask J i : Nat) :=
  let m := block (2*(J+i)+1)
  ((roll P J i ||| (spread mask 12 >>> ((J+i)^2%16))) &&& m) == m

def test100 (P mask J R : Nat) : Bool :=
  Nat.rec true (fun i s => s && line100 P mask J (i+384)) R

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384
set_option Elab.async false
theorem row0_0 : test100 (pair 4 2 2 680) 64511 4616 1000=true := by decide +kernel
theorem row0_1 : test100 (pair 4 2 2 680) 64511 5616 1000=true := by decide +kernel
theorem row0_2 : test100 (pair 4 2 2 680) 64511 6616 1000=true := by decide +kernel
theorem row0_3 : test100 (pair 4 2 2 680) 64511 7616 1000=true := by decide +kernel
theorem row0_4 : test100 (pair 4 2 2 680) 64511 8616 1000=true := by decide +kernel
#print axioms row0_4
theorem row1_0 : test100 (pair 2 0 1 784) 64511 4616 1000=true := by decide +kernel
theorem row1_1 : test100 (pair 2 0 1 784) 64511 5616 1000=true := by decide +kernel
theorem row1_2 : test100 (pair 2 0 1 784) 64511 6616 1000=true := by decide +kernel
theorem row1_3 : test100 (pair 2 0 1 784) 64511 7616 1000=true := by decide +kernel
theorem row1_4 : test100 (pair 2 0 1 784) 64511 8616 1000=true := by decide +kernel
#print axioms row1_4
theorem row2_0 : test100 (pair 4 0 4 960) 64511 4616 1000=true := by decide +kernel
theorem row2_1 : test100 (pair 4 0 4 960) 64511 5616 1000=true := by decide +kernel
theorem row2_2 : test100 (pair 4 0 4 960) 64511 6616 1000=true := by decide +kernel
theorem row2_3 : test100 (pair 4 0 4 960) 64511 7616 1000=true := by decide +kernel
theorem row2_4 : test100 (pair 4 0 4 960) 64511 8616 1000=true := by decide +kernel
#print axioms row2_4
theorem row3_0 : test100 (pair 0 0 0 1216) 21845 4616 1000=true := by decide +kernel
theorem row3_1 : test100 (pair 0 0 0 1216) 21845 5616 1000=true := by decide +kernel
theorem row3_2 : test100 (pair 0 0 0 1216) 21845 6616 1000=true := by decide +kernel
theorem row3_3 : test100 (pair 0 0 0 1216) 21845 7616 1000=true := by decide +kernel
theorem row3_4 : test100 (pair 0 0 0 1216) 21845 8616 1000=true := by decide +kernel
#print axioms row3_4
end PowerEight.Num12
