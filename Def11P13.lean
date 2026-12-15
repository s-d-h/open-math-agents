import Def11Core
namespace PowerEight

namespace Fan.Sieve.P13
def R1 : Mat := ⟨⟨-12,-5,0⟩,⟨-5,12,0⟩,⟨0,0,-13⟩⟩
def R2 : Mat := ⟨⟨-12,4,-3⟩,⟨4,3,-12⟩,⟨-3,-12,-4⟩⟩
def R3 : Mat := ⟨⟨-12,4,3⟩,⟨4,3,12⟩,⟨3,12,-4⟩⟩
def R4 : Mat := ⟨⟨-5,-12,0⟩,⟨12,-5,0⟩,⟨0,0,13⟩⟩
def R5 : Mat := ⟨⟨-5,0,-12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩
def R6 : Mat := ⟨⟨-5,0,12⟩,⟨0,13,0⟩,⟨-12,0,-5⟩⟩
def R7 : Mat := ⟨⟨-3,4,-12⟩,⟨4,12,3⟩,⟨12,-3,-4⟩⟩
def R8 : Mat := ⟨⟨-3,4,12⟩,⟨4,12,-3⟩,⟨-12,3,-4⟩⟩
def R9 : Mat := ⟨⟨0,-5,-12⟩,⟨13,0,0⟩,⟨0,-12,5⟩⟩
def R10 : Mat := ⟨⟨0,-5,12⟩,⟨13,0,0⟩,⟨0,12,5⟩⟩
def R11 : Mat := ⟨⟨3,4,-12⟩,⟨4,-12,-3⟩,⟨-12,-3,-4⟩⟩
def R12 : Mat := ⟨⟨3,4,12⟩,⟨4,-12,3⟩,⟨12,3,-4⟩⟩
def R13 : Mat := ⟨⟨4,-3,-12⟩,⟨12,4,3⟩,⟨3,-12,4⟩⟩
def R14 : Mat := ⟨⟨4,-3,12⟩,⟨12,4,-3⟩,⟨-3,12,4⟩⟩
def keys : List Entry := [
⟨⟨5,-12,-36⟩,R1,R2,(fun i => if i.val=0 then 54 else if i.val=1 then 11 else 30),(fun i => if i.val=0 then 1 else if i.val=1 then 4 else 11)⟩,
⟨⟨-5,12,-36⟩,R1,R3,(fun i => if i.val=0 then 24 else if i.val=1 then 23 else 13),(fun i => if i.val=0 then 4 else if i.val=1 then 3 else 5)⟩,
⟨⟨0,0,1⟩,R1,R4,(fun i => if i.val=0 then 69 else if i.val=1 then 86 else 29),(fun i => if i.val=0 then 2 else if i.val=1 then 2 else 6)⟩,
⟨⟨60,-144,-25⟩,R1,R5,(fun i => if i.val=0 then 75 else if i.val=1 then 68 else 32),(fun i => if i.val=0 then 9 else if i.val=1 then 9 else 1)⟩,
⟨⟨-60,144,-25⟩,R1,R6,(fun i => if i.val=0 then 35 else if i.val=1 then 90 else 34),(fun i => if i.val=0 then 1 else if i.val=1 then 11 else 3)⟩,
⟨⟨20,-48,-21⟩,R1,R7,(fun i => if i.val=0 then 62 else if i.val=1 then 44 else 31),(fun i => if i.val=0 then 8 else if i.val=1 then 10 else 3)⟩,
⟨⟨-20,48,-21⟩,R1,R8,(fun i => if i.val=0 then 45 else if i.val=1 then 83 else 27),(fun i => if i.val=0 then 10 else if i.val=1 then 1 else 11)⟩,
⟨⟨5,-12,5⟩,R1,R9,(fun i => if i.val=0 then 87 else if i.val=1 then 74 else 28),(fun i => if i.val=0 then 3 else if i.val=1 then 10 else 3)⟩,
⟨⟨-5,12,5⟩,R1,R10,(fun i => if i.val=0 then 90 else if i.val=1 then 34 else 35),(fun i => if i.val=0 then 10 else if i.val=1 then 11 else 8)⟩,
⟨⟨20,-48,-11⟩,R1,R11,(fun i => if i.val=0 then 89 else if i.val=1 then 88 else 33),(fun i => if i.val=0 then 4 else if i.val=1 then 9 else 9)⟩,
⟨⟨-20,48,-11⟩,R1,R12,(fun i => if i.val=0 then 84 else if i.val=1 then 61 else 25),(fun i => if i.val=0 then 1 else if i.val=1 then 5 else 4)⟩,
⟨⟨15,-36,14⟩,R1,R13,(fun i => if i.val=0 then 12 else if i.val=1 then 79 else 26),(fun i => if i.val=0 then 10 else if i.val=1 then 7 else 1)⟩,
⟨⟨-15,36,14⟩,R1,R14,(fun i => if i.val=0 then 80 else if i.val=1 then 53 else 1),(fun i => if i.val=0 then 8 else if i.val=1 then 12 else 12)⟩,
⟨⟨1,3,0⟩,R2,R3,(fun i => if i.val=0 then 15 else if i.val=1 then 0 else 19),(fun i => if i.val=0 then 5 else if i.val=1 then 6 else 12)⟩,
⟨⟨-36,15,164⟩,R2,R4,(fun i => if i.val=0 then 47 else if i.val=1 then 9 else 70),(fun i => if i.val=0 then 9 else if i.val=1 then 12 else 7)⟩,
⟨⟨-48,-129,20⟩,R2,R5,(fun i => if i.val=0 then 48 else if i.val=1 then 5 else 77),(fun i => if i.val=0 then 8 else if i.val=1 then 2 else 12)⟩,
⟨⟨48,159,20⟩,R2,R6,(fun i => if i.val=0 then 26 else if i.val=1 then 12 else 79),(fun i => if i.val=0 then 10 else if i.val=1 then 9 else 5)⟩,
⟨⟨-4,-15,-4⟩,R2,R7,(fun i => if i.val=0 then 46 else if i.val=1 then 2 else 76),(fun i => if i.val=0 then 8 else if i.val=1 then 8 else 8)⟩,
⟨⟨20,51,-12⟩,R2,R8,(fun i => if i.val=0 then 36 else if i.val=1 then 8 else 57),(fun i => if i.val=0 then 10 else if i.val=1 then 3 else 2)⟩,
⟨⟨-21,-48,20⟩,R2,R9,(fun i => if i.val=0 then 51 else if i.val=1 then 6 else 64),(fun i => if i.val=0 then 1 else if i.val=1 then 3 else 8)⟩,
⟨⟨11,48,20⟩,R2,R10,(fun i => if i.val=0 then 53 else if i.val=1 then 1 else 80),(fun i => if i.val=0 then 2 else if i.val=1 then 2 else 10)⟩,
⟨⟨-12,-51,-20⟩,R2,R11,(fun i => if i.val=0 then 52 else if i.val=1 then 10 else 78),(fun i => if i.val=0 then 9 else if i.val=1 then 1 else 7)⟩,
⟨⟨4,9,-4⟩,R2,R12,(fun i => if i.val=0 then 50 else if i.val=1 then 4 else 40),(fun i => if i.val=0 then 4 else if i.val=1 then 9 else 4)⟩,
⟨⟨-57,-156,20⟩,R2,R13,(fun i => if i.val=0 then 3 else if i.val=1 then 7 else 49),(fun i => if i.val=0 then 9 else if i.val=1 then 6 else 9)⟩,
⟨⟨39,132,20⟩,R2,R14,(fun i => if i.val=0 then 49 else if i.val=1 then 3 else 7),(fun i => if i.val=0 then 3 else if i.val=1 then 3 else 2)⟩,
⟨⟨36,-15,164⟩,R3,R4,(fun i => if i.val=0 then 17 else if i.val=1 then 21 else 18),(fun i => if i.val=0 then 9 else if i.val=1 then 10 else 10)⟩,
⟨⟨-48,-159,20⟩,R3,R5,(fun i => if i.val=0 then 18 else if i.val=1 then 17 else 21),(fun i => if i.val=0 then 7 else if i.val=1 then 5 else 7)⟩,
⟨⟨48,129,20⟩,R3,R6,(fun i => if i.val=0 then 13 else if i.val=1 then 24 else 23),(fun i => if i.val=0 then 6 else if i.val=1 then 10 else 1)⟩,
⟨⟨-20,-51,-12⟩,R3,R7,(fun i => if i.val=0 then 16 else if i.val=1 then 14 else 20),(fun i => if i.val=0 then 5 else if i.val=1 then 10 else 1)⟩,
⟨⟨4,15,-4⟩,R3,R8,(fun i => if i.val=0 then 14 else if i.val=1 then 20 else 16),(fun i => if i.val=0 then 1 else if i.val=1 then 4 else 7)⟩,
⟨⟨-11,-48,20⟩,R3,R9,(fun i => if i.val=0 then 21 else if i.val=1 then 18 else 17),(fun i => if i.val=0 then 9 else if i.val=1 then 9 else 12)⟩,
⟨⟨21,48,20⟩,R3,R10,(fun i => if i.val=0 then 23 else if i.val=1 then 13 else 24),(fun i => if i.val=0 then 8 else if i.val=1 then 9 else 2)⟩,
⟨⟨-4,-9,-4⟩,R3,R11,(fun i => if i.val=0 then 22 else if i.val=1 then 22 else 22),(fun i => if i.val=0 then 3 else if i.val=1 then 3 else 3)⟩,
⟨⟨12,51,-20⟩,R3,R12,(fun i => if i.val=0 then 20 else if i.val=1 then 16 else 14),(fun i => if i.val=0 then 1 else if i.val=1 then 5 else 10)⟩,
⟨⟨-39,-132,20⟩,R3,R13,(fun i => if i.val=0 then 0 else if i.val=1 then 19 else 15),(fun i => if i.val=0 then 12 else if i.val=1 then 11 else 10)⟩,
⟨⟨57,156,20⟩,R3,R14,(fun i => if i.val=0 then 19 else if i.val=1 then 15 else 0),(fun i => if i.val=0 then 6 else if i.val=1 then 9 else 3)⟩,
⟨⟨12,-5,-5⟩,R4,R5,(fun i => if i.val=0 then 63 else if i.val=1 then 66 else 72),(fun i => if i.val=0 then 3 else if i.val=1 then 4 else 12)⟩,
⟨⟨-12,5,-5⟩,R4,R6,(fun i => if i.val=0 then 28 else if i.val=1 then 87 else 74),(fun i => if i.val=0 then 10 else if i.val=1 then 10 else 3)⟩,
⟨⟨36,-15,-14⟩,R4,R7,(fun i => if i.val=0 then 55 else if i.val=1 then 42 else 71),(fun i => if i.val=0 then 8 else if i.val=1 then 4 else 1)⟩,
⟨⟨-36,15,-14⟩,R4,R8,(fun i => if i.val=0 then 38 else if i.val=1 then 81 else 56),(fun i => if i.val=0 then 10 else if i.val=1 then 9 else 7)⟩,
⟨⟨144,-60,25⟩,R4,R9,(fun i => if i.val=0 then 66 else if i.val=1 then 72 else 63),(fun i => if i.val=0 then 7 else if i.val=1 then 8 else 2)⟩,
⟨⟨-144,60,25⟩,R4,R10,(fun i => if i.val=0 then 68 else if i.val=1 then 32 else 75),(fun i => if i.val=0 then 4 else if i.val=1 then 12 else 4)⟩,
⟨⟨36,-15,4⟩,R4,R11,(fun i => if i.val=0 then 67 else if i.val=1 then 85 else 73),(fun i => if i.val=0 then 6 else if i.val=1 then 8 else 11)⟩,
⟨⟨-36,15,4⟩,R4,R12,(fun i => if i.val=0 then 65 else if i.val=1 then 59 else 39),(fun i => if i.val=0 then 10 else if i.val=1 then 2 else 12)⟩,
⟨⟨48,-20,21⟩,R4,R13,(fun i => if i.val=0 then 5 else if i.val=1 then 77 else 48),(fun i => if i.val=0 then 10 else if i.val=1 then 8 else 1)⟩,
⟨⟨-48,20,21⟩,R4,R14,(fun i => if i.val=0 then 64 else if i.val=1 then 51 else 6),(fun i => if i.val=0 then 5 else if i.val=1 then 12 else 10)⟩,
⟨⟨0,1,0⟩,R5,R6,(fun i => if i.val=0 then 29 else if i.val=1 then 69 else 86),(fun i => if i.val=0 then 7 else if i.val=1 then 11 else 11)⟩,
⟨⟨12,-6,-5⟩,R5,R7,(fun i => if i.val=0 then 56 else if i.val=1 then 38 else 81),(fun i => if i.val=0 then 10 else if i.val=1 then 5 else 11)⟩,
⟨⟨12,24,-5⟩,R5,R8,(fun i => if i.val=0 then 39 else if i.val=1 then 65 else 59),(fun i => if i.val=0 then 6 else if i.val=1 then 5 else 1)⟩,
⟨⟨-12,-12,5⟩,R5,R9,(fun i => if i.val=0 then 72 else if i.val=1 then 63 else 66),(fun i => if i.val=0 then 5 else if i.val=1 then 11 else 6)⟩,
⟨⟨-12,12,5⟩,R5,R10,(fun i => if i.val=0 then 74 else if i.val=1 then 28 else 87),(fun i => if i.val=0 then 2 else if i.val=1 then 11 else 11)⟩,
⟨⟨12,-24,-5⟩,R5,R11,(fun i => if i.val=0 then 73 else if i.val=1 then 67 else 85),(fun i => if i.val=0 then 1 else if i.val=1 then 10 else 9)⟩,
⟨⟨12,6,-5⟩,R5,R12,(fun i => if i.val=0 then 71 else if i.val=1 then 55 else 42),(fun i => if i.val=0 then 6 else if i.val=1 then 9 else 11)⟩,
⟨⟨-12,-36,5⟩,R5,R13,(fun i => if i.val=0 then 6 else if i.val=1 then 64 else 51),(fun i => if i.val=0 then 6 else if i.val=1 then 3 else 2)⟩,
⟨⟨-12,4,5⟩,R5,R14,(fun i => if i.val=0 then 70 else if i.val=1 then 47 else 9),(fun i => if i.val=0 then 3 else if i.val=1 then 2 else 7)⟩,
⟨⟨-12,-24,-5⟩,R6,R7,(fun i => if i.val=0 then 27 else if i.val=1 then 45 else 83),(fun i => if i.val=0 then 6 else if i.val=1 then 9 else 10)⟩,
⟨⟨-12,6,-5⟩,R6,R8,(fun i => if i.val=0 then 25 else if i.val=1 then 84 else 61),(fun i => if i.val=0 then 1 else if i.val=1 then 10 else 11)⟩,
⟨⟨12,-12,5⟩,R6,R9,(fun i => if i.val=0 then 32 else if i.val=1 then 75 else 68),(fun i => if i.val=0 then 12 else if i.val=1 then 4 else 4)⟩,
⟨⟨12,12,5⟩,R6,R10,(fun i => if i.val=0 then 34 else if i.val=1 then 35 else 90),(fun i => if i.val=0 then 3 else if i.val=1 then 1 else 11)⟩,
⟨⟨-12,-6,-5⟩,R6,R11,(fun i => if i.val=0 then 33 else if i.val=1 then 89 else 88),(fun i => if i.val=0 then 1 else if i.val=1 then 12 else 1)⟩,
⟨⟨-12,24,-5⟩,R6,R12,(fun i => if i.val=0 then 31 else if i.val=1 then 62 else 44),(fun i => if i.val=0 then 9 else if i.val=1 then 11 else 4)⟩,
⟨⟨12,-4,5⟩,R6,R13,(fun i => if i.val=0 then 1 else if i.val=1 then 80 else 53),(fun i => if i.val=0 then 9 else if i.val=1 then 6 else 9)⟩,
⟨⟨12,36,5⟩,R6,R14,(fun i => if i.val=0 then 30 else if i.val=1 then 54 else 11),(fun i => if i.val=0 then 11 else if i.val=1 then 1 else 4)⟩,
⟨⟨4,3,0⟩,R7,R8,(fun i => if i.val=0 then 37 else if i.val=1 then 41 else 58),(fun i => if i.val=0 then 10 else if i.val=1 then 2 else 11)⟩,
⟨⟨-36,-12,5⟩,R7,R9,(fun i => if i.val=0 then 59 else if i.val=1 then 39 else 65),(fun i => if i.val=0 then 8 else if i.val=1 then 9 else 1)⟩,
⟨⟨-4,12,5⟩,R7,R10,(fun i => if i.val=0 then 61 else if i.val=1 then 25 else 84),(fun i => if i.val=0 then 3 else if i.val=1 then 5 else 11)⟩,
⟨⟨0,-3,-1⟩,R7,R11,(fun i => if i.val=0 then 60 else if i.val=1 then 43 else 82),(fun i => if i.val=0 then 9 else if i.val=1 then 2 else 6)⟩,
⟨⟨4,0,-1⟩,R7,R12,(fun i => if i.val=0 then 58 else if i.val=1 then 37 else 41),(fun i => if i.val=0 then 7 else if i.val=1 then 4 else 6)⟩,
⟨⟨-12,-12,-1⟩,R7,R13,(fun i => if i.val=0 then 4 else if i.val=1 then 40 else 50),(fun i => if i.val=0 then 1 else if i.val=1 then 12 else 12)⟩,
⟨⟨12,-12,-7⟩,R7,R14,(fun i => if i.val=0 then 57 else if i.val=1 then 36 else 8),(fun i => if i.val=0 then 11 else if i.val=1 then 3 else 10)⟩,
⟨⟨4,-12,5⟩,R8,R9,(fun i => if i.val=0 then 42 else if i.val=1 then 71 else 55),(fun i => if i.val=0 then 10 else if i.val=1 then 9 else 7)⟩,
⟨⟨36,12,5⟩,R8,R10,(fun i => if i.val=0 then 44 else if i.val=1 then 31 else 62),(fun i => if i.val=0 then 7 else if i.val=1 then 6 else 3)⟩,
⟨⟨-4,0,-1⟩,R8,R11,(fun i => if i.val=0 then 43 else if i.val=1 then 82 else 60),(fun i => if i.val=0 then 8 else if i.val=1 then 11 else 10)⟩,
⟨⟨0,3,-1⟩,R8,R12,(fun i => if i.val=0 then 41 else if i.val=1 then 58 else 37),(fun i => if i.val=0 then 5 else if i.val=1 then 8 else 12)⟩,
⟨⟨-12,12,-7⟩,R8,R13,(fun i => if i.val=0 then 2 else if i.val=1 then 76 else 46),(fun i => if i.val=0 then 11 else if i.val=1 then 11 else 11)⟩,
⟨⟨12,12,-1⟩,R8,R14,(fun i => if i.val=0 then 40 else if i.val=1 then 50 else 4),(fun i => if i.val=0 then 12 else if i.val=1 then 12 else 1)⟩,
⟨⟨-1,0,0⟩,R9,R10,(fun i => if i.val=0 then 86 else if i.val=1 then 29 else 69),(fun i => if i.val=0 then 11 else if i.val=1 then 7 else 11)⟩,
⟨⟨36,-12,5⟩,R9,R11,(fun i => if i.val=0 then 85 else if i.val=1 then 73 else 67),(fun i => if i.val=0 then 7 else if i.val=1 then 8 else 2)⟩,
⟨⟨-4,-12,5⟩,R9,R12,(fun i => if i.val=0 then 81 else if i.val=1 then 56 else 38),(fun i => if i.val=0 then 10 else if i.val=1 then 2 else 1)⟩,
⟨⟨6,-12,5⟩,R9,R13,(fun i => if i.val=0 then 9 else if i.val=1 then 70 else 47),(fun i => if i.val=0 then 9 else if i.val=1 then 2 else 10)⟩,
⟨⟨-24,-12,5⟩,R9,R14,(fun i => if i.val=0 then 77 else if i.val=1 then 48 else 5),(fun i => if i.val=0 then 2 else if i.val=1 then 10 else 9)⟩,
⟨⟨4,12,5⟩,R10,R11,(fun i => if i.val=0 then 88 else if i.val=1 then 33 else 89),(fun i => if i.val=0 then 5 else if i.val=1 then 5 else 8)⟩,
⟨⟨-36,12,5⟩,R10,R12,(fun i => if i.val=0 then 83 else if i.val=1 then 27 else 45),(fun i => if i.val=0 then 11 else if i.val=1 then 4 else 6)⟩,
⟨⟨24,12,5⟩,R10,R13,(fun i => if i.val=0 then 11 else if i.val=1 then 30 else 54),(fun i => if i.val=0 then 6 else if i.val=1 then 10 else 8)⟩,
⟨⟨-6,12,5⟩,R10,R14,(fun i => if i.val=0 then 79 else if i.val=1 then 26 else 12),(fun i => if i.val=0 then 10 else if i.val=1 then 7 else 5)⟩,
⟨⟨4,-3,0⟩,R11,R12,(fun i => if i.val=0 then 82 else if i.val=1 then 60 else 43),(fun i => if i.val=0 then 8 else if i.val=1 then 12 else 7)⟩,
⟨⟨-84,-12,-25⟩,R11,R13,(fun i => if i.val=0 then 10 else if i.val=1 then 78 else 52),(fun i => if i.val=0 then 12 else if i.val=1 then 6 else 4)⟩,
⟨⟨12,-84,-25⟩,R11,R14,(fun i => if i.val=0 then 78 else if i.val=1 then 52 else 10),(fun i => if i.val=0 then 7 else if i.val=1 then 9 else 1)⟩,
⟨⟨-12,84,-25⟩,R12,R13,(fun i => if i.val=0 then 8 else if i.val=1 then 57 else 36),(fun i => if i.val=0 then 3 else if i.val=1 then 2 else 10)⟩,
⟨⟨84,12,-25⟩,R12,R14,(fun i => if i.val=0 then 76 else if i.val=1 then 46 else 2),(fun i => if i.val=0 then 11 else if i.val=1 then 11 else 11)⟩,
⟨⟨-3,-4,0⟩,R13,R14,(fun i => if i.val=0 then 7 else if i.val=1 then 49 else 3),(fun i => if i.val=0 then 3 else if i.val=1 then 11 else 11)⟩]
def atlas : Atlas := ⟨13,91,fun q => keys.getD q ⟨⟨5,-12,-36⟩,R1,R2,(fun i => if i.val=0 then 54 else if i.val=1 then 11 else 30),(fun i => if i.val=0 then 1 else if i.val=1 then 4 else 11)⟩⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem verified : Sound atlas := by
  refine ⟨by decide,by decide,?_⟩
  decide +kernel
def word : ℕ := 0x961000000000000062c02ac04210741000000000000088c000000000acb0287000006010000000006ec000003c60b2200000000000009ca0000000006ac0000000007c1000000000a23000001ac000000000000000006cc0a4409a907a1000000000000000007e3052105a3054904e40481032901c404ac04c90564058a050c00000b0c00000000026505e100000000070c03e8000000000ae10000022a000000000a67068100000000076c0a060000000003a3000000e5002800c2012b0068018701660085014200ab00050108000000000000000000000343080408e9020a00000000000000000aa30000082a0000000001e300000000036a0000000008c300000b490000024b09e20000066100000000078c00000a8b038200000000040a000000000000064c094c08a1072100000000000002c300000000000008630465000000000000000002e8090a00000000098100000227076b00000a0c000000000a610000068203a600000000042209620742000000000000000000000000062b088b02ab0000016c00ea008a0023014400c400a90129000a00630103018100000000000006eb0ac90000028103cc00000b24060200000000000008e5000002070000000000000000000000000346000008080aa60000000007c209c700000000000000000a2606ab0000000001ab0000000003670827000000000000000008c601e6000000000b4509a5000007a200000000000000000000000006cb00000a4807e600000000078b0249000009e40a8900000384066200000000000001c8052204ab05a604c50545056804e805870482050b0325000008a204070722000000000000000000000000064b02c6094b000000000b0b070b000003e300000000026a000005e20ae200000000000000000000000002e308660907046a000000000000000009820000034900000000080c0000000008e100000000020400000aa904c104830523056c032105a9058401cc0541050a04aa04ec00000000062a0963000002aa0000000004230000088a074300000000000001e9000000000000082408c9000000000000036400000b4103eb05e30b0a0000000000000000000000000ae3070a0262000000000603000003c500000ac70b2600000288000006ea000000000000066300000a87000002470386000009e60000078a000000000a050683022400000000000000000000000003a9076a0a680000000006aa00000000000009c40a2900000000000007c3000001aa0000064a04040000094a0000000008a3000002c90723000000000146006b00e200a70188002b0002016500c6010b008201270000000006ca000000000a4c0000000009a10000000007a3000007e902eb000000000904000000000000000008690000000004620983000000000000000008cc036101ec082100000000000000000b4a000000000a620221000007690684000003ac0a0b000000000000000009aa00000000000007a406c90000000000000a43000007ec000004240000096400000744062900000889000002a9000000000a85000000000000038807890664024500000000000009e8000000a5016b012500e7000700870066002601060148018200c80000056301c304e30524058104a9048405ac050904ca032a054a000003cb0000000000000b2806e906040ac500000000000002820000000008a400000401000007240649000002cc0000094900000000000008ea0000000000000201034c000000000000080300000aac0000000002670b090000070905e400000ae403e600000000000000000000000000000a2c07c406a909c1000000000000000001a909010000046700000000000000000000000002e60000086c0984008c00ca000c018900ec014a012301010164002100a30061000007c500000a2200000000000000000000000009cb000006a801a8078809ea038a00000000000000000000000002430a830665000007080000000000000b0803e1026c0ae500000000000005e5000007450000000002a8096500000000088804250000000006280000020b000000000807000000000000000008e60000000003420aa207a5000000000a47000000000000000009a60000000006c807e20725000000000948040b0000000002c208a500000000064800000768000000000000022b0a040a6903a20000000000000685000006e802890b2a0000000000000000000000000ac303c406050000036b000008c2000000000000000000000000082b000001e20b4604a80546058b0326052504c604e7050801c705a20567048500000000086200000000000002e1046c000000000000090b00000985038c00000000066609ec000000000a81078700000000024100000000000008e2034500000000000000000208080b000000000aa500000a0a000006860000022803a50000076700000a6300000000058804c201cb0486054205260507056b04a7032204eb05a500000a250000000006a7000000000000000007c60000000009c801a700000000042606270000096608870000074602a70000000000000000000008a606470000040802c500000726094700000000000008c50000000001e5000000000000000003680000000008280b420004014c016a006900cc00e4010900a100840183012100290000000003e9000005e600000b070ae60000070700000264000000000000000009a206c7000000000000000007a60a4b0000000007e50b2c00000000060602830000000003ca06e7000000000ac10000000002e9000000000865000000000908000000000464000009860acc0000000006e603c300000000028a0607000000000b210000000000000a4207a7000000000000000006c609ab0000000007e8000002690000070600000ae70b06000005e7000003e4000000000024012c018a008900ac010400e900c1006401630141000900000825000000000365000000000000000001e80000000008c80b4b0000000009460727000002c804050000064608a70000000000000000000002a6074700000886096700000626042700000000000009c50000000007c7000000000000000006a6000000000a2801a605a804e2032b04a6056205060527054b048701c204cb0585000000000a6a00000766000003a802250000068700000a030000000000000000080202050000000000000000034808eb000000000aa8024c0000000007860a8c0000000009e106670000000003810000000004690000000009050000000008680000000002e4000009870488056605ab01c6050504e604c7052803270582054704a5000001eb0000082200000000000000000000000008cb000003620b47060803c90aca0000000000000000000000000b23028406e50000068800000000000003ab0a640a0902220000000000000765000006450000000008a802cb0000000004020945000000000728000006c50000000009a700000000000000000a460000000007a807eb034b0000000008e7000000000000000008060000000002020aab0625000000000428088500000000096802a5000000000748000005e80000000000000ae8026103ec0b050000000000000705000006680a8a024a000000000000000000000000038309e30785000006a5000009c20000000000000000000000000a2b000007c801a5006c00aa002c0169010c012a014300e10184000100c30081000000000902000000000000046102ec000000000000086b00000988000000000000000009cc06a407c90a21000000000000000001a40000000003e70ae9000005e9070400000b0402660000000000000000080a0000000000000341020c00000000000008e300000aa100000944000002c10000064407290000040c000008a900000000028b0000000000000ac8060906e40b2500000000000003c200000543032304c3050405a1048904a4058c052904ea01ca056a000000c5018b01450107002700670086000600e60128016200a8000009e500000000000002480669078403850000000000000a880000000002a40000088400000624074900000969000004290000000000000a4a00000000000006c407a900000000000009a3000007e1000000000a0203a10000068907640000022c0a6b0000000000000000000000000000082c01e1036c08c100000000000000000b430861000002e700000000000000000000000004660000090c0989000007aa0000000009ac000000000a410000000006c3000007e40126008b010200c70168000b0022018500a600eb0062014700000000072a02c4000008aa00000000094300000409064300000000000007ca0000000000000a2409c900000000000006a3000001a30a65076303a40000000000000000000000000229068a0a08000000000783000009e700000387024600000a860000066a00000000000006e30000028500000b270ac6000003c80000060a00000000026b07030aea0000000000000000000000000b0305ea03e200000000036900000000000008c4082900000000000001e400000b4c0000074a08830000042a0000000002a30000096a06230000000004e104a30503054c01c1058905a4032c0561052a048a04cc0000000002090000000008ec00000000080100000000034400000aa4046b000000000864000000000000000009090000000002e2098a00000aeb05eb000002630000000003ea000007020b0200000000094202c70642000000000000000000000000072b040608ab000003280502048b058604e50565054804c805a704a2052b01c5000000000000066b038900000a8409e90000024407820000000000000a45000006c200000000000000000000000007ab000009a807e70000000001e708c7000000000000000008260366000000000b480000000006a20a27000000000000000009c607cb0000000001a20805000003470000000000000000000000000206000008e80aa700000000060b0b29000003c1028c00000ac406e2000000000000018c010a006a0003012400a400c90149002a008300e30161000002a208820622000000000000000000000000074b096b042b0000000003a7068b00000a6c000000000a0100000762022600000000000000000000000004630906086702ea0000000000000000098b02ca000000000000072c08ac09410641000000000000040300000000038b0a820000078100000000066c000009eb024200000000000008ca0000000003630000000001ea00000000082300000b440000000000000000020308e40809034a00000000000000000aaa0105000800a2014b0088016701860065012200cb002500e8000003aa000000000a07076100000000068c0a6600000000022300000aec0000000003e507010000000005ec0268000000000b01000005010583056904c404a101c90324048c04e9054405aa052c0000000000000000000007ac09a40a4906c1000000000000000007ea00000a2a0000000007cc0000000006a10000000009c3000001a100000b2b03c7000006e100000000060c000002860ac2000000000881000000000000074c042c02a10621000000000000096c000000000000090302e500000000000000000468086a00000000098c00000000044709240000000000000000084903060000000005cc000000000000000008450441030c0928000000000000000005cb08410000000003050000000000000000044800000000092c05ca030b00000923000000000000000000000000084a0000044205c900000449000000000000084609270000000000000304000005c80000084200000000044300000000030a00000000092b000005c70000092200000000030300000000044a00000000084b000005c600000309000000000000092608470000000000000444000005c5044b00000843000000000000000000000000092a0000030205c409210000000004450000000000000000030800000000084c05c3000000000000000009250301044c0848000000000000000005c200000000030708440000000000000000092904460000000005c1004c004b004a0049004800470046004500440043004200410000
end Fan.Sieve.P13


namespace Fan.Sieve.P13

def Split (m : ℤ) := m%13=1 ∨ m%13=3 ∨ m%13=4 ∨ m%13=9 ∨ m%13=10 ∨ m%13=12

instance (m : ℤ) : Decidable (Split m) := by unfold Split;infer_instance

def code (x y z : ℕ) := (word >>> (16*((x*13+y)*13+z))) % 65536

def tagged (x y z : ℕ) :=
  let i := code x y z
  let w : Vec := ⟨x,y,z⟩
  Split (N w) →
    i/32 < atlas.size ∧ Dvd 13 (sub w (sm (i%32:ℕ) (atlas.key (i/32)).dir))

instance (x y z : ℕ) : Decidable (tagged x y z) := by
  unfold tagged
  dsimp only
  infer_instance

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem tags : ∀ x y z : Fin 13, tagged x.val y.val z.val := by decide +kernel

theorem initial {v : Vec} {m t : ℤ} (sp : Split m) (f : Fr m t v) :
    ∃ q : ℕ, At atlas q v := by
  let r (a : ℤ) : Fin 13 := ⟨(a%13).toNat,by omega⟩
  let w : Vec := ⟨(r v.x).val,(r v.y).val,(r v.z).val⟩
  have modr (a : ℤ) : ((r a).val:ℤ)=a%13 := by unfold r;dsimp;omega
  have hr : N w%13=m%13 := by
    have h : N v=m := by rw [← f.norm];simp only [N,dot];ring
    rw [← h]
    simp only [w,N,dot,modr]
    simp only [Int.add_emod,Int.mul_emod,Int.emod_emod]
  have hs : Split (N w) := by unfold Split;rw [hr];exact sp
  have H := tags (r v.x) (r v.y) (r v.z) hs
  refine ⟨_,H.1,?_⟩
  have g : Along 13 v w := by
    refine ⟨1,?_⟩
    simp only [Dvd,sub,sm,one_mul,w,modr]
    omega
  exact g.trans ⟨_,H.2⟩
end Fan.Sieve.P13

namespace Fan.Sieve.P13
def cv0 : Cover := ⟨(.split 0 (.stop 0 65 578 260) (.split 2 (.split 1 (.stop 704 641 322 10756) (.stop 0 450 323 0)) (.stop 64 705 12422 9095))),
(.split 4 (.stop 0 1093 70 0) (.stop 192 1666 1923 43209)),
(.split 4 (.stop 0 1089 66 0) (.stop 192 1666 1923 43205)),
(.split 4 (.stop 0 1089 66 0) (.stop 192 1666 1923 43205)),
(.split 9 (.stop 0 2241 1282 387) (.stop 2688 641 450 43205)),
(.split 0 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373)),
(.split 1 (.split 2 (.split 4 (.stop 0 65 66 0) (.stop 64 577 259 10759)) (.stop 1856 2305 49860 59013)) (.stop 640 321 25730 7427)),
(.split 1 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373))⟩
set_option maxHeartbeats 1200000 in
theorem ban0 : Removed atlas 0 3 3 := removed (C:=cv0) (by decide +kernel)
def cv1 : Cover := ⟨(.split 0 (.stop 0 65 578 260) (.split 2 (.split 1 (.stop 704 641 322 10756) (.stop 0 450 323 0)) (.stop 64 705 12422 9095))),
(.split 4 (.stop 0 1093 70 0) (.stop 192 1666 1923 43209)),
(.split 4 (.stop 0 1089 66 0) (.stop 192 1666 1923 43205)),
(.split 4 (.stop 0 1089 66 0) (.stop 192 1666 1923 43205)),
(.split 0 (.split 3 (.split 4 (.stop 0 65 66 0) (.stop 576 65 258 10759)) (.stop 1856 2305 49860 59013)) (.stop 640 321 25730 7427)),
(.split 0 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373)),
(.split 9 (.stop 0 2241 1282 387) (.stop 128 3201 450 43205)),
(.split 1 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373))⟩
set_option maxHeartbeats 1200000 in
theorem ban1 : Removed atlas 1 3 3 := removed (C:=cv1) (by decide +kernel)
def cv2 : Cover := ⟨(.split 0 (.stop 0 65 578 260) (.split 5 (.stop 1152 193 4739 17605) (.stop 2560 385 2562 387))),
(.split 4 (.stop 0 1093 70 0) (.stop 192 1666 1923 43209)),
(.split 4 (.stop 0 1089 66 0) (.stop 192 1666 1923 43205)),
(.split 4 (.stop 0 1089 66 0) (.stop 192 1666 1923 43205)),
(.split 6 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373)),
(.split 0 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373)),
(.split 5 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373)),
(.split 1 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373))⟩
set_option maxHeartbeats 1200000 in
theorem ban2 : Removed atlas 2 3 3 := removed (C:=cv2) (by decide +kernel)
def cv3 : Cover := ⟨(.split 0 (.stop 0 65 578 260) (.split 2 (.split 1 (.stop 704 641 322 10756) (.stop 0 450 323 0)) (.stop 64 705 12422 9095))),
(.split 4 (.stop 0 1093 70 0) (.stop 192 1666 1923 43209)),
(.split 4 (.stop 0 1089 66 0) (.stop 192 1666 1923 43205)),
(.split 4 (.stop 0 1089 66 0) (.stop 192 1666 1923 43205)),
(.split 0 (.split 6 (.stop 0 322 1219 0) (.stop 192 1153 2434 5764)) (.stop 640 321 25730 7427)),
(.split 0 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373)),
(.split 5 (.stop 0 3393 1218 0) (.stop 832 257 16579 7428)),
(.split 1 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373))⟩
set_option maxHeartbeats 1200000 in
theorem ban3 : Removed atlas 3 3 3 := removed (C:=cv3) (by decide +kernel)
def cv4 : Cover := ⟨(.split 0 (.stop 0 65 578 260) (.split 2 (.split 1 (.stop 704 641 322 10756) (.stop 0 450 323 0)) (.stop 64 705 12422 9095))),
(.split 4 (.stop 0 1093 70 0) (.stop 192 1666 1923 43209)),
(.split 4 (.stop 0 1089 66 0) (.stop 192 1666 1923 43205)),
(.split 4 (.stop 0 1089 66 0) (.stop 192 1666 1923 43205)),
(.split 5 (.stop 0 3905 3010 0) (.stop 256 1 1602 3268)),
(.split 0 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373)),
(.split 1 (.split 5 (.stop 0 322 1219 0) (.stop 192 1153 2434 5764)) (.stop 640 321 25730 7427)),
(.split 1 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373))⟩
set_option maxHeartbeats 1200000 in
theorem ban4 : Removed atlas 4 3 3 := removed (C:=cv4) (by decide +kernel)
def cv5 : Cover := ⟨(.split 0 (.stop 0 65 578 260) (.split 9 (.stop 576 65 10373 1286) (.stop 22016 25857 5826 43204))),
(.split 4 (.stop 0 1093 70 0) (.stop 192 1666 1923 43209)),
(.split 4 (.stop 0 1089 66 0) (.stop 192 1666 1923 43205)),
(.split 4 (.stop 0 1089 66 0) (.stop 192 1666 1923 43205)),
(.split 0 (.split 3 (.split 4 (.stop 0 65 66 0) (.stop 576 65 258 10759)) (.stop 1856 2305 49860 59013)) (.stop 640 321 25730 7427)),
(.split 0 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373)),
(.split 5 (.stop 0 1153 258 4) (.stop 704 257 12419 3268)),
(.split 1 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373))⟩
set_option maxHeartbeats 1200000 in
theorem ban5 : Removed atlas 5 3 3 := removed (C:=cv5) (by decide +kernel)
def cv6 : Cover := ⟨(.split 0 (.stop 0 65 578 260) (.split 2 (.split 1 (.stop 704 641 322 10756) (.stop 0 450 323 0)) (.stop 64 705 12422 9095))),
(.split 4 (.stop 0 1093 70 0) (.stop 192 1666 1923 43209)),
(.split 4 (.stop 0 1089 66 0) (.stop 192 1666 1923 43205)),
(.split 4 (.stop 0 1089 66 0) (.stop 192 1666 1923 43205)),
(.split 5 (.stop 0 129 514 388) (.stop 2240 1153 7427 36548)),
(.split 0 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373)),
(.split 1 (.split 2 (.split 4 (.stop 0 65 66 0) (.stop 64 577 259 10759)) (.stop 1856 2305 49860 59013)) (.stop 640 321 25730 7427)),
(.split 1 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373))⟩
set_option maxHeartbeats 1200000 in
theorem ban6 : Removed atlas 6 3 3 := removed (C:=cv6) (by decide +kernel)
def cv7 : Cover := ⟨(.split 0 (.stop 0 65 578 260) (.split 2 (.split 1 (.stop 704 641 322 10756) (.stop 0 450 323 0)) (.stop 64 705 12422 9095))),
(.split 4 (.stop 0 1093 70 0) (.stop 192 1666 1923 43209)),
(.split 4 (.stop 0 1089 66 0) (.stop 192 1666 1923 43205)),
(.split 4 (.stop 0 1089 66 0) (.stop 192 1666 1923 43205)),
(.split 7 (.stop 0 1281 962 707) (.stop 256 1793 4930 26563)),
(.split 0 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373)),
(.split 6 (.stop 0 321 130 388) (.stop 5120 2561 114755 98116)),
(.split 1 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373))⟩
set_option maxHeartbeats 1200000 in
theorem ban7 : Removed atlas 7 3 3 := removed (C:=cv7) (by decide +kernel)
def cv8 : Cover := ⟨(.split 0 (.stop 0 65 578 260) (.split 9 (.stop 11584 8193 1794 74819) (.stop 128 3905 86472 128))),
(.split 4 (.stop 0 1093 70 0) (.stop 192 1666 1923 43209)),
(.split 4 (.stop 0 1089 66 0) (.stop 192 1666 1923 43205)),
(.split 4 (.stop 0 1089 66 0) (.stop 192 1666 1923 43205)),
(.split 5 (.stop 0 321 130 388) (.stop 5120 2561 114755 98116)),
(.split 0 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373)),
(.split 8 (.stop 0 1281 962 707) (.stop 256 1793 4930 26563)),
(.split 1 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373))⟩
set_option maxHeartbeats 1200000 in
theorem ban8 : Removed atlas 8 3 3 := removed (C:=cv8) (by decide +kernel)
def cv9 : Cover := ⟨(.split 0 (.stop 0 65 578 260) (.split 5 (.stop 58176 36353 17154 14915) (.stop 0 3073 4932 61510))),
(.split 4 (.stop 0 1093 70 0) (.stop 192 1666 1923 43209)),
(.split 4 (.stop 0 1089 66 0) (.stop 192 1666 1923 43205)),
(.split 4 (.stop 0 1089 66 0) (.stop 192 1666 1923 43205)),
(.split 8 (.stop 0 193 130 515) (.stop 832 257 29058 27395)),
(.split 0 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373)),
(.split 5 (.stop 0 2305 1410 4) (.stop 1 2627 2500 1)),
(.split 1 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373))⟩
set_option maxHeartbeats 1200000 in
theorem ban9 : Removed atlas 9 3 3 := removed (C:=cv9) (by decide +kernel)
def cv10 : Cover := ⟨(.split 0 (.stop 0 65 578 260) (.split 9 (.stop 29056 20289 450 92291) (.stop 512 385 1859 43208))),
(.split 4 (.stop 0 1093 70 0) (.stop 192 1666 1923 43209)),
(.split 4 (.stop 0 1089 66 0) (.stop 192 1666 1923 43205)),
(.split 4 (.stop 0 1089 66 0) (.stop 192 1666 1923 43205)),
(.split 6 (.stop 0 2305 1410 4) (.stop 1 2627 2500 1)),
(.split 0 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373)),
(.split 7 (.stop 0 193 130 515) (.stop 832 257 29058 27395)),
(.split 1 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373))⟩
set_option maxHeartbeats 1200000 in
theorem ban10 : Removed atlas 10 3 3 := removed (C:=cv10) (by decide +kernel)
def cv11 : Cover := ⟨(.split 0 (.stop 0 65 578 260) (.split 2 (.split 1 (.stop 704 641 322 10756) (.stop 0 450 323 0)) (.stop 64 705 12422 9095))),
(.split 4 (.stop 0 1093 70 0) (.stop 192 1666 1923 43209)),
(.split 4 (.stop 0 1089 66 0) (.stop 192 1666 1923 43205)),
(.split 4 (.stop 0 1089 66 0) (.stop 192 1666 1923 43205)),
(.split 5 (.stop 0 385 898 899) (.stop 0 641 1602 8261)),
(.split 0 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373)),
(.split 9 (.stop 0 1090 67 0) (.stop 256 1665 1090 43204)),
(.split 1 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373))⟩
set_option maxHeartbeats 1200000 in
theorem ban11 : Removed atlas 11 3 3 := removed (C:=cv11) (by decide +kernel)
def cv12 : Cover := ⟨(.split 0 (.stop 0 65 578 260) (.split 2 (.split 1 (.stop 704 641 322 10756) (.stop 0 450 323 0)) (.stop 64 705 12422 9095))),
(.split 4 (.stop 0 1093 70 0) (.stop 192 1666 1923 43209)),
(.split 4 (.stop 0 1089 66 0) (.stop 192 1666 1923 43205)),
(.split 4 (.stop 0 1089 66 0) (.stop 192 1666 1923 43205)),
(.split 9 (.stop 0 1090 67 0) (.stop 512 1409 1090 43204)),
(.split 0 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373)),
(.split 6 (.stop 0 385 898 899) (.stop 0 641 1602 8261)),
(.split 1 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373))⟩
set_option maxHeartbeats 1200000 in
theorem ban12 : Removed atlas 12 3 3 := removed (C:=cv12) (by decide +kernel)
def cv13 : Cover := ⟨(.split 2 (.split 1 (.split 4 (.stop 0 65 66 0) (.stop 1280 513 962 43207)) (.stop 256 1 1346 21574)) (.stop 0 3073 61506 4932)),
(.split 1 (.split 9 (.stop 1024 897 2 7685) (.stop 1216 1538 1795 43207)) (.stop 896 3905 9923 45702)),
(.split 8 (.stop 0 129 258 964) (.split 6 (.split 1 (.stop 0 965 70 0) (.stop 1536 4609 22338 12227)) (.stop 128 577 12420 6597))),
(.split 2 (.stop 0 129 258 964) (.split 0 (.split 3 (.stop 448 1857 21574 448) (.stop 0 450 323 0)) (.stop 128 577 12420 6597))),
(.split 4 (.stop 0 2241 1282 387) (.stop 2688 641 450 43205)),
(.split 1 (.stop 0 193 130 515) (.stop 832 257 29058 27395)),
(.split 9 (.stop 0 2241 1282 387) (.stop 128 3201 450 43205)),
(.split 1 (.stop 0 66 1091 0) (.stop 832 257 22402 24067))⟩
set_option maxHeartbeats 1200000 in
theorem ban13 : Removed atlas 13 3 3 := removed (C:=cv13) (by decide +kernel)
def cv14 : Cover := ⟨(.split 2 (.split 6 (.stop 64 1 515 2053) (.stop 36352 17153 58178 14917)) (.stop 0 3073 61506 4932)),
(.split 9 (.stop 0 69 1094 0) (.stop 192 1666 1923 43208)),
(.split 9 (.stop 0 65 1090 0) (.stop 192 1666 1923 43204)),
(.split 9 (.stop 0 65 1090 0) (.stop 192 1666 1923 43204)),
(.split 4 (.stop 0 2241 1282 387) (.stop 2688 641 450 43205)),
(.split 1 (.stop 0 193 130 515) (.stop 832 257 29058 27395)),
(.split 5 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373)),
(.split 1 (.stop 0 66 1091 0) (.stop 832 257 22402 24067))⟩
set_option maxHeartbeats 1200000 in
theorem ban14 : Removed atlas 14 3 3 := removed (C:=cv14) (by decide +kernel)
def cv15 : Cover := ⟨(.split 2 (.split 8 (.split 4 (.stop 8192 9921 7938 45699) (.stop 1280 513 962 43207)) (.stop 1280 13057 26562 580678)) (.stop 0 3073 61506 4932)),
(.split 1 (.split 5 (.stop 3200 1921 4930 31685) (.stop 5184 17025 4930 233733)) (.stop 896 3905 9923 45702)),
(.split 9 (.stop 0 129 2 708) (.stop 384 129 3267 43205)),
(.split 2 (.stop 0 129 258 964) (.split 6 (.stop 5760 3521 2 35716) (.stop 14144 2945 3267 152196))),
(.split 4 (.stop 0 2241 1282 387) (.stop 2688 641 450 43205)),
(.split 1 (.stop 0 193 130 515) (.stop 832 257 29058 27395)),
(.split 5 (.stop 0 3393 1218 0) (.stop 832 257 16579 7428)),
(.split 1 (.stop 0 66 1091 0) (.stop 832 257 22402 24067))⟩
set_option maxHeartbeats 1200000 in
theorem ban15 : Removed atlas 15 3 3 := removed (C:=cv15) (by decide +kernel)
def cv16 : Cover := ⟨(.split 24 (.split 7 (.split 9 (.stop 128 321 66 128) (.stop 1920 321 86470 1920)) (.stop 256 1793 34885 13254)) (.stop 896 961 2562 194629)),
(.split 14 (.stop 64 321 326 64) (.split 1 (.stop 704 3907 324 704) (.stop 896 3905 9927 45706))),
(.split 19 (.stop 0 2433 514 2819) (.split 5 (.split 1 (.stop 960 66 21575 960) (.stop 26880 60161 64834 12483)) (.stop 38336 11777 3268 385158))),
(.split 9 (.stop 0 129 2 708) (.stop 128 385 3266 43205)),
(.split 4 (.stop 0 2241 1282 387) (.stop 2688 641 450 43205)),
(.split 1 (.stop 0 193 130 515) (.stop 832 257 29058 27395)),
(.split 17 (.stop 0 3713 3586 4) (.stop 4352 1921 44866 154692)),
(.split 1 (.stop 0 66 1091 0) (.stop 832 257 22402 24067))⟩
set_option maxHeartbeats 1200000 in
theorem ban16 : Removed atlas 16 2 3 := removed (C:=cv16) (by decide +kernel)
def cv17 : Cover := ⟨(.split 2 (.split 8 (.split 4 (.stop 512 705 770 643) (.stop 1280 513 962 43207)) (.stop 4736 12929 13250 427590)) (.stop 0 3073 61506 4932)),
(.split 5 (.stop 0 1090 67 0) (.stop 0 4609 44866 18244)),
(.split 8 (.stop 128 769 1794 1283) (.stop 4352 641 58178 4932)),
(.split 2 (.stop 0 129 258 964) (.split 6 (.stop 2624 1281 258 22468) (.stop 14528 4865 2434 192964))),
(.split 4 (.stop 0 2241 1282 387) (.stop 2688 641 450 43205)),
(.split 1 (.stop 0 193 130 515) (.stop 832 257 29058 27395)),
(.split 5 (.stop 0 1153 258 4) (.stop 704 257 12419 3268)),
(.split 1 (.stop 0 66 1091 0) (.stop 832 257 22402 24067))⟩
set_option maxHeartbeats 1200000 in
theorem ban17 : Removed atlas 17 3 3 := removed (C:=cv17) (by decide +kernel)
def cv18 : Cover := ⟨(.split 2 (.split 9 (.stop 512 257 4418 2627) (.stop 1920 321 86472 1920)) (.stop 0 3073 61506 4932)),
(.split 1 (.split 7 (.stop 960 705 4610 1667) (.stop 0 1861 1734 0)) (.stop 896 3905 9923 45702)),
(.split 9 (.stop 0 1 130 707) (.stop 128 385 3266 43204)),
(.split 2 (.stop 0 129 258 964) (.split 5 (.stop 47360 28161 962 243715) (.stop 18752 4865 3267 247045))),
(.split 4 (.stop 0 2241 1282 387) (.stop 2688 641 450 43205)),
(.split 1 (.stop 0 193 130 515) (.stop 832 257 29058 27395)),
(.split 6 (.stop 0 321 130 388) (.stop 5120 2561 114755 98116)),
(.split 1 (.stop 0 66 1091 0) (.stop 832 257 22402 24067))⟩
set_option maxHeartbeats 1200000 in
theorem ban18 : Removed atlas 19 3 3 := removed (C:=cv18) (by decide +kernel)
def cv19 : Cover := ⟨(.split 2 (.split 5 (.split 1 (.stop 320 2433 2562 771) (.stop 21440 7617 24066 450054)) (.stop 1280 1 16579 31558)) (.stop 0 3073 61506 4932)),
(.split 1 (.split 8 (.stop 960 705 2050 4227) (.stop 0 1733 1862 0)) (.stop 896 3905 9923 45702)),
(.split 4 (.stop 0 769 130 899) (.split 6 (.split 1 (.stop 1216 69 21575 1216) (.stop 384 17665 21570 23364)) (.stop 4608 1537 770 62343))),
(.split 9 (.stop 0 1 130 707) (.stop 384 129 3267 43204)),
(.split 4 (.stop 0 2241 1282 387) (.stop 2688 641 450 43205)),
(.split 1 (.stop 0 193 130 515) (.stop 832 257 29058 27395)),
(.split 8 (.stop 0 1281 962 707) (.stop 256 1793 4930 26563)),
(.split 1 (.stop 0 66 1091 0) (.stop 832 257 22402 24067))⟩
set_option maxHeartbeats 1200000 in
theorem ban19 : Removed atlas 20 3 3 := removed (C:=cv19) (by decide +kernel)
def cv20 : Cover := ⟨(.split 2 (.split 6 (.stop 128 1 1602 324) (.stop 0 3073 4932 61510)) (.stop 0 3073 61506 4932)),
(.split 1 (.split 7 (.stop 4032 2241 21890 22787) (.stop 0 257 771 4104)) (.stop 896 3905 9923 45702)),
(.split 6 (.stop 0 257 130 963) (.split 5 (.stop 2048 1473 55683 49028) (.split 7 (.stop 192 321 67 192) (.stop 128 961 195 10759)))),
(.split 2 (.stop 0 129 258 964) (.split 0 (.split 3 (.stop 448 1857 21574 448) (.stop 0 450 323 0)) (.stop 128 577 12420 6597))),
(.split 4 (.stop 0 2241 1282 387) (.stop 2688 641 450 43205)),
(.split 1 (.stop 0 193 130 515) (.stop 832 257 29058 27395)),
(.split 7 (.stop 0 193 130 515) (.stop 832 257 29058 27395)),
(.split 1 (.stop 0 66 1091 0) (.stop 832 257 22402 24067))⟩
set_option maxHeartbeats 1200000 in
theorem ban20 : Removed atlas 22 3 3 := removed (C:=cv20) (by decide +kernel)
def cv21 : Cover := ⟨(.split 2 (.split 1 (.split 4 (.stop 0 65 66 0) (.stop 1280 513 962 43207)) (.stop 256 1 1346 21574)) (.stop 0 3073 61506 4932)),
(.split 6 (.stop 0 65 1092 0) (.stop 0 4609 18242 44868)),
(.split 7 (.stop 0 705 66 387) (.stop 1792 257 23235 1604)),
(.split 2 (.stop 0 129 258 964) (.split 5 (.stop 94784 43137 13442 585667) (.stop 41984 14017 7426 565701))),
(.split 4 (.stop 0 2241 1282 387) (.stop 2688 641 450 43205)),
(.split 1 (.stop 0 193 130 515) (.stop 832 257 29058 27395)),
(.split 9 (.stop 0 1090 67 0) (.stop 256 1665 1090 43204)),
(.split 1 (.stop 0 66 1091 0) (.stop 832 257 22402 24067))⟩
set_option maxHeartbeats 1200000 in
theorem ban21 : Removed atlas 23 3 3 := removed (C:=cv21) (by decide +kernel)
def cv22 : Cover := ⟨(.split 2 (.split 1 (.split 4 (.stop 0 65 66 0) (.stop 1280 513 962 43207)) (.stop 256 1 1346 21574)) (.stop 0 3073 61506 4932)),
(.split 5 (.stop 0 66 1091 0) (.stop 0 4609 18243 44869)),
(.split 6 (.split 1 (.stop 0 963 68 0) (.stop 0 4417 3266 73987)) (.stop 320 1 4099 2436)),
(.split 8 (.stop 0 705 66 387) (.stop 1792 257 23235 1604)),
(.split 4 (.stop 0 2241 1282 387) (.stop 2688 641 450 43205)),
(.split 1 (.stop 0 193 130 515) (.stop 832 257 29058 27395)),
(.split 6 (.stop 0 385 898 899) (.stop 0 641 1602 8261)),
(.split 1 (.stop 0 66 1091 0) (.stop 832 257 22402 24067))⟩
set_option maxHeartbeats 1200000 in
theorem ban22 : Removed atlas 24 3 3 := removed (C:=cv22) (by decide +kernel)
def cv23 : Cover := ⟨(.split 3 (.split 5 (.stop 64 1 514 2052) (.stop 896 385 1602 1605)) (.stop 0 3073 61507 4933)),
(.split 9 (.stop 0 69 1094 0) (.stop 192 1666 1923 43208)),
(.split 9 (.stop 0 65 1090 0) (.stop 192 1666 1923 43204)),
(.split 9 (.stop 0 65 1090 0) (.stop 192 1666 1923 43204)),
(.split 6 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373)),
(.split 0 (.stop 0 66 1091 0) (.stop 832 257 22402 24067)),
(.split 4 (.stop 0 2241 1282 387) (.stop 128 3201 450 43205)),
(.split 0 (.stop 0 193 130 515) (.stop 832 257 29058 27395))⟩
set_option maxHeartbeats 1200000 in
theorem ban23 : Removed atlas 25 3 3 := removed (C:=cv23) (by decide +kernel)
def cv24 : Cover := ⟨(.split 3 (.split 0 (.split 4 (.stop 0 65 66 0) (.stop 512 1281 963 43206)) (.stop 256 1 1346 21573)) (.stop 0 3073 61507 4933)),
(.split 21 (.stop 64 1 2050 1605) (.split 4 (.stop 12416 321 2178 67334) (.stop 1216 1538 1795 43208))),
(.split 9 (.stop 0 129 2 708) (.stop 384 129 3267 43205)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 16 (.stop 0 5121 1986 195) (.stop 832 257 53187 29060)),
(.split 0 (.stop 0 66 1091 0) (.stop 832 257 22402 24067)),
(.split 4 (.stop 0 2241 1282 387) (.stop 128 3201 450 43205)),
(.split 0 (.stop 0 193 130 515) (.stop 832 257 29058 27395))⟩
set_option maxHeartbeats 1200000 in
theorem ban24 : Removed atlas 26 0 3 := removed (C:=cv24) (by decide +kernel)
def cv25 : Cover := ⟨(.split 3 (.split 7 (.split 4 (.stop 2112 5761 6658 45699) (.stop 512 1281 963 43206)) (.stop 1280 13057 26562 580677)) (.stop 0 3073 61507 4933)),
(.split 0 (.split 6 (.stop 256 1 1602 964) (.stop 5184 17025 4930 233734)) (.stop 896 3905 9922 45702)),
(.split 3 (.stop 0 129 258 964) (.split 5 (.stop 5760 3521 2 35716) (.stop 14144 2945 3267 152196))),
(.split 9 (.stop 0 129 2 708) (.stop 128 385 3266 43205)),
(.split 5 (.stop 0 3905 3010 0) (.stop 256 1 1602 3268)),
(.split 0 (.stop 0 66 1091 0) (.stop 832 257 22402 24067)),
(.split 4 (.stop 0 2241 1282 387) (.stop 128 3201 450 43205)),
(.split 0 (.stop 0 193 130 515) (.stop 832 257 29058 27395))⟩
set_option maxHeartbeats 1200000 in
theorem ban25 : Removed atlas 27 3 3 := removed (C:=cv25) (by decide +kernel)
def cv26 : Cover := ⟨(.split 3 (.split 9 (.stop 0 65 3140 0) (.stop 14336 15105 7106 43204)) (.stop 0 3073 61507 4933)),
(.split 5 (.stop 0 1090 67 0) (.stop 0 4609 44866 18244)),
(.split 8 (.stop 128 769 1794 1283) (.stop 4352 641 58178 4932)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 16 (.stop 0 5121 1986 195) (.stop 832 257 53187 29060)),
(.split 0 (.stop 0 66 1091 0) (.stop 832 257 22402 24067)),
(.split 4 (.stop 0 2241 1282 387) (.stop 128 3201 450 43205)),
(.split 0 (.stop 0 193 130 515) (.stop 832 257 29058 27395))⟩
set_option maxHeartbeats 1200000 in
theorem ban26 : Removed atlas 28 0 3 := removed (C:=cv26) (by decide +kernel)
def cv27 : Cover := ⟨(.split 3 (.split 7 (.split 4 (.stop 3776 5761 6658 9091) (.stop 512 1281 963 43206)) (.stop 4736 12929 13250 427589)) (.stop 0 3073 61507 4933)),
(.split 6 (.stop 0 1089 68 0) (.stop 0 4609 44867 18245)),
(.split 3 (.stop 0 129 258 964) (.split 5 (.stop 2624 1281 258 22468) (.stop 14528 4865 2434 192964))),
(.split 7 (.stop 128 769 1794 1283) (.stop 4352 641 58178 4932)),
(.split 5 (.stop 0 129 514 388) (.stop 2240 1153 7427 36548)),
(.split 0 (.stop 0 66 1091 0) (.stop 832 257 22402 24067)),
(.split 4 (.stop 0 2241 1282 387) (.stop 128 3201 450 43205)),
(.split 0 (.stop 0 193 130 515) (.stop 832 257 29058 27395))⟩
set_option maxHeartbeats 1200000 in
theorem ban27 : Removed atlas 29 3 3 := removed (C:=cv27) (by decide +kernel)
def cv28 : Cover := ⟨(.split 3 (.split 6 (.split 0 (.stop 1024 5761 6402 3267) (.stop 21440 7617 24066 450055)) (.stop 2944 1665 16579 54853)) (.stop 0 3073 61507 4933)),
(.split 0 (.split 7 (.stop 960 705 4226 2051) (.stop 0 1861 1734 0)) (.stop 896 3905 9922 45702)),
(.split 9 (.stop 0 1 130 707) (.stop 128 385 3266 43204)),
(.split 4 (.stop 0 769 130 899) (.split 5 (.split 0 (.stop 1216 68 21575 1216) (.stop 384 17665 21570 23363)) (.stop 4736 1729 2434 91463))),
(.split 7 (.stop 0 1281 962 707) (.stop 256 1793 4930 26563)),
(.split 0 (.stop 0 66 1091 0) (.stop 832 257 22402 24067)),
(.split 4 (.stop 0 2241 1282 387) (.stop 128 3201 450 43205)),
(.split 0 (.stop 0 193 130 515) (.stop 832 257 29058 27395))⟩
set_option maxHeartbeats 1200000 in
theorem ban28 : Removed atlas 30 3 3 := removed (C:=cv28) (by decide +kernel)
def cv29 : Cover := ⟨(.split 3 (.split 9 (.stop 512 257 2626 4419) (.stop 128 3905 86471 128)) (.stop 0 3073 61507 4933)),
(.split 0 (.split 8 (.stop 960 705 1666 4611) (.stop 0 1733 1862 0)) (.stop 896 3905 9922 45702)),
(.split 3 (.stop 0 129 258 964) (.split 6 (.stop 47360 28161 962 243715) (.stop 18752 4865 3267 247045))),
(.split 9 (.stop 0 1 130 707) (.stop 384 129 3267 43204)),
(.split 5 (.stop 0 321 130 388) (.stop 5120 2561 114755 98116)),
(.split 0 (.stop 0 66 1091 0) (.stop 832 257 22402 24067)),
(.split 4 (.stop 0 2241 1282 387) (.stop 128 3201 450 43205)),
(.split 0 (.stop 0 193 130 515) (.stop 832 257 29058 27395))⟩
set_option maxHeartbeats 1200000 in
theorem ban29 : Removed atlas 31 3 3 := removed (C:=cv29) (by decide +kernel)
def cv30 : Cover := ⟨(.split 3 (.split 5 (.stop 0 129 322 1604) (.stop 0 3073 4931 61509)) (.stop 0 3073 61507 4933)),
(.split 0 (.split 8 (.stop 4032 2241 22786 21891) (.stop 0 257 772 4104)) (.stop 896 3905 9922 45702)),
(.split 3 (.stop 0 129 258 964) (.split 1 (.split 2 (.stop 448 1857 21574 448) (.stop 0 450 323 0)) (.stop 128 577 12420 6597))),
(.split 5 (.stop 0 257 130 963) (.split 6 (.stop 2048 1473 55683 49028) (.split 7 (.stop 192 65 323 192) (.stop 256 577 450 10759)))),
(.split 8 (.stop 0 193 130 515) (.stop 832 257 29058 27395)),
(.split 0 (.stop 0 66 1091 0) (.stop 832 257 22402 24067)),
(.split 4 (.stop 0 2241 1282 387) (.stop 128 3201 450 43205)),
(.split 0 (.stop 0 193 130 515) (.stop 832 257 29058 27395))⟩
set_option maxHeartbeats 1200000 in
theorem ban30 : Removed atlas 32 3 3 := removed (C:=cv30) (by decide +kernel)
def cv31 : Cover := ⟨(.split 3 (.split 0 (.split 4 (.stop 0 65 66 0) (.stop 512 1281 963 43206)) (.stop 256 1 1346 21573)) (.stop 0 3073 61507 4933)),
(.split 6 (.stop 0 65 1092 0) (.stop 0 4609 18242 44868)),
(.split 7 (.stop 0 705 66 387) (.stop 1792 257 23235 1604)),
(.split 5 (.split 0 (.stop 0 963 68 0) (.stop 0 4417 3266 73987)) (.stop 320 1 4099 2436)),
(.split 5 (.stop 0 385 898 899) (.stop 0 641 1602 8261)),
(.split 0 (.stop 0 66 1091 0) (.stop 832 257 22402 24067)),
(.split 4 (.stop 0 2241 1282 387) (.stop 128 3201 450 43205)),
(.split 0 (.stop 0 193 130 515) (.stop 832 257 29058 27395))⟩
set_option maxHeartbeats 1200000 in
theorem ban31 : Removed atlas 34 3 3 := removed (C:=cv31) (by decide +kernel)
def cv32 : Cover := ⟨(.split 3 (.split 0 (.split 4 (.stop 0 65 66 0) (.stop 512 1281 963 43206)) (.stop 256 1 1346 21573)) (.stop 0 3073 61507 4933)),
(.split 5 (.stop 0 66 1091 0) (.stop 0 4609 18243 44869)),
(.split 3 (.stop 0 129 258 964) (.split 6 (.stop 94784 43137 13442 585667) (.stop 41984 14017 7426 565701))),
(.split 8 (.stop 0 705 66 387) (.stop 1792 257 23235 1604)),
(.split 9 (.stop 0 1090 67 0) (.stop 512 1409 1090 43204)),
(.split 0 (.stop 0 66 1091 0) (.stop 832 257 22402 24067)),
(.split 4 (.stop 0 2241 1282 387) (.stop 128 3201 450 43205)),
(.split 0 (.stop 0 193 130 515) (.stop 832 257 29058 27395))⟩
set_option maxHeartbeats 1200000 in
theorem ban32 : Removed atlas 35 3 3 := removed (C:=cv32) (by decide +kernel)
def cv33 : Cover := ⟨(.split 0 (.stop 0 129 66 707) (.split 9 (.stop 11584 8193 1794 74822) (.stop 128 3905 86471 128))),
(.split 4 (.stop 0 69 1094 0) (.stop 192 1666 1923 43208)),
(.split 4 (.stop 0 65 1090 0) (.stop 192 1666 1923 43204)),
(.split 4 (.stop 0 65 1090 0) (.stop 192 1666 1923 43204)),
(.split 1 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373)),
(.split 8 (.stop 0 1281 962 707) (.stop 256 1793 4930 26563)),
(.split 0 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373)),
(.split 5 (.stop 0 321 130 388) (.stop 5120 2561 114755 98116))⟩
set_option maxHeartbeats 1200000 in
theorem ban33 : Removed atlas 36 3 3 := removed (C:=cv33) (by decide +kernel)
def cv34 : Cover := ⟨(.split 0 (.stop 0 129 66 707) (.split 2 (.split 1 (.stop 704 641 322 10759) (.stop 0 450 323 0)) (.stop 64 705 9092 12421))),
(.split 4 (.stop 0 69 1094 0) (.stop 192 1666 1923 43208)),
(.split 4 (.stop 0 65 1090 0) (.stop 192 1666 1923 43204)),
(.split 4 (.stop 0 65 1090 0) (.stop 192 1666 1923 43204)),
(.split 1 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373)),
(.split 6 (.stop 0 321 130 388) (.stop 5120 2561 114755 98116)),
(.split 0 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373)),
(.split 7 (.stop 0 1281 962 707) (.stop 256 1793 4930 26563))⟩
set_option maxHeartbeats 1200000 in
theorem ban34 : Removed atlas 37 3 3 := removed (C:=cv34) (by decide +kernel)
def cv35 : Cover := ⟨(.split 0 (.stop 0 129 66 707) (.split 2 (.split 1 (.stop 704 641 322 10759) (.stop 0 450 323 0)) (.stop 64 705 9092 12421))),
(.split 4 (.stop 0 69 1094 0) (.stop 192 1666 1923 43208)),
(.split 4 (.stop 0 65 1090 0) (.stop 192 1666 1923 43204)),
(.split 4 (.stop 0 65 1090 0) (.stop 192 1666 1923 43204)),
(.split 1 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373)),
(.split 6 (.stop 0 385 898 899) (.stop 0 641 1602 8261)),
(.split 0 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373)),
(.split 9 (.stop 0 1090 67 0) (.stop 512 1409 1090 43204))⟩
set_option maxHeartbeats 1200000 in
theorem ban35 : Removed atlas 38 3 3 := removed (C:=cv35) (by decide +kernel)
def cv36 : Cover := ⟨(.split 0 (.stop 0 129 66 707) (.split 2 (.split 1 (.stop 704 641 322 10759) (.stop 0 450 323 0)) (.stop 64 705 9092 12421))),
(.split 4 (.stop 0 69 1094 0) (.stop 192 1666 1923 43208)),
(.split 4 (.stop 0 65 1090 0) (.stop 192 1666 1923 43204)),
(.split 4 (.stop 0 65 1090 0) (.stop 192 1666 1923 43204)),
(.split 1 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373)),
(.split 9 (.stop 0 1090 67 0) (.stop 256 1665 1090 43204)),
(.split 0 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373)),
(.split 5 (.stop 0 385 898 899) (.stop 0 641 1602 8261))⟩
set_option maxHeartbeats 1200000 in
theorem ban36 : Removed atlas 39 3 3 := removed (C:=cv36) (by decide +kernel)
def cv37 : Cover := ⟨(.split 0 (.stop 0 129 66 707) (.split 2 (.split 1 (.stop 704 641 322 10759) (.stop 0 450 323 0)) (.stop 64 705 9092 12421))),
(.split 4 (.stop 0 69 1094 0) (.stop 192 1666 1923 43208)),
(.split 4 (.stop 0 65 1090 0) (.stop 192 1666 1923 43204)),
(.split 4 (.stop 0 65 1090 0) (.stop 192 1666 1923 43204)),
(.split 1 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373)),
(.split 1 (.split 5 (.stop 0 322 1219 0) (.stop 192 1153 2434 5764)) (.stop 640 321 25730 7427)),
(.split 0 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373)),
(.split 5 (.stop 0 3905 3010 0) (.stop 256 1 1602 3268))⟩
set_option maxHeartbeats 1200000 in
theorem ban37 : Removed atlas 40 3 3 := removed (C:=cv37) (by decide +kernel)
def cv38 : Cover := ⟨(.split 0 (.stop 0 129 66 707) (.split 2 (.split 1 (.stop 704 641 322 10759) (.stop 0 450 323 0)) (.stop 64 705 9092 12421))),
(.split 4 (.stop 0 69 1094 0) (.stop 192 1666 1923 43208)),
(.split 4 (.stop 0 65 1090 0) (.stop 192 1666 1923 43204)),
(.split 4 (.stop 0 65 1090 0) (.stop 192 1666 1923 43204)),
(.split 1 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373)),
(.split 5 (.stop 0 3393 1218 0) (.stop 832 257 16579 7428)),
(.split 0 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373)),
(.split 0 (.split 6 (.stop 0 322 1219 0) (.stop 192 1153 2434 5764)) (.stop 640 321 25730 7427))⟩
set_option maxHeartbeats 1200000 in
theorem ban38 : Removed atlas 41 3 3 := removed (C:=cv38) (by decide +kernel)
def cv39 : Cover := ⟨(.split 0 (.stop 0 129 66 707) (.split 2 (.split 1 (.stop 704 641 322 10759) (.stop 0 450 323 0)) (.stop 64 705 9092 12421))),
(.split 4 (.stop 0 69 1094 0) (.stop 192 1666 1923 43208)),
(.split 4 (.stop 0 65 1090 0) (.stop 192 1666 1923 43204)),
(.split 4 (.stop 0 65 1090 0) (.stop 192 1666 1923 43204)),
(.split 1 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373)),
(.split 9 (.stop 0 2241 1282 387) (.stop 448 2690 643 43205)),
(.split 0 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373)),
(.split 0 (.split 3 (.split 4 (.stop 0 65 66 0) (.stop 576 65 258 10759)) (.stop 1856 2305 49860 59013)) (.stop 640 321 25730 7427))⟩
set_option maxHeartbeats 1200000 in
theorem ban39 : Removed atlas 42 3 3 := removed (C:=cv39) (by decide +kernel)
def cv40 : Cover := ⟨(.split 0 (.stop 0 129 66 707) (.split 2 (.split 1 (.stop 704 641 322 10759) (.stop 0 450 323 0)) (.stop 64 705 9092 12421))),
(.split 4 (.stop 0 69 1094 0) (.stop 192 1666 1923 43208)),
(.split 4 (.stop 0 65 1090 0) (.stop 192 1666 1923 43204)),
(.split 4 (.stop 0 65 1090 0) (.stop 192 1666 1923 43204)),
(.split 1 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373)),
(.split 1 (.split 2 (.split 4 (.stop 0 65 66 0) (.stop 64 577 259 10759)) (.stop 1856 2305 49860 59013)) (.stop 640 321 25730 7427)),
(.split 0 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373)),
(.split 9 (.stop 0 2241 1282 387) (.stop 448 130 3203 43205))⟩
set_option maxHeartbeats 1200000 in
theorem ban40 : Removed atlas 43 3 3 := removed (C:=cv40) (by decide +kernel)
def cv41 : Cover := ⟨(.split 0 (.stop 0 129 66 707) (.split 2 (.split 1 (.stop 704 641 322 10759) (.stop 0 450 323 0)) (.stop 64 705 9092 12421))),
(.split 4 (.stop 0 69 1094 0) (.stop 192 1666 1923 43208)),
(.split 4 (.stop 0 65 1090 0) (.stop 192 1666 1923 43204)),
(.split 4 (.stop 0 65 1090 0) (.stop 192 1666 1923 43204)),
(.split 1 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373)),
(.split 1 (.split 2 (.split 4 (.stop 0 65 66 0) (.stop 64 577 259 10759)) (.stop 1856 2305 49860 59013)) (.stop 640 321 25730 7427)),
(.split 0 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373)),
(.split 5 (.stop 0 129 514 388) (.stop 2240 1153 7427 36548))⟩
set_option maxHeartbeats 1200000 in
theorem ban41 : Removed atlas 44 3 3 := removed (C:=cv41) (by decide +kernel)
def cv42 : Cover := ⟨(.split 0 (.stop 0 129 66 707) (.split 9 (.stop 576 65 1283 10372) (.stop 22016 25857 5826 43204))),
(.split 4 (.stop 0 69 1094 0) (.stop 192 1666 1923 43208)),
(.split 4 (.stop 0 65 1090 0) (.stop 192 1666 1923 43204)),
(.split 4 (.stop 0 65 1090 0) (.stop 192 1666 1923 43204)),
(.split 1 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373)),
(.split 5 (.stop 0 1153 258 4) (.stop 704 257 12419 3268)),
(.split 0 (.stop 0 129 962 707) (.stop 3072 1345 3267 42373)),
(.split 0 (.split 3 (.split 4 (.stop 0 65 66 0) (.stop 576 65 258 10759)) (.stop 1856 2305 49860 59013)) (.stop 640 321 25730 7427))⟩
set_option maxHeartbeats 1200000 in
theorem ban42 : Removed atlas 45 3 3 := removed (C:=cv42) (by decide +kernel)
def cv43 : Cover := ⟨(.split 0 (.split 3 (.split 4 (.stop 0 65 66 0) (.stop 128 3905 86471 128)) (.stop 256 1793 13253 34886)) (.stop 2944 1665 54850 16580)),
(.split 0 (.split 3 (.stop 1920 3457 770 25733) (.stop 0 2498 21572 0)) (.stop 640 2625 9922 25732)),
(.split 4 (.stop 0 129 2 708) (.stop 384 129 3267 43205)),
(.split 9 (.stop 0 129 2 708) (.stop 128 385 3266 43205)),
(.split 5 (.stop 0 3905 3010 0) (.stop 256 1 1602 3268)),
(.split 3 (.stop 0 1281 962 707) (.stop 256 1793 4930 26563)),
(.split 0 (.stop 0 3393 1218 0) (.stop 832 257 16579 7428)),
(.split 0 (.stop 0 321 130 388) (.stop 5120 2561 114755 98116))⟩
set_option maxHeartbeats 1200000 in
theorem ban43 : Removed atlas 46 3 3 := removed (C:=cv43) (by decide +kernel)
def cv44 : Cover := ⟨(.split 0 (.split 3 (.split 4 (.stop 0 65 66 0) (.stop 128 3905 86471 128)) (.stop 256 1793 13253 34886)) (.stop 2944 1665 54850 16580)),
(.split 5 (.stop 0 1090 67 0) (.stop 0 4609 44866 18244)),
(.split 4 (.stop 0 129 2 708) (.stop 384 129 3267 43205)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 17 (.stop 0 6849 3330 3) (.stop 256 1793 118083 91460)),
(.split 3 (.stop 0 1281 962 707) (.stop 256 1793 4930 26563)),
(.split 0 (.stop 0 3393 1218 0) (.stop 832 257 16579 7428)),
(.split 0 (.stop 0 321 130 388) (.stop 5120 2561 114755 98116))⟩
set_option maxHeartbeats 1200000 in
theorem ban44 : Removed atlas 47 0 3 := removed (C:=cv44) (by decide +kernel)
def cv45 : Cover := ⟨(.split 0 (.split 3 (.split 4 (.stop 0 65 66 0) (.stop 128 3905 86471 128)) (.stop 256 1793 13253 34886)) (.stop 2944 1665 54850 16580)),
(.split 5 (.stop 0 1090 67 0) (.stop 0 4609 44866 18244)),
(.split 4 (.stop 0 129 2 708) (.stop 384 129 3267 43205)),
(.split 6 (.split 11 (.stop 0 1 195 708) (.stop 512 4097 1858 6084)) (.stop 320 1 4098 2437)),
(.split 16 (.stop 0 1409 1986 1220) (.stop 704 257 9923 37380)),
(.split 3 (.stop 0 1281 962 707) (.stop 256 1793 4930 26563)),
(.split 0 (.stop 0 3393 1218 0) (.stop 832 257 16579 7428)),
(.split 0 (.stop 0 321 130 388) (.stop 5120 2561 114755 98116))⟩
set_option maxHeartbeats 1200000 in
theorem ban45 : Removed atlas 47 2 3 := removed (C:=cv45) (by decide +kernel)
def cv46 : Cover := ⟨(.split 0 (.split 3 (.split 4 (.stop 0 65 66 0) (.stop 128 3905 86471 128)) (.stop 256 1793 13253 34886)) (.stop 2944 1665 54850 16580)),
(.split 6 (.stop 0 1089 68 0) (.stop 0 4609 44867 18245)),
(.split 4 (.stop 0 129 2 708) (.stop 384 129 3267 43205)),
(.split 7 (.stop 128 769 1794 1283) (.stop 4352 641 58178 4932)),
(.split 5 (.stop 0 129 514 388) (.stop 2240 1153 7427 36548)),
(.split 3 (.stop 0 1281 962 707) (.stop 256 1793 4930 26563)),
(.split 0 (.stop 0 3393 1218 0) (.stop 832 257 16579 7428)),
(.split 0 (.stop 0 321 130 388) (.stop 5120 2561 114755 98116))⟩
set_option maxHeartbeats 1200000 in
theorem ban46 : Removed atlas 48 3 3 := removed (C:=cv46) (by decide +kernel)
def cv47 : Cover := ⟨(.split 0 (.split 3 (.split 4 (.stop 0 65 66 0) (.stop 128 3905 86471 128)) (.stop 256 1793 13253 34886)) (.stop 2944 1665 54850 16580)),
(.split 0 (.split 3 (.stop 1920 3457 770 25733) (.stop 0 2498 21572 0)) (.stop 640 2625 9922 25732)),
(.split 4 (.stop 0 129 2 708) (.stop 384 129 3267 43205)),
(.split 9 (.stop 0 1 130 707) (.stop 384 129 3267 43204)),
(.split 5 (.stop 0 321 130 388) (.stop 5120 2561 114755 98116)),
(.split 3 (.stop 0 1281 962 707) (.stop 256 1793 4930 26563)),
(.split 0 (.stop 0 3393 1218 0) (.stop 832 257 16579 7428)),
(.split 0 (.stop 0 321 130 388) (.stop 5120 2561 114755 98116))⟩
set_option maxHeartbeats 1200000 in
theorem ban47 : Removed atlas 50 3 3 := removed (C:=cv47) (by decide +kernel)
def cv48 : Cover := ⟨(.split 0 (.split 3 (.split 4 (.stop 0 65 66 0) (.stop 128 3905 86471 128)) (.stop 256 1793 13253 34886)) (.stop 2944 1665 54850 16580)),
(.split 0 (.split 3 (.stop 1920 3457 770 25733) (.stop 0 2498 21572 0)) (.stop 640 2625 9922 25732)),
(.split 4 (.stop 0 129 2 708) (.stop 384 129 3267 43205)),
(.split 5 (.stop 0 257 130 963) (.split 1 (.stop 47360 28161 962 243716) (.stop 18752 4865 3267 247044))),
(.split 8 (.stop 0 193 130 515) (.stop 832 257 29058 27395)),
(.split 3 (.stop 0 1281 962 707) (.stop 256 1793 4930 26563)),
(.split 0 (.stop 0 3393 1218 0) (.stop 832 257 16579 7428)),
(.split 0 (.stop 0 321 130 388) (.stop 5120 2561 114755 98116))⟩
set_option maxHeartbeats 1200000 in
theorem ban48 : Removed atlas 51 3 3 := removed (C:=cv48) (by decide +kernel)
def cv49 : Cover := ⟨(.split 0 (.split 3 (.split 4 (.stop 0 65 66 0) (.stop 128 3905 86471 128)) (.stop 256 1793 13253 34886)) (.stop 2944 1665 54850 16580)),
(.split 0 (.split 3 (.stop 1920 3457 770 25733) (.stop 0 2498 21572 0)) (.stop 640 2625 9922 25732)),
(.split 4 (.stop 0 129 2 708) (.stop 384 129 3267 43205)),
(.split 9 (.stop 0 449 450 899) (.split 1 (.split 5 (.stop 16320 21569 386 5636) (.stop 1217 2627 21575 1217)) (.stop 7232 65 2435 80646))),
(.split 6 (.stop 0 2305 1410 4) (.stop 1 2627 2500 1)),
(.split 3 (.stop 0 1281 962 707) (.stop 256 1793 4930 26563)),
(.split 0 (.stop 0 3393 1218 0) (.stop 832 257 16579 7428)),
(.split 0 (.stop 0 321 130 388) (.stop 5120 2561 114755 98116))⟩
set_option maxHeartbeats 1200000 in
theorem ban49 : Removed atlas 52 3 3 := removed (C:=cv49) (by decide +kernel)
def cv50 : Cover := ⟨(.split 0 (.split 3 (.split 4 (.stop 0 65 66 0) (.stop 128 3905 86471 128)) (.stop 256 1793 13253 34886)) (.stop 2944 1665 54850 16580)),
(.split 6 (.stop 0 65 1092 0) (.stop 0 4609 18242 44868)),
(.split 4 (.stop 0 129 2 708) (.stop 384 129 3267 43205)),
(.split 22 (.stop 128 3073 6786 131) (.stop 256 1793 26562 91461)),
(.split 5 (.stop 0 385 898 899) (.stop 0 641 1602 8261)),
(.split 3 (.stop 0 1281 962 707) (.stop 256 1793 4930 26563)),
(.split 0 (.stop 0 3393 1218 0) (.stop 832 257 16579 7428)),
(.split 0 (.stop 0 321 130 388) (.stop 5120 2561 114755 98116))⟩
set_option maxHeartbeats 1200000 in
theorem ban50 : Removed atlas 53 1 3 := removed (C:=cv50) (by decide +kernel)
def cv51 : Cover := ⟨(.split 0 (.split 3 (.split 4 (.stop 0 65 66 0) (.stop 128 3905 86471 128)) (.stop 256 1793 13253 34886)) (.stop 2944 1665 54850 16580)),
(.split 5 (.stop 0 66 1091 0) (.stop 0 4609 18243 44869)),
(.split 4 (.stop 0 129 2 708) (.stop 384 129 3267 43205)),
(.split 8 (.stop 0 705 66 387) (.stop 1792 257 23235 1604)),
(.split 9 (.stop 0 1090 67 0) (.stop 512 1409 1090 43204)),
(.split 3 (.stop 0 1281 962 707) (.stop 256 1793 4930 26563)),
(.split 0 (.stop 0 3393 1218 0) (.stop 832 257 16579 7428)),
(.split 0 (.stop 0 321 130 388) (.stop 5120 2561 114755 98116))⟩
set_option maxHeartbeats 1200000 in
theorem ban51 : Removed atlas 54 3 3 := removed (C:=cv51) (by decide +kernel)
def cv52 : Cover := ⟨(.split 1 (.split 2 (.split 4 (.stop 0 65 66 0) (.stop 1920 321 86470 1920)) (.stop 256 1793 34885 13254)) (.stop 1280 1 31555 16580)),
(.split 5 (.stop 0 1090 67 0) (.stop 0 4609 44866 18244)),
(.split 8 (.stop 128 769 1794 1283) (.stop 4352 641 58178 4932)),
(.split 4 (.stop 0 129 2 708) (.stop 128 385 3266 43205)),
(.split 0 (.stop 0 3905 3010 0) (.stop 256 1 1602 3268)),
(.split 1 (.stop 0 321 130 388) (.stop 5120 2561 114755 98116)),
(.split 5 (.stop 0 1153 258 4) (.stop 704 257 12419 3268)),
(.split 2 (.stop 0 1281 962 707) (.stop 256 1793 4930 26563))⟩
set_option maxHeartbeats 1200000 in
theorem ban52 : Removed atlas 55 3 3 := removed (C:=cv52) (by decide +kernel)
def cv53 : Cover := ⟨(.split 1 (.split 2 (.split 4 (.stop 0 65 66 0) (.stop 1920 321 86470 1920)) (.stop 256 1793 34885 13254)) (.stop 1280 1 31555 16580)),
(.split 6 (.stop 0 1089 68 0) (.stop 0 4609 44867 18245)),
(.split 5 (.split 16 (.stop 320 897 5762 14083) (.stop 3968 385 37954 519109)) (.stop 320 1 4098 2437)),
(.split 4 (.stop 0 129 2 708) (.stop 128 385 3266 43205)),
(.split 0 (.stop 0 3905 3010 0) (.stop 256 1 1602 3268)),
(.split 1 (.stop 0 321 130 388) (.stop 5120 2561 114755 98116)),
(.split 11 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 2 (.stop 0 1281 962 707) (.stop 256 1793 4930 26563))⟩
set_option maxHeartbeats 1200000 in
theorem ban53 : Removed atlas 56 1 3 := removed (C:=cv53) (by decide +kernel)
def cv54 : Cover := ⟨(.split 1 (.split 2 (.split 4 (.stop 0 65 66 0) (.stop 1920 321 86470 1920)) (.stop 256 1793 34885 13254)) (.stop 1280 1 31555 16580)),
(.split 1 (.split 2 (.stop 128 385 770 2436) (.stop 0 2498 21571 0)) (.stop 640 2625 9923 25733)),
(.split 9 (.stop 0 1 130 707) (.stop 128 385 3266 43204)),
(.split 4 (.stop 0 129 2 708) (.stop 128 385 3266 43205)),
(.split 0 (.stop 0 3905 3010 0) (.stop 256 1 1602 3268)),
(.split 1 (.stop 0 321 130 388) (.stop 5120 2561 114755 98116)),
(.split 6 (.stop 0 321 130 388) (.stop 5120 2561 114755 98116)),
(.split 2 (.stop 0 1281 962 707) (.stop 256 1793 4930 26563))⟩
set_option maxHeartbeats 1200000 in
theorem ban54 : Removed atlas 57 3 3 := removed (C:=cv54) (by decide +kernel)
def cv55 : Cover := ⟨(.split 1 (.split 2 (.split 4 (.stop 0 65 66 0) (.stop 1920 321 86470 1920)) (.stop 256 1793 34885 13254)) (.stop 1280 1 31555 16580)),
(.split 1 (.split 2 (.stop 128 385 770 2436) (.stop 0 2498 21571 0)) (.stop 640 2625 9923 25733)),
(.split 9 (.stop 0 449 450 899) (.split 0 (.split 6 (.stop 50880 64833 386 17029) (.stop 1217 2628 21575 1217)) (.stop 7232 65 2434 80646))),
(.split 4 (.stop 0 129 2 708) (.stop 128 385 3266 43205)),
(.split 0 (.stop 0 3905 3010 0) (.stop 256 1 1602 3268)),
(.split 1 (.stop 0 321 130 388) (.stop 5120 2561 114755 98116)),
(.split 5 (.stop 0 2305 1410 4) (.stop 1 2627 2500 1)),
(.split 2 (.stop 0 1281 962 707) (.stop 256 1793 4930 26563))⟩
set_option maxHeartbeats 1200000 in
theorem ban55 : Removed atlas 59 3 3 := removed (C:=cv55) (by decide +kernel)
def cv56 : Cover := ⟨(.split 1 (.split 2 (.split 4 (.stop 0 65 66 0) (.stop 1920 321 86470 1920)) (.stop 256 1793 34885 13254)) (.stop 1280 1 31555 16580)),
(.split 1 (.split 2 (.stop 128 385 770 2436) (.stop 0 2498 21571 0)) (.stop 640 2625 9923 25733)),
(.split 6 (.stop 0 257 130 963) (.split 0 (.stop 47360 28161 962 243716) (.stop 18752 4865 3267 247044))),
(.split 4 (.stop 0 129 2 708) (.stop 128 385 3266 43205)),
(.split 0 (.stop 0 3905 3010 0) (.stop 256 1 1602 3268)),
(.split 1 (.stop 0 321 130 388) (.stop 5120 2561 114755 98116)),
(.split 7 (.stop 0 193 130 515) (.stop 832 257 29058 27395)),
(.split 2 (.stop 0 1281 962 707) (.stop 256 1793 4930 26563))⟩
set_option maxHeartbeats 1200000 in
theorem ban56 : Removed atlas 60 3 3 := removed (C:=cv56) (by decide +kernel)
def cv57 : Cover := ⟨(.split 1 (.split 2 (.split 4 (.stop 0 65 66 0) (.stop 1920 321 86470 1920)) (.stop 256 1793 34885 13254)) (.stop 1280 1 31555 16580)),
(.split 6 (.stop 0 65 1092 0) (.stop 0 4609 18242 44868)),
(.split 7 (.stop 0 705 66 387) (.stop 1792 257 23235 1604)),
(.split 4 (.stop 0 129 2 708) (.stop 128 385 3266 43205)),
(.split 0 (.stop 0 3905 3010 0) (.stop 256 1 1602 3268)),
(.split 1 (.stop 0 321 130 388) (.stop 5120 2561 114755 98116)),
(.split 9 (.stop 0 1090 67 0) (.stop 256 1665 1090 43204)),
(.split 2 (.stop 0 1281 962 707) (.stop 256 1793 4930 26563))⟩
set_option maxHeartbeats 1200000 in
theorem ban57 : Removed atlas 61 3 3 := removed (C:=cv57) (by decide +kernel)
def cv58 : Cover := ⟨(.split 3 (.split 8 (.split 4 (.stop 1536 769 1090 18245) (.split 5 (.split 9 (.stop 0 65 70 0) (.stop 128 3905 86477 128)) (.stop 27648 2049 16580 294475))) (.stop 256 1793 34883 13252)) (.stop 512 2561 13250 58181)),
(.split 0 (.stop 0 1090 67 0) (.stop 0 4609 44866 18244)),
(.split 3 (.stop 128 769 1794 1283) (.stop 4352 641 58178 4932)),
(.split 9 (.stop 0 1 130 707) (.stop 384 129 3267 43204)),
(.split 5 (.stop 0 321 130 388) (.stop 5120 2561 114755 98116)),
(.split 1 (.stop 0 385 898 899) (.stop 0 641 1602 8261)),
(.split 0 (.stop 0 1153 258 4) (.stop 704 257 12419 3268)),
(.split 4 (.stop 0 1090 67 0) (.stop 512 1409 1090 43204))⟩
set_option maxHeartbeats 1200000 in
theorem ban58 : Removed atlas 65 3 3 := removed (C:=cv58) (by decide +kernel)
def cv59 : Cover := ⟨(.split 3 (.split 5 (.split 8 (.split 9 (.stop 0 65 66 0) (.stop 384 513 1858 43210)) (.stop 256 1 1346 21573)) (.stop 0 3073 4931 61509)) (.stop 512 2561 13250 58181)),
(.split 0 (.stop 0 1090 67 0) (.stop 0 4609 44866 18244)),
(.split 3 (.stop 128 769 1794 1283) (.stop 4352 641 58178 4932)),
(.split 1 (.split 5 (.stop 384 897 3523 14788) (.stop 43136 13441 94786 585668)) (.stop 320 1 4098 2437)),
(.split 8 (.stop 0 193 130 515) (.stop 832 257 29058 27395)),
(.split 1 (.stop 0 385 898 899) (.stop 0 641 1602 8261)),
(.split 0 (.stop 0 1153 258 4) (.stop 704 257 12419 3268)),
(.split 4 (.stop 0 1090 67 0) (.stop 512 1409 1090 43204))⟩
set_option maxHeartbeats 1200000 in
theorem ban59 : Removed atlas 66 3 3 := removed (C:=cv59) (by decide +kernel)
def cv60 : Cover := ⟨(.split 3 (.split 6 (.split 7 (.split 4 (.stop 5760 2497 3842 112262) (.stop 5632 1281 6084 11973)) (.stop 256 1 1346 21572)) (.stop 896 46977 61506 567364)) (.stop 512 2561 13250 58181)),
(.split 0 (.stop 0 1090 67 0) (.stop 0 4609 44866 18244)),
(.split 3 (.stop 128 769 1794 1283) (.stop 4352 641 58178 4932)),
(.split 1 (.split 7 (.stop 0 962 69 0) (.stop 0 4417 3266 73988)) (.stop 320 1 4098 2437)),
(.split 6 (.stop 0 2305 1410 4) (.stop 1 2627 2500 1)),
(.split 1 (.stop 0 385 898 899) (.stop 0 641 1602 8261)),
(.split 0 (.stop 0 1153 258 4) (.stop 704 257 12419 3268)),
(.split 4 (.stop 0 1090 67 0) (.stop 512 1409 1090 43204))⟩
set_option maxHeartbeats 1200000 in
theorem ban60 : Removed atlas 67 3 3 := removed (C:=cv60) (by decide +kernel)
def cv61 : Cover := ⟨(.split 3 (.split 8 (.split 4 (.stop 2176 769 1218 23237) (.split 9 (.stop 24384 4929 5 360200) (.stop 1280 42753 14274 43205))) (.stop 640 1665 34883 6596)) (.stop 512 2561 13250 58181)),
(.split 0 (.stop 0 1090 67 0) (.stop 0 4609 44866 18244)),
(.split 3 (.stop 128 769 1794 1283) (.stop 4352 641 58178 4932)),
(.split 8 (.stop 0 705 66 387) (.stop 1792 257 23235 1604)),
(.split 9 (.stop 0 1090 67 0) (.stop 512 1409 1090 43204)),
(.split 1 (.stop 0 385 898 899) (.stop 0 641 1602 8261)),
(.split 0 (.stop 0 1153 258 4) (.stop 704 257 12419 3268)),
(.split 4 (.stop 0 1090 67 0) (.stop 512 1409 1090 43204))⟩
set_option maxHeartbeats 1200000 in
theorem ban61 : Removed atlas 69 3 3 := removed (C:=cv61) (by decide +kernel)
def cv62 : Cover := ⟨(.split 2 (.split 7 (.split 4 (.stop 1536 769 1090 18246) (.split 6 (.split 9 (.stop 0 65 70 0) (.stop 1920 321 86478 1920)) (.stop 72832 26625 54852 820296))) (.stop 256 1793 13251 34884)) (.stop 512 2561 13251 58180)),
(.split 1 (.stop 0 1089 68 0) (.stop 0 4609 44867 18245)),
(.split 9 (.stop 0 1 130 707) (.stop 128 385 3266 43204)),
(.split 2 (.stop 128 769 1794 1283) (.stop 4352 641 58178 4932)),
(.split 0 (.stop 0 129 514 388) (.stop 2240 1153 7427 36548)),
(.split 4 (.stop 0 1090 67 0) (.stop 256 1665 1090 43204)),
(.split 6 (.stop 0 321 130 388) (.stop 5120 2561 114755 98116)),
(.split 0 (.stop 0 385 898 899) (.stop 0 641 1602 8261))⟩
set_option maxHeartbeats 1200000 in
theorem ban62 : Removed atlas 70 3 3 := removed (C:=cv62) (by decide +kernel)
def cv63 : Cover := ⟨(.split 2 (.split 12 (.stop 896 193 66 899) (.split 8 (.stop 448 129 1666 2885) (.stop 256 1793 34885 13254))) (.stop 512 2561 13251 58180)),
(.split 1 (.stop 0 1089 68 0) (.stop 0 4609 44867 18245)),
(.split 17 (.stop 0 2241 962 3) (.stop 256 1793 26563 91460)),
(.split 2 (.stop 128 769 1794 1283) (.stop 4352 641 58178 4932)),
(.split 0 (.stop 0 129 514 388) (.stop 2240 1153 7427 36548)),
(.split 4 (.stop 0 1090 67 0) (.stop 256 1665 1090 43204)),
(.split 8 (.stop 0 1281 962 707) (.stop 256 1793 4930 26563)),
(.split 0 (.stop 0 385 898 899) (.stop 0 641 1602 8261))⟩
set_option maxHeartbeats 1200000 in
theorem ban63 : Removed atlas 71 2 3 := removed (C:=cv63) (by decide +kernel)
def cv64 : Cover := ⟨(.split 2 (.split 5 (.split 8 (.split 4 (.stop 5760 2497 3842 112263) (.stop 1280 5633 6084 11973)) (.stop 256 1 1346 21573)) (.stop 896 46977 61506 567363)) (.stop 512 2561 13251 58180)),
(.split 1 (.stop 0 1089 68 0) (.stop 0 4609 44867 18245)),
(.split 0 (.split 8 (.stop 0 962 69 0) (.stop 0 4417 3266 73988)) (.stop 320 1 4098 2437)),
(.split 2 (.stop 128 769 1794 1283) (.stop 4352 641 58178 4932)),
(.split 0 (.stop 0 129 514 388) (.stop 2240 1153 7427 36548)),
(.split 4 (.stop 0 1090 67 0) (.stop 256 1665 1090 43204)),
(.split 5 (.stop 0 2305 1410 4) (.stop 1 2627 2500 1)),
(.split 0 (.stop 0 385 898 899) (.stop 0 641 1602 8261))⟩
set_option maxHeartbeats 1200000 in
theorem ban64 : Removed atlas 72 3 3 := removed (C:=cv64) (by decide +kernel)
def cv65 : Cover := ⟨(.split 2 (.split 6 (.split 7 (.split 9 (.stop 0 65 66 0) (.stop 512 385 1859 43209)) (.stop 256 1 1346 21572)) (.stop 0 3073 4932 61510)) (.stop 512 2561 13251 58180)),
(.split 1 (.stop 0 1089 68 0) (.stop 0 4609 44867 18245)),
(.split 0 (.split 6 (.stop 384 897 3523 14788) (.stop 43136 13441 94786 585668)) (.stop 320 1 4098 2437)),
(.split 2 (.stop 128 769 1794 1283) (.stop 4352 641 58178 4932)),
(.split 0 (.stop 0 129 514 388) (.stop 2240 1153 7427 36548)),
(.split 4 (.stop 0 1090 67 0) (.stop 256 1665 1090 43204)),
(.split 7 (.stop 0 193 130 515) (.stop 832 257 29058 27395)),
(.split 0 (.stop 0 385 898 899) (.stop 0 641 1602 8261))⟩
set_option maxHeartbeats 1200000 in
theorem ban65 : Removed atlas 73 3 3 := removed (C:=cv65) (by decide +kernel)
def cv66 : Cover := ⟨(.split 2 (.split 7 (.split 4 (.stop 2176 769 1218 23238) (.split 9 (.stop 5440 1601 1541 93959) (.stop 28416 15617 14274 43204))) (.stop 640 1665 6595 34884)) (.stop 512 2561 13251 58180)),
(.split 1 (.stop 0 1089 68 0) (.stop 0 4609 44867 18245)),
(.split 7 (.stop 0 705 66 387) (.stop 1792 257 23235 1604)),
(.split 2 (.stop 128 769 1794 1283) (.stop 4352 641 58178 4932)),
(.split 0 (.stop 0 129 514 388) (.stop 2240 1153 7427 36548)),
(.split 4 (.stop 0 1090 67 0) (.stop 256 1665 1090 43204)),
(.split 9 (.stop 0 1090 67 0) (.stop 256 1665 1090 43204)),
(.split 0 (.stop 0 385 898 899) (.stop 0 641 1602 8261))⟩
set_option maxHeartbeats 1200000 in
theorem ban66 : Removed atlas 74 3 3 := removed (C:=cv66) (by decide +kernel)
def cv67 : Cover := ⟨(.split 1 (.split 2 (.split 4 (.stop 0 65 66 0) (.stop 1920 321 86473 1920)) (.stop 256 1793 13251 34884)) (.stop 2944 1665 16578 54852)),
(.split 1 (.split 2 (.stop 1728 3009 770 22403) (.stop 0 2498 21574 0)) (.stop 640 2625 25730 9924)),
(.split 4 (.stop 0 1 130 707) (.stop 128 385 3266 43204)),
(.split 9 (.stop 0 1 130 707) (.stop 384 129 3267 43204)),
(.split 2 (.stop 0 1281 962 707) (.stop 256 1793 4930 26563)),
(.split 5 (.stop 0 3393 1218 0) (.stop 832 257 16579 7428)),
(.split 1 (.stop 0 321 130 388) (.stop 5120 2561 114755 98116)),
(.split 0 (.stop 0 3905 3010 0) (.stop 256 1 1602 3268))⟩
set_option maxHeartbeats 1200000 in
theorem ban67 : Removed atlas 76 3 3 := removed (C:=cv67) (by decide +kernel)
def cv68 : Cover := ⟨(.split 1 (.split 2 (.split 4 (.stop 0 65 66 0) (.stop 1920 321 86473 1920)) (.stop 256 1793 13251 34884)) (.stop 2944 1665 16578 54852)),
(.split 1 (.split 2 (.stop 1728 3009 770 22403) (.stop 0 2498 21574 0)) (.stop 640 2625 25730 9924)),
(.split 4 (.stop 0 1 130 707) (.stop 128 385 3266 43204)),
(.split 5 (.stop 0 257 130 963) (.split 0 (.stop 5760 3521 2 35715) (.stop 14144 2945 3267 152197))),
(.split 2 (.stop 0 1281 962 707) (.stop 256 1793 4930 26563)),
(.split 9 (.stop 0 2241 1282 387) (.stop 448 2690 643 43205)),
(.split 1 (.stop 0 321 130 388) (.stop 5120 2561 114755 98116)),
(.split 0 (.stop 0 3905 3010 0) (.stop 256 1 1602 3268))⟩
set_option maxHeartbeats 1200000 in
theorem ban68 : Removed atlas 77 3 3 := removed (C:=cv68) (by decide +kernel)
def cv69 : Cover := ⟨(.split 24 (.split 2 (.split 4 (.stop 128 321 66 128) (.stop 1920 321 86473 1920)) (.stop 256 1793 13251 34884)) (.stop 896 961 2562 194630)),
(.split 14 (.stop 192 321 1090 192) (.split 1 (.stop 192 1025 258 4042) (.stop 2176 6145 25730 137224))),
(.split 4 (.stop 0 1 130 707) (.stop 128 385 3266 43204)),
(.split 19 (.stop 0 1473 1474 2819) (.split 0 (.split 7 (.stop 960 66 21574 960) (.stop 26880 60161 64834 12483)) (.stop 38336 11777 3268 385159))),
(.split 2 (.stop 0 1281 962 707) (.stop 256 1793 4930 26563)),
(.split 17 (.stop 0 3713 3586 4) (.stop 4352 1921 44866 154692)),
(.split 1 (.stop 0 321 130 388) (.stop 5120 2561 114755 98116)),
(.split 0 (.stop 0 3905 3010 0) (.stop 256 1 1602 3268))⟩
set_option maxHeartbeats 1200000 in
theorem ban69 : Removed atlas 78 1 3 := removed (C:=cv69) (by decide +kernel)
def cv70 : Cover := ⟨(.split 1 (.split 2 (.split 4 (.stop 0 65 66 0) (.stop 1920 321 86473 1920)) (.stop 256 1793 13251 34884)) (.stop 2944 1665 16578 54852)),
(.split 6 (.stop 0 65 1092 0) (.stop 0 4609 18242 44868)),
(.split 4 (.stop 0 1 130 707) (.stop 128 385 3266 43204)),
(.split 5 (.split 16 (.stop 320 897 14082 5763) (.stop 2816 257 2370 172997)) (.stop 320 1 4099 2436)),
(.split 2 (.stop 0 1281 962 707) (.stop 256 1793 4930 26563)),
(.split 12 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 1 (.stop 0 321 130 388) (.stop 5120 2561 114755 98116)),
(.split 0 (.stop 0 3905 3010 0) (.stop 256 1 1602 3268))⟩
set_option maxHeartbeats 1200000 in
theorem ban70 : Removed atlas 79 2 3 := removed (C:=cv70) (by decide +kernel)
def cv71 : Cover := ⟨(.split 1 (.split 2 (.split 4 (.stop 0 65 66 0) (.stop 1920 321 86473 1920)) (.stop 256 1793 13251 34884)) (.stop 2944 1665 16578 54852)),
(.split 5 (.stop 0 66 1091 0) (.stop 0 4609 18243 44869)),
(.split 4 (.stop 0 1 130 707) (.stop 128 385 3266 43204)),
(.split 8 (.stop 0 705 66 387) (.stop 1792 257 23235 1604)),
(.split 2 (.stop 0 1281 962 707) (.stop 256 1793 4930 26563)),
(.split 5 (.stop 0 1153 258 4) (.stop 704 257 12419 3268)),
(.split 1 (.stop 0 321 130 388) (.stop 5120 2561 114755 98116)),
(.split 0 (.stop 0 3905 3010 0) (.stop 256 1 1602 3268))⟩
set_option maxHeartbeats 1200000 in
theorem ban71 : Removed atlas 80 3 3 := removed (C:=cv71) (by decide +kernel)
def cv72 : Cover := ⟨(.split 0 (.split 3 (.split 4 (.stop 0 65 66 0) (.stop 128 3905 86472 128)) (.stop 256 1793 34883 13252)) (.stop 1280 1 16578 31557)),
(.split 21 (.stop 0 1 899 838) (.split 0 (.stop 10304 513 1154 64835) (.stop 1152 3777 195 54021))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 4 (.stop 0 1 130 707) (.stop 384 129 3267 43204)),
(.split 0 (.stop 0 321 130 388) (.stop 5120 2561 114755 98116)),
(.split 0 (.stop 0 3393 1218 0) (.stop 832 257 16579 7428)),
(.split 3 (.stop 0 1281 962 707) (.stop 256 1793 4930 26563)),
(.split 17 (.stop 0 5121 1986 195) (.stop 832 257 53187 29060))⟩
set_option maxHeartbeats 1200000 in
theorem ban72 : Removed atlas 81 0 3 := removed (C:=cv72) (by decide +kernel)
def cv73 : Cover := ⟨(.split 0 (.split 3 (.split 4 (.stop 0 65 66 0) (.stop 128 3905 86472 128)) (.stop 256 1793 34883 13252)) (.stop 1280 1 16578 31557)),
(.split 0 (.split 3 (.stop 1728 3009 22402 771) (.stop 0 2498 21573 0)) (.stop 640 2625 25731 9925)),
(.split 6 (.stop 0 257 130 963) (.split 1 (.stop 5760 3521 2 35715) (.stop 14144 2945 3267 152197))),
(.split 4 (.stop 0 1 130 707) (.stop 384 129 3267 43204)),
(.split 0 (.stop 0 321 130 388) (.stop 5120 2561 114755 98116)),
(.split 0 (.stop 0 3393 1218 0) (.stop 832 257 16579 7428)),
(.split 3 (.stop 0 1281 962 707) (.stop 256 1793 4930 26563)),
(.split 9 (.stop 0 2241 1282 387) (.stop 448 130 3203 43205))⟩
set_option maxHeartbeats 1200000 in
theorem ban73 : Removed atlas 82 3 3 := removed (C:=cv73) (by decide +kernel)
def cv74 : Cover := ⟨(.split 0 (.split 3 (.split 4 (.stop 0 65 66 0) (.stop 128 3905 86472 128)) (.stop 256 1793 34883 13252)) (.stop 1280 1 16578 31557)),
(.split 6 (.stop 0 65 1092 0) (.stop 0 4609 18242 44868)),
(.split 7 (.stop 0 705 66 387) (.stop 1792 257 23235 1604)),
(.split 4 (.stop 0 1 130 707) (.stop 384 129 3267 43204)),
(.split 0 (.stop 0 321 130 388) (.stop 5120 2561 114755 98116)),
(.split 0 (.stop 0 3393 1218 0) (.stop 832 257 16579 7428)),
(.split 3 (.stop 0 1281 962 707) (.stop 256 1793 4930 26563)),
(.split 5 (.stop 0 129 514 388) (.stop 2240 1153 7427 36548))⟩
set_option maxHeartbeats 1200000 in
theorem ban74 : Removed atlas 83 3 3 := removed (C:=cv74) (by decide +kernel)
def cv75 : Cover := ⟨(.split 0 (.split 3 (.split 4 (.stop 0 65 66 0) (.stop 128 3905 86472 128)) (.stop 256 1793 34883 13252)) (.stop 1280 1 16578 31557)),
(.split 5 (.stop 0 66 1091 0) (.stop 0 4609 18243 44869)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 4 (.stop 0 1 130 707) (.stop 384 129 3267 43204)),
(.split 0 (.stop 0 321 130 388) (.stop 5120 2561 114755 98116)),
(.split 0 (.stop 0 3393 1218 0) (.stop 832 257 16579 7428)),
(.split 3 (.stop 0 1281 962 707) (.stop 256 1793 4930 26563)),
(.split 17 (.stop 0 6849 3330 3) (.stop 256 1793 118083 91460))⟩
set_option maxHeartbeats 1200000 in
theorem ban75 : Removed atlas 84 0 3 := removed (C:=cv75) (by decide +kernel)
def cv76 : Cover := ⟨(.split 0 (.split 3 (.split 4 (.stop 0 65 66 0) (.stop 128 3905 86472 128)) (.stop 256 1793 34883 13252)) (.stop 1280 1 16578 31557)),
(.split 5 (.stop 0 66 1091 0) (.stop 0 4609 18243 44869)),
(.split 6 (.split 12 (.stop 256 1 1218 1732) (.stop 512 4097 1858 6083)) (.stop 320 1 4099 2436)),
(.split 4 (.stop 0 1 130 707) (.stop 384 129 3267 43204)),
(.split 0 (.stop 0 321 130 388) (.stop 5120 2561 114755 98116)),
(.split 0 (.stop 0 3393 1218 0) (.stop 832 257 16579 7428)),
(.split 3 (.stop 0 1281 962 707) (.stop 256 1793 4930 26563)),
(.split 21 (.stop 0 1409 1986 1220) (.stop 704 257 9923 37380))⟩
set_option maxHeartbeats 1200000 in
theorem ban76 : Removed atlas 84 1 3 := removed (C:=cv76) (by decide +kernel)
def cv77 : Cover := ⟨(.split 0 (.split 3 (.split 4 (.stop 0 65 66 0) (.stop 384 513 1858 43209)) (.stop 256 1 1346 21572)) (.stop 0 3073 4930 61508)),
(.split 3 (.split 9 (.stop 2240 1985 130 16387) (.stop 1536 1793 1218 43205)) (.stop 0 257 771 4103)),
(.split 6 (.stop 0 257 130 963) (.split 5 (.stop 2048 1473 55683 49028) (.split 7 (.stop 192 321 67 192) (.stop 128 961 195 10759)))),
(.split 0 (.stop 0 257 130 963) (.split 1 (.stop 2048 1473 55683 49028) (.split 2 (.stop 192 65 323 192) (.stop 256 577 450 10759)))),
(.split 3 (.stop 0 193 130 515) (.stop 832 257 29058 27395)),
(.split 4 (.stop 0 2241 1282 387) (.stop 448 2690 643 43205)),
(.split 0 (.stop 0 2305 1410 4) (.stop 1 2627 2500 1)),
(.split 9 (.stop 0 2241 1282 387) (.stop 448 130 3203 43205))⟩
set_option maxHeartbeats 1200000 in
theorem ban77 : Removed atlas 85 3 3 := removed (C:=cv77) (by decide +kernel)
def cv78 : Cover := ⟨(.split 0 (.split 7 (.split 4 (.stop 5632 6593 7618 9091) (.stop 384 513 1858 43209)) (.stop 4736 12929 13250 427588)) (.stop 0 3073 4930 61508)),
(.split 6 (.stop 0 65 1092 0) (.stop 0 4609 18242 44868)),
(.split 7 (.stop 0 705 66 387) (.stop 1792 257 23235 1604)),
(.split 0 (.stop 0 257 130 963) (.split 5 (.stop 2624 1281 258 22467) (.stop 14528 4865 2434 192965))),
(.split 3 (.stop 0 193 130 515) (.stop 832 257 29058 27395)),
(.split 4 (.stop 0 2241 1282 387) (.stop 448 2690 643 43205)),
(.split 0 (.stop 0 2305 1410 4) (.stop 1 2627 2500 1)),
(.split 5 (.stop 0 129 514 388) (.stop 2240 1153 7427 36548))⟩
set_option maxHeartbeats 1200000 in
theorem ban78 : Removed atlas 86 3 3 := removed (C:=cv78) (by decide +kernel)
def cv79 : Cover := ⟨(.split 0 (.split 9 (.stop 0 65 3139 0) (.stop 14336 15105 7106 43204)) (.stop 0 3073 4930 61508)),
(.split 5 (.stop 0 66 1091 0) (.stop 0 4609 18243 44869)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 8 (.stop 0 705 66 387) (.stop 1792 257 23235 1604)),
(.split 3 (.stop 0 193 130 515) (.stop 832 257 29058 27395)),
(.split 4 (.stop 0 2241 1282 387) (.stop 448 2690 643 43205)),
(.split 0 (.stop 0 2305 1410 4) (.stop 1 2627 2500 1)),
(.split 17 (.stop 0 6849 3330 3) (.stop 256 1793 118083 91460))⟩
set_option maxHeartbeats 1200000 in
theorem ban79 : Removed atlas 87 0 3 := removed (C:=cv79) (by decide +kernel)
def cv80 : Cover := ⟨(.split 1 (.split 8 (.split 4 (.stop 1984 2433 3522 9091) (.stop 512 385 1859 43208)) (.stop 4736 12929 13250 427587)) (.stop 0 3073 4931 61509)),
(.split 5 (.stop 0 66 1091 0) (.stop 0 4609 18243 44869)),
(.split 1 (.stop 0 257 130 963) (.split 6 (.stop 2624 1281 258 22467) (.stop 14528 4865 2434 192965))),
(.split 8 (.stop 0 705 66 387) (.stop 1792 257 23235 1604)),
(.split 1 (.stop 0 2305 1410 4) (.stop 1 2627 2500 1)),
(.split 5 (.stop 0 1153 258 4) (.stop 704 257 12419 3268)),
(.split 2 (.stop 0 193 130 515) (.stop 832 257 29058 27395)),
(.split 4 (.stop 0 2241 1282 387) (.stop 448 130 3203 43205))⟩
set_option maxHeartbeats 1200000 in
theorem ban80 : Removed atlas 89 3 3 := removed (C:=cv80) (by decide +kernel)
def rules : List (ℕ × ℕ × ℕ) := [(0,3,3),(1,3,3),(2,3,3),(3,3,3),(4,3,3),(5,3,3),(6,3,3),(7,3,3),(8,3,3),(9,3,3),(10,3,3),(11,3,3),(12,3,3),(13,3,3),(14,3,3),(15,3,3),(16,2,3),(17,3,3),(19,3,3),(20,3,3),(22,3,3),(23,3,3),(24,3,3),(25,3,3),(26,0,3),(27,3,3),(28,0,3),(29,3,3),(30,3,3),(31,3,3),(32,3,3),(34,3,3),(35,3,3),(36,3,3),(37,3,3),(38,3,3),(39,3,3),(40,3,3),(41,3,3),(42,3,3),(43,3,3),(44,3,3),(45,3,3),(46,3,3),(47,0,3),(47,2,3),(48,3,3),(50,3,3),(51,3,3),(52,3,3),(53,1,3),(54,3,3),(55,3,3),(56,1,3),(57,3,3),(59,3,3),(60,3,3),(61,3,3),(65,3,3),(66,3,3),(67,3,3),(69,3,3),(70,3,3),(71,2,3),(72,3,3),(73,3,3),(74,3,3),(76,3,3),(77,3,3),(78,1,3),(79,2,3),(80,3,3),(81,0,3),(82,3,3),(83,3,3),(84,0,3),(84,1,3),(85,3,3),(86,3,3),(87,0,3),(89,3,3)]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem banned : Banned atlas rules :=
  Banned.extend ban0 <|
  Banned.extend ban1 <|
  Banned.extend ban2 <|
  Banned.extend ban3 <|
  Banned.extend ban4 <|
  Banned.extend ban5 <|
  Banned.extend ban6 <|
  Banned.extend ban7 <|
  Banned.extend ban8 <|
  Banned.extend ban9 <|
  Banned.extend ban10 <|
  Banned.extend ban11 <|
  Banned.extend ban12 <|
  Banned.extend ban13 <|
  Banned.extend ban14 <|
  Banned.extend ban15 <|
  Banned.extend ban16 <|
  Banned.extend ban17 <|
  Banned.extend ban18 <|
  Banned.extend ban19 <|
  Banned.extend ban20 <|
  Banned.extend ban21 <|
  Banned.extend ban22 <|
  Banned.extend ban23 <|
  Banned.extend ban24 <|
  Banned.extend ban25 <|
  Banned.extend ban26 <|
  Banned.extend ban27 <|
  Banned.extend ban28 <|
  Banned.extend ban29 <|
  Banned.extend ban30 <|
  Banned.extend ban31 <|
  Banned.extend ban32 <|
  Banned.extend ban33 <|
  Banned.extend ban34 <|
  Banned.extend ban35 <|
  Banned.extend ban36 <|
  Banned.extend ban37 <|
  Banned.extend ban38 <|
  Banned.extend ban39 <|
  Banned.extend ban40 <|
  Banned.extend ban41 <|
  Banned.extend ban42 <|
  Banned.extend ban43 <|
  Banned.extend ban44 <|
  Banned.extend ban45 <|
  Banned.extend ban46 <|
  Banned.extend ban47 <|
  Banned.extend ban48 <|
  Banned.extend ban49 <|
  Banned.extend ban50 <|
  Banned.extend ban51 <|
  Banned.extend ban52 <|
  Banned.extend ban53 <|
  Banned.extend ban54 <|
  Banned.extend ban55 <|
  Banned.extend ban56 <|
  Banned.extend ban57 <|
  Banned.extend ban58 <|
  Banned.extend ban59 <|
  Banned.extend ban60 <|
  Banned.extend ban61 <|
  Banned.extend ban62 <|
  Banned.extend ban63 <|
  Banned.extend ban64 <|
  Banned.extend ban65 <|
  Banned.extend ban66 <|
  Banned.extend ban67 <|
  Banned.extend ban68 <|
  Banned.extend ban69 <|
  Banned.extend ban70 <|
  Banned.extend ban71 <|
  Banned.extend ban72 <|
  Banned.extend ban73 <|
  Banned.extend ban74 <|
  Banned.extend ban75 <|
  Banned.extend ban76 <|
  Banned.extend ban77 <|
  Banned.extend ban78 <|
  Banned.extend ban79 <|
  Banned.extend ban80 <|
  (fun _ h => False.elim (List.not_mem_nil h))

def mark (q : ℕ) (d : Fin 3) : Mark :=
  match 3*q+d.val with
  | 48 => ⟨0,⟨2,5,3⟩,⟨-6,-1,6⟩⟩
  | 65 => ⟨0,⟨-1,-1,-6⟩,⟨-6,-1,1⟩⟩
  | 80 => ⟨0,⟨2,5,-3⟩,⟨-6,-1,-6⟩⟩
  | 100 => ⟨0,⟨-1,-1,6⟩,⟨-6,-1,-1⟩⟩
  | 148 => ⟨0,⟨2,2,-3⟩,⟨-6,-1,-5⟩⟩
  | 176 => ⟨0,⟨2,2,3⟩,⟨-6,-1,5⟩⟩
  | 191 => ⟨0,⟨-1,-4,0⟩,⟨-5,1,-6⟩⟩
  | 234 => ⟨0,⟨5,2,-3⟩,⟨-5,4,-6⟩⟩
  | 244 => ⟨0,⟨5,2,3⟩,⟨-5,4,6⟩⟩
  | 271 => ⟨0,⟨-4,-1,0⟩,⟨-1,3,-6⟩⟩
  | _ => ⟨0,⟨0,0,0⟩,⟨0,0,0⟩⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 20000000 in
theorem checked : ∀ q : Fin atlas.size, ∀ d e : Fin 3, Test atlas rules mark q.val d e := by
  decide +kernel

theorem cone (three : Three) {n : ℕ} (hn : n%16=10) {t : ℤ} (ht : Shift t)
    (large : 25000000≤n) (sp : Split (6*(n:ℤ)-t^2)) : Cone n t :=
  Checked.cone (A:=atlas) (rs:=rules) (lab:=mark) ⟨verified,banned,checked⟩
    three hn ht large (fun _ f => initial sp f)
#print axioms cone
end Fan.Sieve.P13
end PowerEight
