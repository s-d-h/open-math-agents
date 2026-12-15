import Def11Core
namespace PowerEight

namespace Fan.Sieve.P19
def R1 : Mat := ⟨⟨-18,1,-6⟩,⟨1,-18,-6⟩,⟨-6,-6,17⟩⟩
def R2 : Mat := ⟨⟨-18,1,6⟩,⟨1,-18,6⟩,⟨6,6,17⟩⟩
def R3 : Mat := ⟨⟨-17,-6,-6⟩,⟨6,1,-18⟩,⟨6,-18,1⟩⟩
def R4 : Mat := ⟨⟨-17,-6,6⟩,⟨6,1,18⟩,⟨-6,18,1⟩⟩
def R5 : Mat := ⟨⟨-17,6,-6⟩,⟨-6,1,18⟩,⟨6,18,1⟩⟩
def R6 : Mat := ⟨⟨-17,6,6⟩,⟨-6,1,-18⟩,⟨-6,-18,1⟩⟩
def R7 : Mat := ⟨⟨-15,10,-6⟩,⟨10,6,-15⟩,⟨-6,-15,-10⟩⟩
def R8 : Mat := ⟨⟨-15,10,6⟩,⟨10,6,15⟩,⟨6,15,-10⟩⟩
def R9 : Mat := ⟨⟨-6,-17,-6⟩,⟨1,6,-18⟩,⟨18,-6,-1⟩⟩
def R10 : Mat := ⟨⟨-6,-17,6⟩,⟨1,6,18⟩,⟨-18,6,-1⟩⟩
def R11 : Mat := ⟨⟨-6,10,-15⟩,⟨10,15,6⟩,⟨15,-6,-10⟩⟩
def R12 : Mat := ⟨⟨-6,10,15⟩,⟨10,15,-6⟩,⟨-15,6,-10⟩⟩
def R13 : Mat := ⟨⟨1,-6,-18⟩,⟨6,-17,6⟩,⟨-18,-6,1⟩⟩
def R14 : Mat := ⟨⟨1,-6,18⟩,⟨6,-17,-6⟩,⟨18,6,1⟩⟩
def R15 : Mat := ⟨⟨1,18,-6⟩,⟨18,1,6⟩,⟨6,-6,-17⟩⟩
def R16 : Mat := ⟨⟨1,18,6⟩,⟨18,1,-6⟩,⟨-6,6,-17⟩⟩
def R17 : Mat := ⟨⟨6,10,-15⟩,⟨10,-15,-6⟩,⟨-15,-6,-10⟩⟩
def R18 : Mat := ⟨⟨6,10,15⟩,⟨10,-15,6⟩,⟨15,6,-10⟩⟩
def R19 : Mat := ⟨⟨10,-6,-15⟩,⟨15,10,6⟩,⟨6,-15,10⟩⟩
def R20 : Mat := ⟨⟨10,-6,15⟩,⟨15,10,-6⟩,⟨-6,15,10⟩⟩
def keys : List Entry := [
⟨⟨1,18,0⟩,R1,R2,(fun i => if i.val=0 then 160 else if i.val=1 then 114 else 186),(fun i => if i.val=0 then 14 else if i.val=1 then 12 else 5)⟩,
⟨⟨-42,-6,125⟩,R1,R3,(fun i => if i.val=0 then 122 else if i.val=1 then 123 else 189),(fun i => if i.val=0 then 14 else if i.val=1 then 3 else 9)⟩,
⟨⟨-6,42,25⟩,R1,R4,(fun i => if i.val=0 then 97 else if i.val=1 then 117 else 179),(fun i => if i.val=0 then 9 else if i.val=1 then 4 else 17)⟩,
⟨⟨30,-6,-91⟩,R1,R5,(fun i => if i.val=0 then 52 else if i.val=1 then 113 else 183),(fun i => if i.val=0 then 8 else if i.val=1 then 11 else 2)⟩,
⟨⟨6,30,-13⟩,R1,R6,(fun i => if i.val=0 then 152 else if i.val=1 then 120 else 161),(fun i => if i.val=0 then 4 else if i.val=1 then 6 else 4)⟩,
⟨⟨18,-6,-55⟩,R1,R7,(fun i => if i.val=0 then 68 else if i.val=1 then 116 else 36),(fun i => if i.val=0 then 10 else if i.val=1 then 11 else 12)⟩,
⟨⟨2,6,-5⟩,R1,R8,(fun i => if i.val=0 then 110 else if i.val=1 then 99 else 111),(fun i => if i.val=0 then 6 else if i.val=1 then 11 else 10)⟩,
⟨⟨-9,-6,26⟩,R1,R9,(fun i => if i.val=0 then 173 else if i.val=1 then 118 else 98),(fun i => if i.val=0 then 13 else if i.val=1 then 1 else 8)⟩,
⟨⟨-4,6,13⟩,R1,R10,(fun i => if i.val=0 then 185 else if i.val=1 then 115 else 153),(fun i => if i.val=0 then 6 else if i.val=1 then 9 else 6)⟩,
⟨⟨15,-78,-58⟩,R1,R11,(fun i => if i.val=0 then 17 else if i.val=1 then 72 else 134),(fun i => if i.val=0 then 18 else if i.val=1 then 10 else 17)⟩,
⟨⟨25,102,-58⟩,R1,R12,(fun i => if i.val=0 then 83 else if i.val=1 then 112 else 18),(fun i => if i.val=0 then 9 else if i.val=1 then 10 else 12)⟩,
⟨⟨-54,-330,107⟩,R1,R13,(fun i => if i.val=0 then 143 else if i.val=1 then 119 else 53),(fun i => if i.val=0 then 10 else if i.val=1 then 14 else 1)⟩,
⟨⟨-18,318,107⟩,R1,R14,(fun i => if i.val=0 then 189 else if i.val=1 then 122 else 123),(fun i => if i.val=0 then 11 else if i.val=1 then 15 else 10)⟩,
⟨⟨102,-114,-325⟩,R1,R15,(fun i => if i.val=0 then 178 else if i.val=1 then 86 else 174),(fun i => if i.val=0 then 12 else if i.val=1 then 9 else 11)⟩,
⟨⟨114,102,-325⟩,R1,R16,(fun i => if i.val=0 then 182 else if i.val=1 then 41 else 144),(fun i => if i.val=0 then 10 else if i.val=1 then 2 else 6)⟩,
⟨⟨15,-102,-62⟩,R1,R17,(fun i => if i.val=0 then 187 else if i.val=1 then 121 else 188),(fun i => if i.val=0 then 17 else if i.val=1 then 18 else 2)⟩,
⟨⟨25,78,-62⟩,R1,R18,(fun i => if i.val=0 then 133 else if i.val=1 then 6 else 84),(fun i => if i.val=0 then 2 else if i.val=1 then 3 else 4)⟩,
⟨⟨-51,-330,98⟩,R1,R19,(fun i => if i.val=0 then 167 else if i.val=1 then 24 else 69),(fun i => if i.val=0 then 15 else if i.val=1 then 15 else 5)⟩,
⟨⟨-3,30,14⟩,R1,R20,(fun i => if i.val=0 then 35 else if i.val=1 then 57 else 168),(fun i => if i.val=0 then 16 else if i.val=1 then 3 else 10)⟩,
⟨⟨6,-42,25⟩,R2,R3,(fun i => if i.val=0 then 115 else if i.val=1 then 153 else 185),(fun i => if i.val=0 then 10 else if i.val=1 then 13 else 13)⟩,
⟨⟨42,6,125⟩,R2,R4,(fun i => if i.val=0 then 90 else if i.val=1 then 147 else 176),(fun i => if i.val=0 then 15 else if i.val=1 then 16 else 5)⟩,
⟨⟨-6,-30,-13⟩,R2,R5,(fun i => if i.val=0 then 45 else if i.val=1 then 135 else 180),(fun i => if i.val=0 then 14 else if i.val=1 then 9 else 12)⟩,
⟨⟨-30,6,-91⟩,R2,R6,(fun i => if i.val=0 then 145 else if i.val=1 then 150 else 158),(fun i => if i.val=0 then 10 else if i.val=1 then 4 else 6)⟩,
⟨⟨-2,-6,-5⟩,R2,R7,(fun i => if i.val=0 then 61 else if i.val=1 then 146 else 33),(fun i => if i.val=0 then 17 else if i.val=1 then 8 else 3)⟩,
⟨⟨-18,6,-55⟩,R2,R8,(fun i => if i.val=0 then 103 else if i.val=1 then 102 else 108),(fun i => if i.val=0 then 8 else if i.val=1 then 14 else 8)⟩,
⟨⟨4,-6,13⟩,R2,R9,(fun i => if i.val=0 then 155 else if i.val=1 then 148 else 95),(fun i => if i.val=0 then 1 else if i.val=1 then 12 else 5)⟩,
⟨⟨9,6,26⟩,R2,R10,(fun i => if i.val=0 then 158 else if i.val=1 then 145 else 150),(fun i => if i.val=0 then 10 else if i.val=1 then 4 else 13)⟩,
⟨⟨-25,-102,-58⟩,R2,R11,(fun i => if i.val=0 then 10 else if i.val=1 then 75 else 131),(fun i => if i.val=0 then 16 else if i.val=1 then 2 else 9)⟩,
⟨⟨-15,78,-58⟩,R2,R12,(fun i => if i.val=0 then 76 else if i.val=1 then 125 else 15),(fun i => if i.val=0 then 14 else if i.val=1 then 8 else 2)⟩,
⟨⟨18,-318,107⟩,R2,R13,(fun i => if i.val=0 then 136 else if i.val=1 then 149 else 50),(fun i => if i.val=0 then 14 else if i.val=1 then 17 else 4)⟩,
⟨⟨54,330,107⟩,R2,R14,(fun i => if i.val=0 then 161 else if i.val=1 then 152 else 120),(fun i => if i.val=0 then 8 else if i.val=1 then 8 else 12)⟩,
⟨⟨-114,-102,-325⟩,R2,R15,(fun i => if i.val=0 then 156 else if i.val=1 then 89 else 171),(fun i => if i.val=0 then 15 else if i.val=1 then 11 else 6)⟩,
⟨⟨-102,114,-325⟩,R2,R16,(fun i => if i.val=0 then 157 else if i.val=1 then 44 else 141),(fun i => if i.val=0 then 3 else if i.val=1 then 13 else 7)⟩,
⟨⟨-25,-78,-62⟩,R2,R17,(fun i => if i.val=0 then 159 else if i.val=1 then 151 else 184),(fun i => if i.val=0 then 11 else if i.val=1 then 12 else 1)⟩,
⟨⟨-15,102,-62⟩,R2,R18,(fun i => if i.val=0 then 126 else if i.val=1 then 9 else 81),(fun i => if i.val=0 then 6 else if i.val=1 then 14 else 16)⟩,
⟨⟨3,-30,14⟩,R2,R19,(fun i => if i.val=0 then 154 else if i.val=1 then 27 else 66),(fun i => if i.val=0 then 2 else if i.val=1 then 15 else 10)⟩,
⟨⟨51,330,98⟩,R2,R20,(fun i => if i.val=0 then 28 else if i.val=1 then 60 else 165),(fun i => if i.val=0 then 10 else if i.val=1 then 13 else 14)⟩,
⟨⟨-6,17,0⟩,R3,R4,(fun i => if i.val=0 then 86 else if i.val=1 then 174 else 178),(fun i => if i.val=0 then 8 else if i.val=1 then 14 else 17)⟩,
⟨⟨6,0,-17⟩,R3,R5,(fun i => if i.val=0 then 41 else if i.val=1 then 144 else 182),(fun i => if i.val=0 then 13 else if i.val=1 then 1 else 8)⟩,
⟨⟨0,1,-1⟩,R3,R6,(fun i => if i.val=0 then 114 else if i.val=1 then 186 else 160),(fun i => if i.val=0 then 7 else if i.val=1 then 14 else 5)⟩,
⟨⟨24,-3,-65⟩,R3,R7,(fun i => if i.val=0 then 57 else if i.val=1 then 168 else 35),(fun i => if i.val=0 then 16 else if i.val=1 then 9 else 3)⟩,
⟨⟨6,48,-65⟩,R3,R8,(fun i => if i.val=0 then 99 else if i.val=1 then 111 else 110),(fun i => if i.val=0 then 2 else if i.val=1 then 7 else 8)⟩,
⟨⟨-6,-6,23⟩,R3,R9,(fun i => if i.val=0 then 117 else if i.val=1 then 179 else 97),(fun i => if i.val=0 then 15 else if i.val=1 then 2 else 10)⟩,
⟨⟨-6,6,11⟩,R3,R10,(fun i => if i.val=0 then 120 else if i.val=1 then 161 else 152),(fun i => if i.val=0 then 13 else if i.val=1 then 15 else 15)⟩,
⟨⟨150,-219,-206⟩,R3,R11,(fun i => if i.val=0 then 6 else if i.val=1 then 84 else 133),(fun i => if i.val=0 then 5 else if i.val=1 then 13 else 16)⟩,
⟨⟨-30,291,-206⟩,R3,R12,(fun i => if i.val=0 then 72 else if i.val=1 then 134 else 17),(fun i => if i.val=0 then 15 else if i.val=1 then 16 else 8)⟩,
⟨⟨6,-26,9⟩,R3,R13,(fun i => if i.val=0 then 113 else if i.val=1 then 183 else 52),(fun i => if i.val=0 then 7 else if i.val=1 then 3 else 12)⟩,
⟨⟨-12,25,9⟩,R3,R14,(fun i => if i.val=0 then 123 else if i.val=1 then 189 else 122),(fun i => if i.val=0 then 14 else if i.val=1 then 4 else 2)⟩,
⟨⟨12,-9,-25⟩,R3,R15,(fun i => if i.val=0 then 118 else if i.val=1 then 98 else 173),(fun i => if i.val=0 then 18 else if i.val=1 then 11 else 6)⟩,
⟨⟨6,8,-25⟩,R3,R16,(fun i => if i.val=0 then 119 else if i.val=1 then 53 else 143),(fun i => if i.val=0 then 7 else if i.val=1 then 10 else 5)⟩,
⟨⟨150,-291,-134⟩,R3,R17,(fun i => if i.val=0 then 121 else if i.val=1 then 188 else 187),(fun i => if i.val=0 then 11 else if i.val=1 then 16 else 3)⟩,
⟨⟨-30,219,-134⟩,R3,R18,(fun i => if i.val=0 then 112 else if i.val=1 then 18 else 83),(fun i => if i.val=0 then 15 else if i.val=1 then 18 else 4)⟩,
⟨⟨6,-35,18⟩,R3,R19,(fun i => if i.val=0 then 116 else if i.val=1 then 36 else 68),(fun i => if i.val=0 then 14 else if i.val=1 then 17 else 11)⟩,
⟨⟨-42,65,54⟩,R3,R20,(fun i => if i.val=0 then 24 else if i.val=1 then 69 else 167),(fun i => if i.val=0 then 18 else if i.val=1 then 6 else 18)⟩,
⟨⟨0,-1,-1⟩,R4,R5,(fun i => if i.val=0 then 39 else if i.val=1 then 138 else 175),(fun i => if i.val=0 then 16 else if i.val=1 then 15 else 16)⟩,
⟨⟨-6,0,-17⟩,R4,R6,(fun i => if i.val=0 then 89 else if i.val=1 then 171 else 156),(fun i => if i.val=0 then 14 else if i.val=1 then 18 else 7)⟩,
⟨⟨-6,-48,-65⟩,R4,R7,(fun i => if i.val=0 then 55 else if i.val=1 then 162 else 31),(fun i => if i.val=0 then 8 else if i.val=1 then 9 else 14)⟩,
⟨⟨-24,3,-65⟩,R4,R8,(fun i => if i.val=0 then 85 else if i.val=1 then 105 else 106),(fun i => if i.val=0 then 13 else if i.val=1 then 11 else 7)⟩,
⟨⟨6,-6,11⟩,R4,R9,(fun i => if i.val=0 then 92 else if i.val=1 then 169 else 93),(fun i => if i.val=0 then 8 else if i.val=1 then 9 else 11)⟩,
⟨⟨6,6,23⟩,R4,R10,(fun i => if i.val=0 then 95 else if i.val=1 then 155 else 148),(fun i => if i.val=0 then 5 else if i.val=1 then 1 else 12)⟩,
⟨⟨30,-291,-206⟩,R4,R11,(fun i => if i.val=0 then 4 else if i.val=1 then 78 else 129),(fun i => if i.val=0 then 2 else if i.val=1 then 17 else 17)⟩,
⟨⟨-150,219,-206⟩,R4,R12,(fun i => if i.val=0 then 70 else if i.val=1 then 128 else 13),(fun i => if i.val=0 then 9 else if i.val=1 then 14 else 8)⟩,
⟨⟨12,-25,9⟩,R4,R13,(fun i => if i.val=0 then 88 else if i.val=1 then 170 else 48),(fun i => if i.val=0 then 4 else if i.val=1 then 18 else 16)⟩,
⟨⟨-6,26,9⟩,R4,R14,(fun i => if i.val=0 then 98 else if i.val=1 then 173 else 118),(fun i => if i.val=0 then 11 else if i.val=1 then 6 else 18)⟩,
⟨⟨-6,-8,-25⟩,R4,R15,(fun i => if i.val=0 then 93 else if i.val=1 then 92 else 169),(fun i => if i.val=0 then 8 else if i.val=1 then 11 else 10)⟩,
⟨⟨-12,9,-25⟩,R4,R16,(fun i => if i.val=0 then 94 else if i.val=1 then 47 else 139),(fun i => if i.val=0 then 16 else if i.val=1 then 16 else 5)⟩,
⟨⟨30,-219,-134⟩,R4,R17,(fun i => if i.val=0 then 96 else if i.val=1 then 172 else 177),(fun i => if i.val=0 then 8 else if i.val=1 then 6 else 4)⟩,
⟨⟨-150,291,-134⟩,R4,R18,(fun i => if i.val=0 then 87 else if i.val=1 then 12 else 79),(fun i => if i.val=0 then 6 else if i.val=1 then 7 else 5)⟩,
⟨⟨42,-65,54⟩,R4,R19,(fun i => if i.val=0 then 91 else if i.val=1 then 30 else 64),(fun i => if i.val=0 then 1 else if i.val=1 then 9 else 18)⟩,
⟨⟨-6,35,18⟩,R4,R20,(fun i => if i.val=0 then 22 else if i.val=1 then 63 else 163),(fun i => if i.val=0 then 13 else if i.val=1 then 15 else 5)⟩,
⟨⟨6,17,0⟩,R5,R6,(fun i => if i.val=0 then 44 else if i.val=1 then 141 else 157),(fun i => if i.val=0 then 18 else if i.val=1 then 17 else 10)⟩,
⟨⟨6,-3,-20⟩,R5,R7,(fun i => if i.val=0 then 37 else if i.val=1 then 137 else 32),(fun i => if i.val=0 then 6 else if i.val=1 then 3 else 1)⟩,
⟨⟨6,12,-5⟩,R5,R8,(fun i => if i.val=0 then 40 else if i.val=1 then 101 else 107),(fun i => if i.val=0 then 8 else if i.val=1 then 6 else 4)⟩,
⟨⟨-138,-66,325⟩,R5,R9,(fun i => if i.val=0 then 47 else if i.val=1 then 139 else 94),(fun i => if i.val=0 then 7 else if i.val=1 then 1 else 7)⟩,
⟨⟨-66,138,325⟩,R5,R10,(fun i => if i.val=0 then 50 else if i.val=1 then 136 else 149),(fun i => if i.val=0 then 11 else if i.val=1 then 10 else 4)⟩,
⟨⟨-30,-219,-134⟩,R5,R11,(fun i => if i.val=0 then 1 else if i.val=1 then 74 else 130),(fun i => if i.val=0 then 12 else if i.val=1 then 2 else 12)⟩,
⟨⟨150,291,-134⟩,R5,R12,(fun i => if i.val=0 then 38 else if i.val=1 then 124 else 14),(fun i => if i.val=0 then 2 else if i.val=1 then 17 else 6)⟩,
⟨⟨-6,-13,4⟩,R5,R13,(fun i => if i.val=0 then 43 else if i.val=1 then 140 else 49),(fun i => if i.val=0 then 13 else if i.val=1 then 13 else 6)⟩,
⟨⟨6,25,8⟩,R5,R14,(fun i => if i.val=0 then 53 else if i.val=1 then 143 else 119),(fun i => if i.val=0 then 9 else if i.val=1 then 14 else 12)⟩,
⟨⟨6,-9,-26⟩,R5,R15,(fun i => if i.val=0 then 48 else if i.val=1 then 88 else 170),(fun i => if i.val=0 then 16 else if i.val=1 then 4 else 18)⟩,
⟨⟨6,4,-13⟩,R5,R16,(fun i => if i.val=0 then 49 else if i.val=1 then 43 else 140),(fun i => if i.val=0 then 13 else if i.val=1 then 6 else 6)⟩,
⟨⟨-30,-291,-206⟩,R5,R17,(fun i => if i.val=0 then 51 else if i.val=1 then 142 else 181),(fun i => if i.val=0 then 13 else if i.val=1 then 8 else 2)⟩,
⟨⟨150,219,-206⟩,R5,R18,(fun i => if i.val=0 then 42 else if i.val=1 then 8 else 80),(fun i => if i.val=0 then 17 else if i.val=1 then 17 else 17)⟩,
⟨⟨-6,-15,2⟩,R5,R19,(fun i => if i.val=0 then 46 else if i.val=1 then 26 else 65),(fun i => if i.val=0 then 6 else if i.val=1 then 13 else 6)⟩,
⟨⟨18,65,14⟩,R5,R20,(fun i => if i.val=0 then 19 else if i.val=1 then 59 else 164),(fun i => if i.val=0 then 1 else if i.val=1 then 18 else 13)⟩,
⟨⟨-6,-12,-5⟩,R6,R7,(fun i => if i.val=0 then 60 else if i.val=1 then 165 else 28),(fun i => if i.val=0 then 12 else if i.val=1 then 10 else 18)⟩,
⟨⟨-6,3,-20⟩,R6,R8,(fun i => if i.val=0 then 102 else if i.val=1 then 108 else 103),(fun i => if i.val=0 then 15 else if i.val=1 then 14 else 14)⟩,
⟨⟨66,-138,325⟩,R6,R9,(fun i => if i.val=0 then 147 else if i.val=1 then 176 else 90),(fun i => if i.val=0 then 1 else if i.val=1 then 11 else 14)⟩,
⟨⟨138,66,325⟩,R6,R10,(fun i => if i.val=0 then 150 else if i.val=1 then 158 else 145),(fun i => if i.val=0 then 5 else if i.val=1 then 17 else 3)⟩,
⟨⟨-150,-291,-134⟩,R6,R11,(fun i => if i.val=0 then 9 else if i.val=1 then 81 else 126),(fun i => if i.val=0 then 2 else if i.val=1 then 5 else 9)⟩,
⟨⟨30,219,-134⟩,R6,R12,(fun i => if i.val=0 then 75 else if i.val=1 then 131 else 10),(fun i => if i.val=0 then 16 else if i.val=1 then 15 else 14)⟩,
⟨⟨-6,-25,8⟩,R6,R13,(fun i => if i.val=0 then 135 else if i.val=1 then 180 else 45),(fun i => if i.val=0 then 10 else if i.val=1 then 7 else 5)⟩,
⟨⟨6,13,4⟩,R6,R14,(fun i => if i.val=0 then 153 else if i.val=1 then 185 else 115),(fun i => if i.val=0 then 13 else if i.val=1 then 13 else 10)⟩,
⟨⟨-6,-4,-13⟩,R6,R15,(fun i => if i.val=0 then 148 else if i.val=1 then 95 else 155),(fun i => if i.val=0 then 12 else if i.val=1 then 5 else 1)⟩,
⟨⟨-6,9,-26⟩,R6,R16,(fun i => if i.val=0 then 149 else if i.val=1 then 50 else 136),(fun i => if i.val=0 then 1 else if i.val=1 then 17 else 12)⟩,
⟨⟨-150,-219,-206⟩,R6,R17,(fun i => if i.val=0 then 151 else if i.val=1 then 184 else 159),(fun i => if i.val=0 then 18 else if i.val=1 then 11 else 7)⟩,
⟨⟨30,291,-206⟩,R6,R18,(fun i => if i.val=0 then 125 else if i.val=1 then 15 else 76),(fun i => if i.val=0 then 7 else if i.val=1 then 16 else 17)⟩,
⟨⟨-18,-65,14⟩,R6,R19,(fun i => if i.val=0 then 146 else if i.val=1 then 33 else 61),(fun i => if i.val=0 then 6 else if i.val=1 then 7 else 8)⟩,
⟨⟨6,15,2⟩,R6,R20,(fun i => if i.val=0 then 27 else if i.val=1 then 66 else 154),(fun i => if i.val=0 then 1 else if i.val=1 then 7 else 9)⟩,
⟨⟨2,3,0⟩,R7,R8,(fun i => if i.val=0 then 56 else if i.val=1 then 104 else 23),(fun i => if i.val=0 then 5 else if i.val=1 then 7 else 13)⟩,
⟨⟨-18,-6,35⟩,R7,R9,(fun i => if i.val=0 then 63 else if i.val=1 then 163 else 22),(fun i => if i.val=0 then 4 else if i.val=1 then 14 else 6)⟩,
⟨⟨-2,6,15⟩,R7,R10,(fun i => if i.val=0 then 66 else if i.val=1 then 154 else 27),(fun i => if i.val=0 then 12 else if i.val=1 then 10 else 18)⟩,
⟨⟨-10,-21,-10⟩,R7,R11,(fun i => if i.val=0 then 2 else if i.val=1 then 77 else 25),(fun i => if i.val=0 then 18 else if i.val=1 then 18 else 1)⟩,
⟨⟨70,87,-30⟩,R7,R12,(fun i => if i.val=0 then 54 else if i.val=1 then 127 else 0),(fun i => if i.val=0 then 4 else if i.val=1 then 1 else 4)⟩,
⟨⟨-54,-69,20⟩,R7,R13,(fun i => if i.val=0 then 59 else if i.val=1 then 164 else 19),(fun i => if i.val=0 then 12 else if i.val=1 then 15 else 7)⟩,
⟨⟨18,33,10⟩,R7,R14,(fun i => if i.val=0 then 69 else if i.val=1 then 167 else 24),(fun i => if i.val=0 then 2 else if i.val=1 then 6 else 6)⟩,
⟨⟨6,-12,-35⟩,R7,R15,(fun i => if i.val=0 then 64 else if i.val=1 then 91 else 30),(fun i => if i.val=0 then 4 else if i.val=1 then 15 else 2)⟩,
⟨⟨6,3,-10⟩,R7,R16,(fun i => if i.val=0 then 65 else if i.val=1 then 46 else 26),(fun i => if i.val=0 then 10 else if i.val=1 then 10 else 9)⟩,
⟨⟨-30,-87,-70⟩,R7,R17,(fun i => if i.val=0 then 67 else if i.val=1 then 166 else 34),(fun i => if i.val=0 then 6 else if i.val=1 then 14 else 10)⟩,
⟨⟨10,9,-10⟩,R7,R18,(fun i => if i.val=0 then 58 else if i.val=1 then 11 else 21),(fun i => if i.val=0 then 8 else if i.val=1 then 15 else 11)⟩,
⟨⟨-186,-285,-10⟩,R7,R19,(fun i => if i.val=0 then 62 else if i.val=1 then 29 else 20),(fun i => if i.val=0 then 2 else if i.val=1 then 18 else 3)⟩,
⟨⟨114,165,-10⟩,R7,R20,(fun i => if i.val=0 then 20 else if i.val=1 then 62 else 29),(fun i => if i.val=0 then 2 else if i.val=1 then 14 else 12)⟩,
⟨⟨2,-6,15⟩,R8,R9,(fun i => if i.val=0 then 105 else if i.val=1 then 106 else 85),(fun i => if i.val=0 then 2 else if i.val=1 then 3 else 11)⟩,
⟨⟨18,6,35⟩,R8,R10,(fun i => if i.val=0 then 108 else if i.val=1 then 103 else 102),(fun i => if i.val=0 then 14 else if i.val=1 then 14 else 15)⟩,
⟨⟨-70,-87,-30⟩,R8,R11,(fun i => if i.val=0 then 5 else if i.val=1 then 71 else 100),(fun i => if i.val=0 then 13 else if i.val=1 then 2 else 2)⟩,
⟨⟨10,21,-10⟩,R8,R12,(fun i => if i.val=0 then 71 else if i.val=1 then 100 else 5),(fun i => if i.val=0 then 12 else if i.val=1 then 12 else 2)⟩,
⟨⟨-18,-33,10⟩,R8,R13,(fun i => if i.val=0 then 101 else if i.val=1 then 107 else 40),(fun i => if i.val=0 then 14 else if i.val=1 then 3 else 6)⟩,
⟨⟨54,69,20⟩,R8,R14,(fun i => if i.val=0 then 111 else if i.val=1 then 110 else 99),(fun i => if i.val=0 then 5 else if i.val=1 then 3 else 15)⟩,
⟨⟨-6,-3,-10⟩,R8,R15,(fun i => if i.val=0 then 106 else if i.val=1 then 85 else 105),(fun i => if i.val=0 then 14 else if i.val=1 then 7 else 3)⟩,
⟨⟨-6,12,-35⟩,R8,R16,(fun i => if i.val=0 then 107 else if i.val=1 then 40 else 101),(fun i => if i.val=0 then 2 else if i.val=1 then 4 else 3)⟩,
⟨⟨-10,-9,-10⟩,R8,R17,(fun i => if i.val=0 then 109 else if i.val=1 then 109 else 109),(fun i => if i.val=0 then 3 else if i.val=1 then 3 else 3)⟩,
⟨⟨30,87,-70⟩,R8,R18,(fun i => if i.val=0 then 100 else if i.val=1 then 5 else 71),(fun i => if i.val=0 then 2 else if i.val=1 then 13 else 2)⟩,
⟨⟨-114,-165,-10⟩,R8,R19,(fun i => if i.val=0 then 104 else if i.val=1 then 23 else 56),(fun i => if i.val=0 then 17 else if i.val=1 then 18 else 4)⟩,
⟨⟨186,285,-10⟩,R8,R20,(fun i => if i.val=0 then 23 else if i.val=1 then 56 else 104),(fun i => if i.val=0 then 11 else if i.val=1 then 13 else 3)⟩,
⟨⟨-17,6,0⟩,R9,R10,(fun i => if i.val=0 then 171 else if i.val=1 then 156 else 89),(fun i => if i.val=0 then 18 else if i.val=1 then 7 else 14)⟩,
⟨⟨35,-6,-18⟩,R9,R11,(fun i => if i.val=0 then 12 else if i.val=1 then 79 else 87),(fun i => if i.val=0 then 2 else if i.val=1 then 15 else 18)⟩,
⟨⟨-65,42,-54⟩,R9,R12,(fun i => if i.val=0 then 78 else if i.val=1 then 129 else 4),(fun i => if i.val=0 then 18 else if i.val=1 then 18 else 1)⟩,
⟨⟨270,-114,53⟩,R9,R13,(fun i => if i.val=0 then 138 else if i.val=1 then 175 else 39),(fun i => if i.val=0 then 16 else if i.val=1 then 12 else 12)⟩,
⟨⟨-342,102,53⟩,R9,R14,(fun i => if i.val=0 then 174 else if i.val=1 then 178 else 86),(fun i => if i.val=0 then 10 else if i.val=1 then 4 else 3)⟩,
⟨⟨30,-6,-13⟩,R9,R15,(fun i => if i.val=0 then 169 else if i.val=1 then 93 else 92),(fun i => if i.val=0 then 9 else if i.val=1 then 11 else 8)⟩,
⟨⟨6,30,-91⟩,R9,R16,(fun i => if i.val=0 then 170 else if i.val=1 then 48 else 88),(fun i => if i.val=0 then 12 else if i.val=1 then 17 else 9)⟩,
⟨⟨15,-6,2⟩,R9,R17,(fun i => if i.val=0 then 172 else if i.val=1 then 177 else 96),(fun i => if i.val=0 then 5 else if i.val=1 then 16 else 13)⟩,
⟨⟨-65,18,14⟩,R9,R18,(fun i => if i.val=0 then 128 else if i.val=1 then 13 else 70),(fun i => if i.val=0 then 7 else if i.val=1 then 4 else 14)⟩,
⟨⟨219,-150,206⟩,R9,R19,(fun i => if i.val=0 then 162 else if i.val=1 then 31 else 55),(fun i => if i.val=0 then 3 else if i.val=1 then 11 else 9)⟩,
⟨⟨-291,30,206⟩,R9,R20,(fun i => if i.val=0 then 30 else if i.val=1 then 64 else 91),(fun i => if i.val=0 then 18 else if i.val=1 then 17 else 2)⟩,
⟨⟨65,-42,-54⟩,R10,R11,(fun i => if i.val=0 then 15 else if i.val=1 then 76 else 125),(fun i => if i.val=0 then 11 else if i.val=1 then 1 else 6)⟩,
⟨⟨-35,6,-18⟩,R10,R12,(fun i => if i.val=0 then 81 else if i.val=1 then 126 else 9),(fun i => if i.val=0 then 4 else if i.val=1 then 11 else 13)⟩,
⟨⟨342,-102,53⟩,R10,R13,(fun i => if i.val=0 then 141 else if i.val=1 then 157 else 44),(fun i => if i.val=0 then 4 else if i.val=1 then 18 else 2)⟩,
⟨⟨-270,114,53⟩,R10,R14,(fun i => if i.val=0 then 186 else if i.val=1 then 160 else 114),(fun i => if i.val=0 then 18 else if i.val=1 then 1 else 9)⟩,
⟨⟨-6,-30,-91⟩,R10,R15,(fun i => if i.val=0 then 176 else if i.val=1 then 90 else 147),(fun i => if i.val=0 then 5 else if i.val=1 then 15 else 16)⟩,
⟨⟨-30,6,-13⟩,R10,R16,(fun i => if i.val=0 then 180 else if i.val=1 then 45 else 135),(fun i => if i.val=0 then 7 else if i.val=1 then 5 else 10)⟩,
⟨⟨65,-18,14⟩,R10,R17,(fun i => if i.val=0 then 184 else if i.val=1 then 159 else 151),(fun i => if i.val=0 then 4 else if i.val=1 then 6 else 10)⟩,
⟨⟨-15,6,2⟩,R10,R18,(fun i => if i.val=0 then 131 else if i.val=1 then 10 else 75),(fun i => if i.val=0 then 16 else if i.val=1 then 1 else 12)⟩,
⟨⟨291,-30,206⟩,R10,R19,(fun i => if i.val=0 then 165 else if i.val=1 then 28 else 60),(fun i => if i.val=0 then 7 else if i.val=1 then 5 else 16)⟩,
⟨⟨-219,150,206⟩,R10,R20,(fun i => if i.val=0 then 33 else if i.val=1 then 61 else 146),(fun i => if i.val=0 then 14 else if i.val=1 then 16 else 12)⟩,
⟨⟨5,3,0⟩,R11,R12,(fun i => if i.val=0 then 3 else if i.val=1 then 73 else 7),(fun i => if i.val=0 then 1 else if i.val=1 then 16 else 12)⟩,
⟨⟨-270,-123,26⟩,R11,R13,(fun i => if i.val=0 then 8 else if i.val=1 then 80 else 42),(fun i => if i.val=0 then 9 else if i.val=1 then 9 else 9)⟩,
⟨⟨90,93,26⟩,R11,R14,(fun i => if i.val=0 then 18 else if i.val=1 then 83 else 112),(fun i => if i.val=0 then 14 else if i.val=1 then 1 else 18)⟩,
⟨⟨210,-51,-118⟩,R11,R15,(fun i => if i.val=0 then 13 else if i.val=1 then 70 else 128),(fun i => if i.val=0 then 3 else if i.val=1 then 1 else 10)⟩,
⟨⟨330,21,-118⟩,R11,R16,(fun i => if i.val=0 then 14 else if i.val=1 then 38 else 124),(fun i => if i.val=0 then 12 else if i.val=1 then 4 else 15)⟩,
⟨⟨0,-3,-2⟩,R11,R17,(fun i => if i.val=0 then 16 else if i.val=1 then 82 else 132),(fun i => if i.val=0 then 6 else if i.val=1 then 4 else 11)⟩,
⟨⟨5,0,-2⟩,R11,R18,(fun i => if i.val=0 then 7 else if i.val=1 then 3 else 73),(fun i => if i.val=0 then 18 else if i.val=1 then 11 else 5)⟩,
⟨⟨-15,-15,-4⟩,R11,R19,(fun i => if i.val=0 then 11 else if i.val=1 then 21 else 58),(fun i => if i.val=0 then 13 else if i.val=1 then 7 else 12)⟩,
⟨⟨15,-15,-16⟩,R11,R20,(fun i => if i.val=0 then 0 else if i.val=1 then 54 else 127),(fun i => if i.val=0 then 17 else if i.val=1 then 17 else 9)⟩,
⟨⟨-90,-93,26⟩,R12,R13,(fun i => if i.val=0 then 74 else if i.val=1 then 130 else 1),(fun i => if i.val=0 then 9 else if i.val=1 then 16 else 16)⟩,
⟨⟨270,123,26⟩,R12,R14,(fun i => if i.val=0 then 84 else if i.val=1 then 133 else 6),(fun i => if i.val=0 then 11 else if i.val=1 then 15 else 13)⟩,
⟨⟨-330,-21,-118⟩,R12,R15,(fun i => if i.val=0 then 79 else if i.val=1 then 87 else 12),(fun i => if i.val=0 then 9 else if i.val=1 then 7 else 5)⟩,
⟨⟨-210,51,-118⟩,R12,R16,(fun i => if i.val=0 then 80 else if i.val=1 then 42 else 8),(fun i => if i.val=0 then 15 else if i.val=1 then 15 else 15)⟩,
⟨⟨-5,0,-2⟩,R12,R17,(fun i => if i.val=0 then 82 else if i.val=1 then 132 else 16),(fun i => if i.val=0 then 10 else if i.val=1 then 18 else 15)⟩,
⟨⟨0,3,-2⟩,R12,R18,(fun i => if i.val=0 then 73 else if i.val=1 then 7 else 3),(fun i => if i.val=0 then 17 else if i.val=1 then 8 else 7)⟩,
⟨⟨-15,15,-16⟩,R12,R19,(fun i => if i.val=0 then 77 else if i.val=1 then 25 else 2),(fun i => if i.val=0 then 8 else if i.val=1 then 11 else 8)⟩,
⟨⟨15,15,-4⟩,R12,R20,(fun i => if i.val=0 then 21 else if i.val=1 then 58 else 11),(fun i => if i.val=0 then 7 else if i.val=1 then 12 else 13)⟩,
⟨⟨-6,-1,0⟩,R13,R14,(fun i => if i.val=0 then 144 else if i.val=1 then 182 else 41),(fun i => if i.val=0 then 16 else if i.val=1 then 14 else 18)⟩,
⟨⟨30,-1,2⟩,R13,R15,(fun i => if i.val=0 then 139 else if i.val=1 then 94 else 47),(fun i => if i.val=0 then 15 else if i.val=1 then 10 else 10)⟩,
⟨⟨12,-1,1⟩,R13,R16,(fun i => if i.val=0 then 140 else if i.val=1 then 49 else 43),(fun i => if i.val=0 then 1 else if i.val=1 then 18 else 1)⟩,
⟨⟨270,-93,46⟩,R13,R17,(fun i => if i.val=0 then 142 else if i.val=1 then 181 else 51),(fun i => if i.val=0 then 17 else if i.val=1 then 9 else 11)⟩,
⟨⟨90,-123,46⟩,R13,R18,(fun i => if i.val=0 then 124 else if i.val=1 then 14 else 38),(fun i => if i.val=0 then 9 else if i.val=1 then 11 else 10)⟩,
⟨⟨-6,-55,18⟩,R13,R19,(fun i => if i.val=0 then 137 else if i.val=1 then 32 else 37),(fun i => if i.val=0 then 18 else if i.val=1 then 6 else 17)⟩,
⟨⟨-66,-65,18⟩,R13,R20,(fun i => if i.val=0 then 26 else if i.val=1 then 65 else 46),(fun i => if i.val=0 then 8 else if i.val=1 then 11 else 11)⟩,
⟨⟨-12,1,1⟩,R14,R15,(fun i => if i.val=0 then 179 else if i.val=1 then 97 else 117),(fun i => if i.val=0 then 13 else if i.val=1 then 8 else 12)⟩,
⟨⟨-30,1,2⟩,R14,R16,(fun i => if i.val=0 then 183 else if i.val=1 then 52 else 113),(fun i => if i.val=0 then 9 else if i.val=1 then 17 else 2)⟩,
⟨⟨-90,123,46⟩,R14,R17,(fun i => if i.val=0 then 188 else if i.val=1 then 187 else 121),(fun i => if i.val=0 then 15 else if i.val=1 then 4 else 2)⟩,
⟨⟨-270,93,46⟩,R14,R18,(fun i => if i.val=0 then 134 else if i.val=1 then 17 else 72),(fun i => if i.val=0 then 4 else if i.val=1 then 2 else 18)⟩,
⟨⟨66,65,18⟩,R14,R19,(fun i => if i.val=0 then 168 else if i.val=1 then 35 else 57),(fun i => if i.val=0 then 16 else if i.val=1 then 18 else 1)⟩,
⟨⟨6,55,18⟩,R14,R20,(fun i => if i.val=0 then 36 else if i.val=1 then 68 else 116),(fun i => if i.val=0 then 12 else if i.val=1 then 10 else 11)⟩,
⟨⟨18,-1,0⟩,R15,R16,(fun i => if i.val=0 then 175 else if i.val=1 then 39 else 138),(fun i => if i.val=0 then 3 else if i.val=1 then 3 else 4)⟩,
⟨⟨-30,-3,-14⟩,R15,R17,(fun i => if i.val=0 then 177 else if i.val=1 then 96 else 172),(fun i => if i.val=0 then 7 else if i.val=1 then 14 else 1)⟩,
⟨⟨330,-51,-98⟩,R15,R18,(fun i => if i.val=0 then 129 else if i.val=1 then 4 else 78),(fun i => if i.val=0 then 4 else if i.val=1 then 15 else 4)⟩,
⟨⟨-102,-15,-62⟩,R15,R19,(fun i => if i.val=0 then 163 else if i.val=1 then 22 else 63),(fun i => if i.val=0 then 1 else if i.val=1 then 14 else 3)⟩,
⟨⟨78,-25,-62⟩,R15,R20,(fun i => if i.val=0 then 31 else if i.val=1 then 55 else 162),(fun i => if i.val=0 then 18 else if i.val=1 then 13 else 17)⟩,
⟨⟨-330,51,-98⟩,R16,R17,(fun i => if i.val=0 then 181 else if i.val=1 then 51 else 142),(fun i => if i.val=0 then 4 else if i.val=1 then 7 else 16)⟩,
⟨⟨30,3,-14⟩,R16,R18,(fun i => if i.val=0 then 130 else if i.val=1 then 1 else 74),(fun i => if i.val=0 then 17 else if i.val=1 then 17 else 6)⟩,
⟨⟨-78,25,-62⟩,R16,R19,(fun i => if i.val=0 then 164 else if i.val=1 then 19 else 59),(fun i => if i.val=0 then 8 else if i.val=1 then 5 else 14)⟩,
⟨⟨102,15,-62⟩,R16,R20,(fun i => if i.val=0 then 32 else if i.val=1 then 37 else 137),(fun i => if i.val=0 then 15 else if i.val=1 then 14 else 7)⟩,
⟨⟨5,-3,0⟩,R17,R18,(fun i => if i.val=0 then 132 else if i.val=1 then 16 else 82),(fun i => if i.val=0 then 12 else if i.val=1 then 10 else 13)⟩,
⟨⟨-60,-15,-34⟩,R17,R19,(fun i => if i.val=0 then 166 else if i.val=1 then 34 else 67),(fun i => if i.val=0 then 12 else if i.val=1 then 14 else 16)⟩,
⟨⟨15,-60,-34⟩,R17,R20,(fun i => if i.val=0 then 34 else if i.val=1 then 67 else 166),(fun i => if i.val=0 then 5 else if i.val=1 then 3 else 7)⟩,
⟨⟨-15,60,-34⟩,R18,R19,(fun i => if i.val=0 then 127 else if i.val=1 then 0 else 54),(fun i => if i.val=0 then 10 else if i.val=1 then 2 else 2)⟩,
⟨⟨60,15,-34⟩,R18,R20,(fun i => if i.val=0 then 25 else if i.val=1 then 2 else 77),(fun i => if i.val=0 then 11 else if i.val=1 then 8 else 8)⟩,
⟨⟨-3,-5,0⟩,R19,R20,(fun i => if i.val=0 then 29 else if i.val=1 then 20 else 62),(fun i => if i.val=0 then 13 else if i.val=1 then 18 else 12)⟩]
def atlas : Atlas := ⟨19,190,fun q => keys.getD q ⟨⟨1,18,0⟩,R1,R2,(fun i => if i.val=0 then 160 else if i.val=1 then 114 else 186),(fun i => if i.val=0 then 14 else if i.val=1 then 12 else 5)⟩⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem verified : Sound atlas := by
  refine ⟨by decide,by decide,?_⟩
  decide +kernel
def word : ℕ := 0x1425000000000f2c0b700000076300000000000000000550000009c30d8700000000130e15e10000000016070ab000000fad000007f00490022305c3000011060000090316ac000000000000000015a2000000000000138b00c900000869064a000002ea12a8000000000000151100000f890cc20c0c000001660000120200000000060b08280000000010b1000003cd00000a270e7100000083000000000000172d00001043058a0d210e9207a911700000178600000000000002b000000000031215c313a10000000006670000000000000000084c00000000129214f000a1000008c30a030000124500000342050f000000000000000000000000072400f10000136e00000bb0170f000009e300000000052300000000032e134f12640105000000000710000000000bd0000017ad00000fcc08e305e8162800000000024d00000000046600000000168b07cb0ad010e700000000000014ae068309510125000000000ed0000000000d6300000000038e0ae208b015850000000000000025000000000a8100000000148b106511ce1528000000000c3200000000028e00000c6902630000108c000015470a700000000000000000000000000c43146c000011a700000050122f000016e80e21043000000000096700000000000000000b4c0000000002030c92164b000004b008100000000000000cf0000003a10a4a11e310d00be9019200000e4300000000000006230000176e078c0000102c00000ead00000000006c02c7000000000d0600001187000005a71745000000000caa00000000000001e5166900000b29098a000016ca044e0000000000000e0900001450000000000143088e000014c400000b0f0ef00d4309240000156f000006a503700000000000000f02000000001325074300000b83000000000000000009b000000570140e000000000db1001211450000040b0000000006f00dce13c40000000012ef0f6504c30000000001a800000fee0000000000000d6614a9000006860000094f0389012a0ae4000008ad0000158a0ecd0000000000000000142a00000000054d000000000f2509c60b6d0d8e000000000766000000001309000015e211c900001530002a00000000000000000c310a820000000000000000028914830000106a0c720226000005c600000000160e110c0aad0000000009060fa716a50000000007ed0000048d00000000026600000000000010850c4600001465154e00000a6d11ae000000000000004d0000122b06410000000015a402e1000012b000000000000000001383000000d2150f0000000008720f9200000000000016f00b450e220000042d00000000020600000c91096e164300000000000004ad08300cc400000c050000000010af016c0000000003c71204000000000a2e00000e6f0603000010cd080d0bf2000001910000000000000e460ced00000000000003a200000a41062611e600000e91008607b20000116d000000000000178c172700000000000010460000058102ad0d22000002ce176900000785000000000d0c102500000000118e0ea70000000005ae0000174a006500000000000000000311084515c6000013a2000000001291000014ed066e00a200000000000008c60981000000000ca116c100000449000000000000000001ea000016720e12000000000b32144d00000a06000000000000124a0728000000ef03440000050b13690000000000000bad0000170b0d4600000928000000000146156b08890000000006aa14c8036d000000000b0b00000eed000012680000010a09e60000000000000000070d052600000000000000000bcd03290000134b17a700000f040000000009ad00000000132a056d07461409000000000b86000000000daf0000001100000000046c0fc5000008e6000005f01683163007c300000acd000010ee02470000000000000000114a12eb00000f6a040304c6000000000000000006ed01b00dc9000013c80fe9000000000000096200000000000016e5020900000e230c900000042a164e0000000000000b51000004aa072c00000a0900ed0000000000000000124f1364000000000000000003460baa00000507170700000769142f09c9000000000d8200000000000000000f31000000000b6a1304054a000015e3000003a3080a0e490a4b0000000011e90000000010ca000000000be80cea0629019000000000000000000000070a032409e90000134700000000126c00000bca010f052900000000000017a1111200000000000007ea00000909048a160216b102290aaa000005c90000000000000fa100000d1200001764000000000791118200710000000002c2103105a200000000174f00000ea10000000000000000168e02410fd107ce000008e90aca000005e510e204721625000000000000000012a500c800000000000015a60000086800000000064b0000150d00000000000002eb138e0f88044416680000000000000cab00000b2800000000098b00000e0800000000000016cb01ef144a00000000000003840eca14a40ae60000068908aa0000094d158f0d69012f000000000000000010ad00000cc6000000000c1103c1060e00000000082501720a22000000000e6d00001206000015670000000000000b07000006af0eea0149036a0d4908840000092c00000000000014cc00000000000000000c30148e002f0000106f0000000011c40000028415250a830000000000000c680000104900891792058b000000000d23000000000e900000000007a8172102aa116a0000000000000b890f06056a0000000014040000000000000000132f0000000007490dad09aa000000100c490000026914710000000000000000109111a200000000000000001542004a00000a6a12270000066200000000000003101290000015c914ea000013a300a30000000000000851000008c904c90dc4114f000013cc000000000000040e01a500000000000012e700000fe40f6f06ea0000172e0e8f0000008c000007b100000000104c1167000000000582000002a700000d2417850000012100000ae8000000000d6c08a714b2000000001581068c0ec700000000094b000003920000000002c9118917720eae00000000078a0000000005a9000000000d051741102a006a000000000b6700000d8914210000000000000000076c0547000000000000000013120f2a000009cc15e400000000128f00000000000014e7030f0669084a00a415cc00000000000013a40000000008cc0a8411d2000000000000152d000000210000000002920000148600000000000010610c2f0c71000009820000000001e1000000000ca2167116c20e11000000000452000000000b31000014470000022c090c00000fae05cc16aa0000000000000000160907e7110500000aa70487000000000348000000000a0c05030000137200000000000000001241000007300ba70000000000eb1703154900000000026c0a67000011a90000000000000000108a00000c4c004700000000146a122300000d4c06a1000014d0093003670000000000000000014c0b031563000008920ee700000000000006420000000013860000000015a800d102e2150b0000000012ad00000000087100000f91052c12700000000000000101000009ec000000000bc7000003320000000000001343070717ae00000000020c0000000000000c8f16ed09690b4a16460e2400000000000004270000000004a7074c000014120f0800000000000000000b8c09a700000000000000000dab132100000567000f0000082d03ce0cc81208000000000c0a000000000a290000000010ab0e6b0165060600000000162d000007c60000000004650ac70fca0000000010e908ec024e0000000005ed0000168600000ce710c70000080700000bf10000000003a4018f000000000a420000062c000011ec0e4c0000000000000000114106e712e301ad00000dd20f610000040613d004cc0ff20000000000000000016b0000000000000cca0000061110a90a300c03120a082200000e6900000000000003c800000000032d000000000000052f135200000bc409ef0000126107040000000000000106000017a800000000000011b0026f155000000c4f000000000a64000014630044108300000000000012320000000016cc0000000000000b27044d0e070cac01e6098c00000000000016670000000014440f2300000544000014260b6400000000000000000000000009cf130d0000076f00000d9015e50000058c11640000008f17280d2500000000000000000e8e178b02a40000104f07a70000000005e2024800000ac4000016220000000010f00fc3000000001691000008ef0000046b07d10000042400000b430c8e0000000000000000165116e200000000000000000e2509700000020f04a4088d0b1200000364000000000ee415720000000014c10d4f00000000014f0000092106a600000aa407e4000016a3000000000484110b000000000fa8022f000000001610000005cf090f000013a50000084314e4000000000000000000a5030e000000000000000015cf06700000128e08cf09490ec4000008a40000012600000000158614ad00000000038d0000068f00000d6f0aea000000000a4c018e000008040ce411ef000000000000000010c40e4f062f000003a50be7000000001326000009a400000f0a074f00000000000000000000000005640da900000b8f0000140d000e0000000002ec000000000000086712a2150915aa1391064c00000000000000c7000000000f87000000000000136d0a0f034a00000721000000000512000000e90ba412460000000000001712000014910000000000000a8510660000028d0026000011cd0c2e000000000000152200000c671023000000000000176d000000630d0b05b007830ea802d00000174600000000000011900000000013c10f6601a211460000000004cf0000000006e4000000000fed04110dcd12f2000000000000044809831670000000000e1000000000000000000ca30000000016c30b3001eb000014410c8d000000000964042100001649000000000000000016ea000002120b4f000000000e2604a108a100000000000009470000158b03880d720ec1012b14a800000aec00000000000006920000136807250000000000000a12000000e700000000034c00000ba1000000000000050e124b170e000010a7082a000001710ccc0a2400000000000000000c0f0e6703c200000609120c0000000000000000000007720f2f142b000009d2000000000b61000013080d84054100000000000015e60361156e0d520000088800000000000009250b0e00000000000006ab00000ee114c5015200000000000010c103a60000080100000e520bf00a430ce1000006320000018d11f20000000000000000000011c800000000000002880c2d152a14890a86002b000000000000106b000000000c700000000012650000000000000bc10701010b0328053209f2000000000000134e0000000017a2000000000e8d1052000000920000179107b005831722000002a1000011610d2600000000000016af1111023200000aa100000000000005d207e10000000000000912000004810fa2160400000000000000000b92132b0f0c0000056100000000075200000da7140809a1000000000000000d00000d1102c40000102f176805a40000000000000000078f174b11840000006f0ea20000000011a40c5200000000000002720000146f000000001544000000410000000000000a61108f122e0ac100000000000005ea000010e4168904710242162a0fcf000007c900000000000008f2000014e100000000066413a6000000a60000000000000000030d0000128d084f0000000015d208d2000012aa064300d0000000001507000000000000000015ac0000000002e30870138900000f9001aa04d200000dc80000114b0000000012ee13c5000000000fe800000f6b000006e104090000153200000c2c00000283107000000000000000000000000011c3003000000a87000014810c66000000000000138115050866000002ed0000000000c60000064d15ae12b20000000000000f860be600000e420000000011e20811018c0000000003a7062210d1000000000cf100000a4d0000000015c20000000000a700000000084813a7128c066b00000000030c0000000014f1000008c209290142000014c900000ef100000000088306b0000000000d420000156a000003710b0a0000046408e21681000010eb00000000000005f207c10000000000000fc8000016320ad1024f00000000000009c2000000000000143005510f280d8b076213030000000000000b710000000015e70000108814680a7100000000026200000000000000000051000000000c42154b11ab0000122a000000000000120e0a2b06010cce0000016403cf00000e6508320c0810a500000000000000000000000000000eaf05ab0068176300001028118b0000175002cb07880d0400000000000000000000125000e5050a000000000a0200000000000000000bb1000000000729034e13630000170a0000000005710000000000000f0e09b1133014030b820da5000000000000074200000000000c0d62068203830000159000000000000009450aee00000000000014a30000013008b10ed1000005c2160b00000faf00000491000000000ab1090200000000022200001104000016a807f1000000000e27000000001641000000000b4804310202096b0000000016f2000000000c8c000004b107a600001784000000000d270082117100000000104202b10e8c00000000172f0000058d000000000000000001f00e060b26000016cd0000000016660000098d0cad0443000000000000145101100000071100000bd1134a000000000000000000000000126909e2000005220000032317af12ea0401000006f10000000011500f70000000000dc30fe30000000004c2000001b213c90000000015520000000010810000000002650c450a6e004e0000000011b200000000146100001226116e172900000e8b00000000058400850000000002ae07af000000000d280000178a104500000000000000000d45014506a20b060000156614cd0000092d0891036e0eee0000000000000000000001221582000006850af00ece00000000000000000d65094308ae000014b103910000000002e4000015030644000000000000000012a7138c0000000000000000086f15b0000000cf0f8f0000000005b202d200001192000017710d0a0ea9174200001021000000610781000000000000000005250bce126d0000000003310000000000000000010200000000134609e5070e000017a9054e0b6e0000000000000d920000142200000000131100000f2100000000000009c5076515e80b410000164c00000e280205000000000000000000000000042e0c8b000016e70000097204ae0841000000a8000015c5128b00000000000000000000000013a814ee0000030b0000067208c509ae0745000000000000141100000f10000000000da300001322000000000000056e0b85000b00000a88029111d100000000148c0000000000000000152700000000106200220c2b00000c6f000000000a320827000003c900000cd010a312100e630000016a0000060c0c0100000000000016c400000e0f09840000000000000000045101e200000000000000000b2f0ca40000166f144e0000162710f2000008e507cc02490000000000000000046a05e70ace00000fc1168c0000000000000000000002251612090507ee0000110a0fa9000005c50aae16a1048e0000000000000000018b0cee000010ce000000000a44080e0000000006250bef0000000011e500000e4503a8000000000350000000001242000000000a05072d05060bae0000000013710000000000e3000017060f62000000000000040c000013cd114204c506ee0ff112e6000001a70000000000000dd10000000006a7156209310eeb00000000014800000000036b000000000d480b0214d1088c0000000005a611860d100000006d000000000000176c174700000000000002c600000ea3102d078d000016440208000000000000096600000e29000000000c8a00000b4d000000000000042b16ef04ab028c00000000152f106700000a8900000000000000000c2a000011cc14840000000000270c6510e607c40000047000000000162f08e8000000000acb1684000000000243000005ef0fcd0000000000000731000000000000035212470a080bab136c00e1000000000000050200000000170200000000000007a50d29104817230000008802ab00001790116b0e8a058e00000000000000001501000012af0000086500c500000000000000000000000002ee064e00001384000015b20f8500000d8600000000000007680b6b00001427130c000009c8054b0000000000000f2d000015e90000140c0000000000000b88074800000f120da10000056b09ab00000000000013270000000a0e050000044c00000b25166500000000000000000000000016ce098e000001e700000cae144b0000000000000be511e803a90ceb0000080b062800000e48018a10cb0a4e0000000000000000000000000c480000000000001546108d0268004b11a6146d0000000000000a6b00000000122215870af200000d6800000000012706880000000008ab038c000000000ecb0000094114ac00000bcb0000000001071342000005280000000000000000070b00001271032c0000000009e817a300a9128a0000000000000666000015c80000000014eb0000084d00000000000013a9030a08c80a2603c310a1000006040000000000000cd20e61000000000000082f0000121201700c0d000000000908111005c8048b0000000016060000000016ad00000000022807eb0fa30aab000000000000000004c812e200000dcc0000040411470fec01af00000f67000013d106eb00000000000000000aa80fb007e8022b0000000016a600000000160d00000000048805cb1103090b000000000c0601631201000008240000000000000e720cc1000000000000060f000010b203d00a2d0000030913aa0000000000000846000014e80000000015cb0000066d000000000000128900aa08cb09eb0000000003271262000007080000000000000000052b00001351010c000000000bc817b014a7095200000ec800000000038708a800000000068b012c000000000d6b00000ae1158c0000000000000a68000000000000146611ad0048026b1086154d0000000000000c4b0000000012310000000000000a4510c801890e4b0000062b080800000ce803aa11eb0bee00000000000000000ca5000001ec0000098516c5000000000000000000000000166e0b2e0000044700000e0e14480000132c00000000000009a8056800000db20f010000074b0b8b00000000000014070000000900000f26000000000000054809cb00001307142c00000b68076b0000000000000d8d000015ea15a10000138f0000064502e500000000000000000000000000ce086e000012a4000015120f8e00000000000005850e8911681783000002a8008b00001730104b0d2a07ae000000000000000000000000051100000000000000f213670ba80a0b124c034100000000000007220000000017110fc605e40000025000000000168f0ac80000000008eb1624000000000463000007cf10ed0000002c00000000148f11c700000c2900000000000000000a8a0000106c15240000000002870c6e16e404280000000000000b4600000c89000000000e2a0000096d000000000000020b164f04a8078610260eb0000002cd000000000000174c1767000000000000006600000d03118d05ad00000000088714c20b110d4b00000000036800000000014b000000000ee80922157106ac000000000000000006e813c200000f6c000001a40fe7114c040f00000dc7000012f104cb000000000000000000f0000000001362000000000ba5050d07260a0e0000000012510000000003430000170d03ab0e4e000011ee000000000be4062e0000000008050a4f0000000010c500000ce501880000000000000000048516b20aa505ce00000faa1109000007e5090e1601022e0000000000000000000016870fd200000ac505ec04690000000000000000024a07c708ee000010e1162c00000000166400000caf0b24000000000000000001f104420000000000000000098f0e04000016cf1445000000000c1206070000016900000e70120310b00cc3000003ca0000082c0a2100000000000000000c280031107100000000152c000000000000000014870000000011c202820a8b00000c640b8e0565000000000000133100000db0000000000f0300001402000000000000074e09a50008066100000308000014e513ab000000000000000000000000128815ce000000ab0000085208ce0961000016ec00000c880425000000000000000000000000020e0e2b0000164700000b5204a5076e09ce0000000000000f320000130200000000143100000d810000000000000b65054515eb0000070509ee134d000000000111000000000000000003220000000012660bc5052e000017aa000000000792007200001032000017510eaa0d09176200001181000002c105a100000000000000c4000015a308640000000000000000138712ac0000000000000000064f1510000002ef0f840000038214a2000008a509500d6e00000000000000000ec50ae3068e000015910131000000000000000000000ee5036508820926000014c6156d00000b0d06b1014e0d4e0000000000000000104e178900000d2b0000000007a402a500000000008e058f000000000e880000172a11650000000014720000000011a10000000000450a650c4e026e0000000010920000000015410000122d0dc200000000000001ac000012ed0fe206e504ce115113c6000004070000000000000f710000033000000531000009f1126a00000000000000000000000013490bc2000007020000010317a400000000000004500ca609860000166d0000000016c600000b2d0e0d01e30000000000001442058600001724000000000e8702a2105100000000116200910d2c00000000178f000007ad000000000c870000000016e1000000000968021104220b4b000000001652000000000e2c000004a207e216ab0000110f000002310000000009110aa200000000048200000fa40000160805d100000ec208a20123000014b00000000000000ae5094e00000000000015830000039006910d7100000000000007510000000000000dae0b911410132309a20f050000000000000562000000000007000013700345072a000000000ba200000000000000000a1100000000050900ee1243000017090000000000000d0f078b02c8174300001188102b00001770006b05a80ea4000000000000000000000000000010ae0c0b08210e6e000003c4016f00000cc506120a2812050000000000000000000011a815480c5100000000004200000000000000000271000000000a62146b108b00001229000000000b62000000000000131007710d880f2b0542142300000000000009d10000000015ec02440ac2162100000fcb00000000000007d205e100000000000010e80000169208f1046f00000b0903620000156900000d510000000006a30890000000000ee2000014ca00000151092a0000000014e2000000000307000000000668128713ac084b0000000000ac0000000015d1000008d10a4600000ce20000000010c2063103ac000000000187080211f1000000000e5100000bed000000000000000012a115a50646000000cd0000000002e60000086d150e13920000000000000f8d149200000a8c0000002311d00000000000000000000000001063029000000c27000015210c6d13ca01a1000004d1000000000ff00dd0000000000f6311430000000006e20000041212e900000000138a086302f00000000015a70000000000000000150c0000000000c3065012a900000f8315c1000000000844128600000306000000000000000000ad000013ad066f0000000014f208c108e100000000000007ca00000fc4162902510462168a10ef000005e90000000000000ad2000010840a7200000000000000520000154f000000001464000002610000000000000c4111af122500000eb100640000118f17480784000000000000000005af176b1024000002cf0d020000000000000000000009b2140b0dac0000074100000000057200000f0713280b810000000000000006160f0fb104920000090100000000000007f205c10000000000000ab200000221110216a40000000000000d2d1172000002b200001731059007a3178200000081000010410e8600000000000000000000134500000000000009e10521032b010807120bd2000000000000126e0000000017b100000000106800000000000000280a8d148a15290c26028b00000000000011cb000000000c630000000011e101860000062100000cf20a500be30e4100000812000003ad10d2000000000000014114ce0ef2000006a80000000000000b05092e000000000000088b00000d4115650372000000000000000005520d8f130b00000b720000000009c1000014280f24076100000000000015ed00001207060a000003d10e6c0c0400000000000000000a2f0cc701620000082910ac00000000124805050000000000000bb2000003470000000000ec00000a01000000000000072e136b170506810000000000000ae7000014ab01280ed20d61038b15880000094c00000000000008b200000e2d000000000b440201000016e90000000000000000164a00000432096f000000000c8604b2000001e80b2316d0000000000cb000000000000000000e030000000016630990044b00001452040a06f200000f6800000feb0000000013ce12e500000000114800000dcb000004c101a900001183000000000000174d000002c30eab079005a30d0800700000176600000000000010300000000015310000000000000c2511c60000002d02860000106d0a8e000000000000148200000c6c000000000000124d0baf00ea00000501000000000732000003490a04136600000000000017010000000000cc0000000000000647138215a9150a12b1086c00000000000002e7000000000f8c140600000b8400000daa056f00000000000000000000000007440f09000009af0000132d000500000bec03ae000006240e4410cf000000000000000011e40cef080f000001850a47000000000ae90d6400000684000003860000000014a6158d00000000012d000008af00000ecf094a000012850000066315c40000000000000000030500ae000000000000000014ef0850000013ae08c4090405c4000016030000000002240fab000000001108048f0000000016b0000007ef0aaf000006ad093200000144000000000d4414d20000000015610eef00000000036f00000b01088600000204000009630e2e000000000000000016f1164200000000000000000c850b500000042f04af07c20468000008e400001682000000000fd010e300000000163100000acf0000024b05f10000000007ac1044000002af17880e8500000000000000000d2e172b00840000116f0587000000000d83000007640000130609c40000000000000000000000000b6f142d0000054f00000f3015ee00000000166c000000000000098701ed0ca70e0c04460b2c00000000000016c700000000144f0000000000001090004f147000000a6f000000000c4400001543026411a300000000000012210000010d000000000000070f1272000009e40bcf0000134105240000000000000326000017ab03cb0000000000000e6a0000083112090c100a2310aa060200000cc900000000000001680000000012e10dc604020fe60000000006ef0000000004c400000000114d01b10f6d13d2000000000e4711e70000062700000a5100000000018403af000000000be20000080c000010cc0cec0000168d000005e600000000024508e710ea000000000fc90acc046e0000000007cd0000162600000000060d016e0e6810a8000000000a2a000000000c0900000000120b0ccb03c5082600000000056c000013320da8000000000000000009ac0b8700000000000000000f0b140100000747000400000000042c0000000000000e2f164d0b49096a16e60c8400000000000002070000000004ac070c1350000000000000032100000bcc0000000009e7000001120000000000001263052717a5000008620000000012a600000000150802f100c215ab00000000138d00000000065100000f8200000eec0881000015700b1001470000000000000000036c092314c3000006b20d4700000000146900000000004c0c4700001089000000000000000011aa00000a6c026700000000154a123000e8000000000bac07230000125200000000000000001361000005100a0700000000034b17100000048c0aac0000110e07ec160a000000000000000016a905c70fa50000090702270000000000000b22000000000441000000000e0216d116620cb10000000001f20000000009910000144c0c241072000000000000148d000002810000000000320000152600000000000011c10a8f0c620000000013af00000000000015c700af0849066a030414ec00000000000012840000000008c709c700000f2913010000000000000000054c0767000000000000000014320d8a00000b6c15ef00000069102917520d0e0000000005aa000000000789000000000ea51761118a02ca00000000038100000948000000000ecc068715920000000014a108ac0d67000000000aeb000001320000178e0d2f000002ac0000059100000000116c10470000000007a20000008700000e84172500000000000000000fe104c713c3040d00000f720dc1000001a612f006ec115200000000000000000000084200000000000000b013b0000014e915ca0000128303030000000000000671000008ca0a69000000491551000000000000000011b1108200000000000000001462026a00000c4a122c000009a90da6074a0000000013240000000000000000140f0000000005690f0d0b8a000000030000116902a9173207ab000000000e83000000000d300000000005881781008a104a000000000000000000000a90152e028f000011cf0000000010640000002414850c230000000000000c6b14c700000000000009270000088f0d4a0369014a0ee906a400000b0c000000000000156c0000120d00000e66000000000a310161082e00000000060503d20c02000000000ccd000010a6000000000000000001240d6a15840946000008a9068a00000aed14af0ec9038f000000000000000001e416c80000000000000e0b00000988000000000b2b00000ca8000000000000166b044f1449138502e800000000000015060000064800000000086b000015ad00000000000000cb12ae0f8b000000000000162e046110f105ee00000ac908ea000007c50fc20252168500000000000000000eb2000017440000000005b1102202d10000000000621191078200000000176f00000d0100000fb200000000000005ca00000aa9022a16a216110489090a000007e900000000000011010000000000000000052a01040bc90000126700000000134c000009ea032f070900000000000017b200000183062a0ce90beb0000000010c90000000011ea000000000a480e4a080903b00000000000000549130f0b69000000000f2200000000000000000d910000000009ca1424076a000015f0050c00000ba9034d0000000000000000136f1244000000000000000000e60a0a00000727170c00000b420000000000001645042900000c830e300000020a16ee0000000000000971000004a906e90f640fef000012ec00000000000001ae040500000000000013c7000011440dcf04ca000000000000024c10e500000ac6000007d01623169005e3000008ed00000fce046700000000000000000da4000000000b8d00000000140a074d056613290000000009a6000000000f0f0000000213480000032a0bc60000000000000000052d0706000000000000000009ed01090000126b17ac0ee600000b0800000000036614cb06a900000000088a1568014d00000000092b00000d4d000000000ba6000000000000136a05080000034f00e40000072b12490000000000000a0d000017080b21000000000e011661000001e90000000000000000044a000016d20cb2000000000992144600000000000000b1066514e6000012820000000013b1000015cd084e030200000000000008cd006e1749000005a5000000000eac118500000000102e0d0700000000078e0000176a02c500000d3102a605920000104d000000000000172c17870000000000001166000007a1008d0e82000011ed062d0a52000003b10000000000000ce60e4d000000000000018200000be1080610c6000006100e6400000a2500000000120f03cc00000000016710a4000000000c0e00000ccf08230000000000000000165009650c820000020d00000000042600000e310b4e16e300000000000004a6086100000000150400c100001390000000000000000012a3000002f215af0000000006520f810000004600000000000011a50a6600001545146e00000c4d108e000000000000026d000012280486000007e60000000016ae0fac090d000000000aa6110716050000000005cd0000022d0000106900001490028a00000000000000000a910c22000000000000000000291523000011ca0c610000130a00000000076d000000000d850b6609cd0f2e000000000546000000001429000015f1000000000ec61589000008a600000aef0129038a09440000068d000014aa0d6d00000000000000000fea13cb00000dca01a306e6000000000000000004cd04100f69000012e81149000000000da20000000014050563000009a300000000000000000b9000000750132e000000000f11000100000000036306ae000015640000092f0d500ee30b04000014cf00000885015000000000000000000e0a000000000000044516c9000009890b2a0000166a01ee0000000000000ca900001443174e05ac0000118c00000d0d0000000002cc0067000000000ea600001027000007871765000006300000000000000e50000001810bea10c311f00a4903b200000ce300000000000008030000000016480c810210000000000b470000000000000000096c0000000004230e3216eb000004a30043000011ac000014670c500000000000000000000000000a63154c0000108700000270122400000285000000000c2100000000152b11c5106e1488000000000a9200000000002e00000c6a0000158e08a30af10385000000000d70000000000ec300000000012e0942069014a500000000000010ec0ac307c8168800000000046d00000000024600000000162b05eb08f00fc70000000000000bc300000000070300000000010e126f134403250000000005300000000009f0000017a60ba300001365000000e2072f000000000000000000000000050403510000124e00000a101704000000b214e312810000000008470000000000000000066c0000000013b215d00301000008d002a3000000000000178d0000116307aa0e810d320589105000001726000000000000009000000e620a2c000003c6000010a200000000082b06080000000012110000016d00000c070cd100000000150200000000000012ab02e900000649086a000000ca138800000000000015b100000f8a0000000016a709100000110d000005d00230048307e300000fa600000aa3160c0000000000001305000000000d8c09d0000005430000000000000000077000000b630f2700000000142e15f20fe5000001ab0000000004d00f6e12e40000000013cf0dc506e30000000004080000114e000006c1000003eb00000000112b12cd0df0000000000f4313e610080000000001c8000004f20000000006c20f46000013ec03e310100000000000000000112301d012c700000ded04f100000000100512c106c300000dea00000000000003ee01c50000000000000f49000004f013f2112e000000000000000006c411260f4c01cd000012ce13e5000003e60de7100d04ef000000000000000000000de413eb01c206c50000000010020000000011310000000004ee03f112c80f4f0000000001ca100a000012c2000006c6000000000f520de10000000004ed000013f10000112903e900000f4203e1000011210000000006c713e40000000012cf04ec000000001012000001d20df1000013ea00000000000003ec00000dee06c81007112c04eb0f45000001c700000000000012c9000000000000100f0f48000012c3000003e406c904ea01cf000013f000000deb112400000000000000000000112f0de8000013e3000001c404e906ca03ef000012d000000f4b100400000000000012ca00000000000001cc00000f4e04e81127100c06cb0de5000003e700000000000013e900000de201c1000010010000000004e712c40000000013ef06cc000000001132000003f20f51000003ea112a000013e2000004e6000000000df20f410000000006cd000012d10000100901c9000000000f4412cb03e204e50000000011220000000010110000000006ce01d113e80def0000000000000000000004e410060dec03ed000013ee12c5000001c60f47112d06cf0000000000000000112513e104e300000f4a00000000000001ce03e50000000000000de9000006d012d2100e0000000004e20de6000012cc01c311300000000000000000100303f013e700000f4d06d10000000004e1000001cb00000000100b13ed0f50000000000de312c611280000000003e8000006d200000000000000000000000000000000000000000000000000000000000000000000000000000000
end Fan.Sieve.P19


namespace Fan.Sieve.P19

def Split (m : ℤ) := m%19=2 ∨ m%19=3 ∨ m%19=8 ∨ m%19=10 ∨ m%19=12 ∨ m%19=13 ∨ m%19=14 ∨ m%19=15 ∨ m%19=18

instance (m : ℤ) : Decidable (Split m) := by unfold Split;infer_instance

def code (x y z : ℕ) := (word >>> (16*((x*19+y)*19+z))) % 65536

def tagged (x y z : ℕ) :=
  let i := code x y z
  let w : Vec := ⟨x,y,z⟩
  Split (N w) →
    i/32 < atlas.size ∧ Dvd 19 (sub w (sm (i%32:ℕ) (atlas.key (i/32)).dir))

instance (x y z : ℕ) : Decidable (tagged x y z) := by
  unfold tagged
  dsimp only
  infer_instance

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem tags : ∀ x y z : Fin 19, tagged x.val y.val z.val := by decide +kernel

theorem initial {v : Vec} {m t : ℤ} (sp : Split m) (f : Fr m t v) :
    ∃ q : ℕ, At atlas q v := by
  let r (a : ℤ) : Fin 19 := ⟨(a%19).toNat,by omega⟩
  let w : Vec := ⟨(r v.x).val,(r v.y).val,(r v.z).val⟩
  have modr (a : ℤ) : ((r a).val:ℤ)=a%19 := by unfold r;dsimp;omega
  have hr : N w%19=m%19 := by
    have h : N v=m := by rw [← f.norm];simp only [N,dot];ring
    rw [← h]
    simp only [w,N,dot,modr]
    simp only [Int.add_emod,Int.mul_emod,Int.emod_emod]
  have hs : Split (N w) := by unfold Split;rw [hr];exact sp
  have H := tags (r v.x) (r v.y) (r v.z) hs
  refine ⟨_,H.1,?_⟩
  have g : Along 19 v w := by
    refine ⟨1,?_⟩
    simp only [Dvd,sub,sm,one_mul,w,modr]
    omega
  exact g.trans ⟨_,H.2⟩
end Fan.Sieve.P19

namespace Fan.Sieve.P19
def cv0 : Cover := ⟨(.split 8 (.split 24 (.stop 192 257 18820 4933) (.stop 148352 33409 23490 831684)) (.stop 384 3201 92355 7237)),
(.split 9 (.stop 0 65 514 260) (.stop 512 129 4674 92358)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 0 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 2 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 9 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 5 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661))⟩
set_option maxHeartbeats 1200000 in
theorem ban0 : Removed atlas 2 0 3 := removed (C:=cv0) (by decide +kernel)
def cv1 : Cover := ⟨(.split 8 (.split 11 (.split 1 (.stop 768 1473 898 8902) (.stop 79104 43265 1011650 36419)) (.stop 512 1 1859 1093)) (.stop 384 3201 92355 7237)),
(.split 9 (.stop 0 65 514 260) (.stop 512 129 4674 92358)),
(.split 8 (.stop 0 449 194 1028) (.split 0 (.stop 9664 12289 1858 227332) (.stop 3776 36097 3587 637124))),
(.split 4 (.split 22 (.stop 704 2177 35202 10883) (.stop 704 257 14531 54660)) (.stop 384 2561 579 92358)),
(.split 0 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 2 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 9 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 5 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661))⟩
set_option maxHeartbeats 1200000 in
theorem ban1 : Removed atlas 2 2 3 := removed (C:=cv1) (by decide +kernel)
def cv2 : Cover := ⟨(.split 6 (.stop 0 65 1282 707) (.split 8 (.stop 2304 705 14531 13317) (.split 11 (.stop 138560 1281 11522 20420) (.split 2 (.stop 960 1665 644 14794) (.stop 1664 33537 212739 3589))))),
(.split 14 (.stop 192 321 1090 192) (.split 5 (.stop 2240 2817 770 36042) (.stop 1280 8129 27906 165318))),
(.split 16 (.stop 0 3009 962 3) (.stop 128 2177 116675 36420)),
(.split 4 (.split 5 (.stop 704 257 5890 14851) (.stop 15488 577 24258 168963)) (.stop 384 2561 579 92358)),
(.split 0 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 2 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 8 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 5 (.stop 0 449 130 643) (.stop 832 129 59522 47363))⟩
set_option maxHeartbeats 1200000 in
theorem ban2 : Removed atlas 3 1 3 := removed (C:=cv2) (by decide +kernel)
def cv3 : Cover := ⟨(.split 6 (.stop 0 65 1282 707) (.split 8 (.stop 2304 705 14531 13317) (.split 16 (.stop 192 129 386 12104) (.split 3 (.split 12 (.stop 711296 12097 21507 34948) (.stop 17792 115777 20674 17032)) (.stop 774656 155137 20290 756549))))),
(.split 14 (.stop 64 321 326 64) (.split 5 (.stop 448 897 4164 10630) (.stop 1664 10817 72901 329482))),
(.split 9 (.split 2 (.split 5 (.split 8 (.stop 0 65 67 0) (.stop 27328 19521 31746 69251)) (.stop 128 577 1219 23044)) (.stop 128 833 3587 19396)) (.stop 1344 130 2819 92358)),
(.split 4 (.split 5 (.stop 704 257 5890 14851) (.stop 15488 577 24258 168963)) (.stop 384 2561 579 92358)),
(.split 0 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 2 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 8 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 5 (.stop 0 449 130 643) (.stop 832 129 59522 47363))⟩
set_option maxHeartbeats 1200000 in
theorem ban3 : Removed atlas 3 2 3 := removed (C:=cv3) (by decide +kernel)
def cv4 : Cover := ⟨(.split 5 (.stop 0 513 834 707) (.split 7 (.stop 2304 705 14532 13318) (.split 11 (.split 3 (.stop 11840 57409 1154 12163) (.stop 6464 1153 56002 1414)) (.stop 2048 449 133 6280)))),
(.split 14 (.stop 64 321 326 64) (.split 8 (.stop 320 2371 7238 320) (.stop 1664 10177 105733 243146))),
(.split 19 (.stop 0 705 2626 899) (.stop 896 65 76548 72902)),
(.split 4 (.split 7 (.stop 704 1025 7938 6659) (.stop 1280 193 38851 40068)) (.stop 384 2561 579 92358)),
(.split 0 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 2 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 5 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 8 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021))⟩
set_option maxHeartbeats 1200000 in
theorem ban4 : Removed atlas 4 2 3 := removed (C:=cv4) (by decide +kernel)
def cv5 : Cover := ⟨(.split 7 (.split 19 (.split 16 (.stop 3008 2945 5890 207876) (.split 9 (.stop 128 67 324 128) (.stop 0 68 455 0))) (.stop 0 1 1028 23048)) (.stop 64 1217 37634 3587)),
(.split 6 (.stop 192 641 130 3142) (.stop 1280 12289 21827 221254)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 0 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 2 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 22 (.stop 0 4609 898 260) (.stop 3776 9089 601859 102084)),
(.split 7 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068))⟩
set_option maxHeartbeats 1200000 in
theorem ban5 : Removed atlas 5 0 3 := removed (C:=cv5) (by decide +kernel)
def cv6 : Cover := ⟨(.split 8 (.split 9 (.split 0 (.stop 23040 10369 2 503363) (.split 5 (.stop 0 67 68 0) (.stop 13376 2561 23043 22981))) (.stop 1536 1281 1474 92360)) (.stop 384 3201 7234 92356)),
(.split 9 (.stop 0 129 66 643) (.stop 512 129 4674 92357)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 0 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 2 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 7 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 16 (.stop 0 6849 6402 387) (.stop 256 1793 41283 133700))⟩
set_option maxHeartbeats 1200000 in
theorem ban6 : Removed atlas 7 0 3 := removed (C:=cv6) (by decide +kernel)
def cv7 : Cover := ⟨(.split 8 (.split 11 (.split 0 (.stop 0 257 1539 1156) (.stop 1792 8193 109378 111813)) (.stop 896 11393 2242 37190)) (.stop 384 3201 7234 92356)),
(.split 9 (.stop 0 129 66 643) (.stop 512 129 4674 92357)),
(.split 16 (.stop 0 3009 962 3) (.stop 128 2177 116675 36420)),
(.split 4 (.split 5 (.split 3 (.stop 0 1153 770 14531) (.stop 3328 29441 46146 835)) (.stop 128 577 9667 18180)) (.stop 384 2561 579 92358)),
(.split 0 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 2 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 7 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 22 (.stop 0 6273 5762 4099) (.stop 3968 18625 1068803 787909))⟩
set_option maxHeartbeats 1200000 in
theorem ban7 : Removed atlas 7 1 3 := removed (C:=cv7) (by decide +kernel)
def cv8 : Cover := ⟨(.split 7 (.split 9 (.split 5 (.stop 0 65 2372 0) (.split 6 (.stop 0 67 68 0) (.stop 0 322 453 0))) (.stop 1280 1537 1475 92359)) (.stop 384 3201 7235 92357)),
(.split 9 (.stop 0 65 130 644) (.stop 128 513 4675 92356)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 0 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 2 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 5 (.stop 0 2241 2562 643) (.stop 6272 1025 94786 70468)),
(.split 9 (.stop 0 1025 130 260) (.stop 64 1089 130 23045))⟩
set_option maxHeartbeats 1200000 in
theorem ban8 : Removed atlas 8 0 3 := removed (C:=cv8) (by decide +kernel)
def cv9 : Cover := ⟨(.split 8 (.split 11 (.split 0 (.stop 0 257 579 1156) (.split 12 (.stop 0 67 328 0) (.stop 0 3393 515 772))) (.stop 512 1 1859 1093)) (.stop 2048 3329 12098 114245)),
(.split 14 (.stop 64 321 326 64) (.split 5 (.stop 1472 257 2372 24326) (.stop 2624 5377 58309 151946))),
(.split 7 (.split 0 (.stop 704 2049 27906 21507) (.stop 128 833 19395 3588)) (.stop 1920 257 2370 60740)),
(.split 4 (.split 7 (.stop 128 1 4802 3779) (.stop 512 2561 4162 10180)) (.stop 384 2561 579 92358)),
(.split 0 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 2 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 5 (.stop 0 1537 450 196) (.stop 832 129 19395 3588)),
(.split 5 (.stop 0 577 130 516) (.stop 7040 3457 226115 206660))⟩
set_option maxHeartbeats 1200000 in
theorem ban9 : Removed atlas 9 2 3 := removed (C:=cv9) (by decide +kernel)
def cv10 : Cover := ⟨(.split 5 (.stop 0 321 642 708) (.split 7 (.stop 1664 577 322 23045) (.split 16 (.stop 64 1 2 196) (.stop 0 67 9670 0)))),
(.split 19 (.stop 0 513 515 1862) (.stop 384 7299 240709 255304)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 0 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 2 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 6 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 7 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372))⟩
set_option maxHeartbeats 1200000 in
theorem ban10 : Removed atlas 11 0 3 := removed (C:=cv10) (by decide +kernel)
def cv11 : Cover := ⟨(.split 5 (.stop 0 321 642 708) (.split 7 (.stop 1664 577 322 23045) (.split 17 (.split 11 (.stop 256 65 8006 256) (.stop 2688 7617 450 1284)) (.stop 1280 112897 458819 563269)))),
(.split 14 (.stop 192 321 1090 192) (.split 8 (.stop 2240 129 8066 6085) (.stop 1664 10817 72898 329483))),
(.split 16 (.stop 0 3009 962 3) (.stop 128 2177 116675 36420)),
(.split 4 (.split 5 (.stop 704 1025 6658 7939) (.stop 1280 193 40067 38852)) (.stop 384 2561 579 92358)),
(.split 0 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 2 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 6 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 7 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372))⟩
set_option maxHeartbeats 1200000 in
theorem ban11 : Removed atlas 11 1 3 := removed (C:=cv11) (by decide +kernel)
def cv12 : Cover := ⟨(.split 5 (.stop 0 321 642 708) (.split 7 (.stop 1664 577 322 23045) (.split 11 (.split 3 (.stop 80192 1817857 11522 212613) (.stop 213248 577 2245890 27907)) (.stop 832 129 3 3078)))),
(.split 14 (.stop 64 321 326 64) (.split 6 (.stop 704 2370 21830 704) (.stop 128 1345 14533 35210))),
(.split 9 (.stop 0 641 1026 707) (.split 16 (.stop 12352 10241 8579 369605) (.stop 0 69 9672 0))),
(.split 4 (.split 5 (.stop 704 1025 6658 7939) (.stop 1280 193 40067 38852)) (.stop 384 2561 579 92358)),
(.split 0 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 2 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 6 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 7 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372))⟩
set_option maxHeartbeats 1200000 in
theorem ban12 : Removed atlas 11 2 3 := removed (C:=cv12) (by decide +kernel)
def cv13 : Cover := ⟨(.split 12 (.split 24 (.stop 0 2625 1858 0) (.stop 3776 1 1794 415815)) (.stop 512 1 1091 1861)),
(.split 14 (.stop 192 321 1090 192) (.split 19 (.stop 64 1281 643 9159) (.stop 64 1089 130 23044))),
(.split 21 (.stop 0 3009 962 3) (.stop 128 2177 116675 36420)),
(.split 4 (.split 5 (.stop 704 641 15490 22915) (.stop 2816 25793 29122 446211)) (.stop 384 2561 579 92358)),
(.split 0 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 2 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 11 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 16 (.stop 0 1409 3138 1220) (.stop 128 577 29123 54660))⟩
set_option maxHeartbeats 1200000 in
theorem ban13 : Removed atlas 14 1 3 := removed (C:=cv13) (by decide +kernel)
def cv14 : Cover := ⟨(.split 5 (.split 0 (.stop 192 257 1858 7043) (.split 9 (.stop 36160 4353 21762 30659) (.split 1 (.stop 2368 129 5891 194507) (.stop 24832 9473 22146 7428)))) (.stop 64 1217 37636 3589)),
(.split 8 (.stop 64 513 258 1093) (.stop 0 641 1155 13319)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 0 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 2 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 5 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068)),
(.split 17 (.stop 0 5121 1026 3) (.stop 1216 641 103299 38852))⟩
set_option maxHeartbeats 1200000 in
theorem ban14 : Removed atlas 15 0 3 := removed (C:=cv14) (by decide +kernel)
def cv15 : Cover := ⟨(.split 5 (.split 0 (.stop 192 257 1858 7043) (.split 12 (.stop 53760 961 7171 155591) (.stop 15488 404609 67523 14916))) (.stop 64 1217 37636 3589)),
(.split 8 (.stop 64 513 258 1093) (.stop 0 641 1155 13319)),
(.split 8 (.stop 128 3073 642 707) (.split 2 (.stop 10880 897 38466 628612) (.stop 36992 191105 21826 3499589))),
(.split 4 (.split 7 (.stop 128 193 2306 1283) (.stop 128 2177 12099 51012)) (.stop 384 2561 579 92358)),
(.split 0 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 2 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 5 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068)),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban15 : Removed atlas 15 2 3 := removed (C:=cv15) (by decide +kernel)
def cv16 : Cover := ⟨(.split 6 (.split 0 (.stop 576 513 20482 836) (.split 9 (.stop 115264 13953 68994 95939) (.split 2 (.stop 102080 19713 7682 1828810) (.stop 768 4225 12101 269899)))) (.stop 64 1217 3588 37637)),
(.split 7 (.stop 64 257 514 1093) (.stop 0 641 1154 13319)),
(.split 6 (.stop 0 705 450 1539) (.split 5 (.stop 4928 897 117891 111812) (.split 7 (.stop 192 321 67 192) (.stop 128 2689 323 46151)))),
(.split 4 (.split 22 (.stop 704 2177 35202 10883) (.stop 704 257 14531 54660)) (.stop 384 2561 579 92358)),
(.split 0 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 2 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 8 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693)),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban16 : Removed atlas 16 2 3 := removed (C:=cv16) (by decide +kernel)
def cv17 : Cover := ⟨(.split 7 (.split 9 (.split 5 (.stop 0 65 2373 0) (.split 6 (.stop 0 67 68 0) (.stop 0 322 453 0))) (.stop 1280 1537 1475 92358)) (.stop 384 3201 92354 7236)),
(.split 9 (.stop 0 513 66 259) (.stop 128 513 4675 92359)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 9 (.stop 0 1025 130 260) (.stop 64 1089 130 23045)),
(.split 5 (.stop 0 2241 2562 643) (.stop 6272 1025 94786 70468)),
(.split 1 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 3 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100))⟩
set_option maxHeartbeats 1200000 in
theorem ban17 : Removed atlas 19 0 3 := removed (C:=cv17) (by decide +kernel)
def cv18 : Cover := ⟨(.split 8 (.split 9 (.split 3 (.stop 23040 10369 2 503366) (.split 5 (.stop 0 67 68 0) (.stop 13376 2561 23043 22981))) (.stop 1536 1281 1474 92357)) (.stop 384 3201 92355 7237)),
(.split 9 (.stop 0 65 514 260) (.stop 512 129 4674 92358)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 16 (.stop 0 6273 2114 451) (.stop 832 129 82627 59524)),
(.split 7 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 1 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 3 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100))⟩
set_option maxHeartbeats 1200000 in
theorem ban18 : Removed atlas 20 0 3 := removed (C:=cv18) (by decide +kernel)
def cv19 : Cover := ⟨(.split 8 (.split 11 (.split 12 (.stop 0 65 326 0) (.stop 4480 7809 12354 3395)) (.stop 512 1 1859 1093)) (.stop 384 3201 92355 7237)),
(.split 9 (.stop 0 65 514 260) (.stop 512 129 4674 92358)),
(.split 4 (.split 5 (.split 0 (.stop 0 1153 770 14532) (.stop 3328 29441 46146 835)) (.stop 128 577 18179 9668)) (.stop 2560 385 578 92358)),
(.split 22 (.stop 128 3073 9090 131) (.stop 512 18817 1189186 328260)),
(.split 16 (.stop 0 6273 5762 4099) (.stop 3968 18625 1068803 787909)),
(.split 7 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 1 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 3 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100))⟩
set_option maxHeartbeats 1200000 in
theorem ban19 : Removed atlas 20 2 3 := removed (C:=cv19) (by decide +kernel)
def cv20 : Cover := ⟨(.split 6 (.stop 0 65 1282 707) (.split 8 (.stop 2304 705 14531 13317) (.split 16 (.stop 320 129 770 68) (.stop 0 69 9673 0)))),
(.split 19 (.stop 64 513 2818 2629) (.stop 384 7299 240710 255305)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 6 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 7 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 1 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 3 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100))⟩
set_option maxHeartbeats 1200000 in
theorem ban20 : Removed atlas 21 0 3 := removed (C:=cv20) (by decide +kernel)
def cv21 : Cover := ⟨(.split 6 (.stop 0 65 1282 707) (.split 8 (.stop 2304 705 14531 13317) (.split 11 (.stop 138560 1281 11522 20420) (.split 0 (.stop 27584 40833 70850 17028) (.split 12 (.stop 2245888 213249 578 27911) (.stop 128 1 69 1101)))))),
(.split 14 (.stop 192 321 1090 192) (.split 5 (.stop 2240 2817 770 36042) (.stop 1280 8129 27906 165318))),
(.split 4 (.split 8 (.stop 704 1025 7938 6659) (.stop 1280 193 38851 40068)) (.stop 2560 385 578 92358)),
(.split 9 (.stop 0 1281 386 707) (.split 16 (.stop 2880 13313 5507 369606) (.stop 0 66 9673 0))),
(.split 6 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 7 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 1 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 3 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100))⟩
set_option maxHeartbeats 1200000 in
theorem ban21 : Removed atlas 21 1 3 := removed (C:=cv21) (by decide +kernel)
def cv22 : Cover := ⟨(.split 6 (.stop 0 65 1282 707) (.split 8 (.stop 2304 705 14531 13317) (.split 16 (.stop 192 129 386 12104) (.split 24 (.stop 115456 9729 31938 162948) (.stop 8256 1857 22275 69257))))),
(.split 14 (.stop 64 321 326 64) (.split 5 (.stop 448 897 4164 10630) (.stop 1664 10817 72901 329482))),
(.split 4 (.split 8 (.stop 704 1025 7938 6659) (.stop 1280 193 38851 40068)) (.stop 2560 385 578 92358)),
(.split 22 (.stop 128 3073 9090 131) (.stop 512 18817 1189186 328260)),
(.split 6 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 7 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 1 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 3 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100))⟩
set_option maxHeartbeats 1200000 in
theorem ban22 : Removed atlas 21 2 3 := removed (C:=cv22) (by decide +kernel)
def cv23 : Cover := ⟨(.split 7 (.split 3 (.stop 128 65 386 5701) (.split 9 (.stop 115264 13953 68994 95939) (.split 0 (.stop 20224 1473 6597 24711) (.stop 4096 13953 51010 1374026)))) (.stop 64 1217 37634 3587)),
(.split 6 (.stop 192 641 130 3142) (.stop 1280 12289 21827 221254)),
(.split 4 (.split 17 (.stop 704 2177 10882 35203) (.stop 704 257 54659 14532)) (.stop 2560 385 578 92358)),
(.split 7 (.stop 128 3073 642 4739) (.split 5 (.split 8 (.stop 256 2625 46150 256) (.stop 0 450 323 0)) (.stop 128 2177 51012 12101))),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 5 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693)),
(.split 1 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 3 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100))⟩
set_option maxHeartbeats 1200000 in
theorem ban23 : Removed atlas 23 1 3 := removed (C:=cv23) (by decide +kernel)
def cv24 : Cover := ⟨(.split 8 (.split 0 (.split 9 (.stop 3264 2369 3074 64389) (.split 1 (.stop 38848 7937 28420 727111) (.stop 1536 7809 21827 479048))) (.stop 3648 321 8450 61957)) (.stop 64 1217 3586 37635)),
(.split 5 (.stop 192 129 642 3142) (.stop 1280 12289 21826 221254)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 16 (.stop 0 5121 1026 3) (.stop 1216 641 103299 38852)),
(.split 8 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068)),
(.split 1 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 3 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100))⟩
set_option maxHeartbeats 1200000 in
theorem ban24 : Removed atlas 24 0 3 := removed (C:=cv24) (by decide +kernel)
def cv25 : Cover := ⟨(.split 8 (.split 0 (.split 9 (.stop 3264 2369 3074 64389) (.split 1 (.stop 38848 7937 28420 727111) (.stop 1536 7809 21827 479048))) (.stop 3648 321 8450 61957)) (.stop 64 1217 3586 37635)),
(.split 5 (.stop 192 129 642 3142) (.stop 1280 12289 21826 221254)),
(.split 4 (.split 6 (.stop 128 193 1282 2307) (.stop 128 2177 51011 12100)) (.stop 2560 385 578 92358)),
(.split 5 (.stop 0 257 898 195) (.split 1 (.stop 10880 897 38466 628611) (.stop 36992 191105 21826 3499588))),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 8 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068)),
(.split 1 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 3 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100))⟩
set_option maxHeartbeats 1200000 in
theorem ban25 : Removed atlas 24 1 3 := removed (C:=cv25) (by decide +kernel)
def cv26 : Cover := ⟨(.split 8 (.split 19 (.stop 192 257 4930 18819) (.stop 148352 33409 23490 831684)) (.stop 384 3201 7234 92356)),
(.split 9 (.stop 0 129 66 643) (.stop 512 129 4674 92357)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 5 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661)),
(.split 9 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 1 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 3 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100))⟩
set_option maxHeartbeats 1200000 in
theorem ban26 : Removed atlas 25 0 3 := removed (C:=cv26) (by decide +kernel)
def cv27 : Cover := ⟨(.split 8 (.split 11 (.split 1 (.stop 0 257 835 1860) (.stop 1024 4609 60738 58309)) (.stop 896 11393 2242 37190)) (.stop 384 3201 7234 92356)),
(.split 9 (.stop 0 129 66 643) (.stop 512 129 4674 92357)),
(.split 4 (.split 17 (.stop 704 2177 10882 35203) (.stop 704 257 54659 14532)) (.stop 2560 385 578 92358)),
(.split 8 (.stop 0 193 450 1027) (.split 1 (.stop 58304 55809 13890 417027) (.stop 1664 14081 1155 266244))),
(.split 5 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661)),
(.split 9 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 1 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 3 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100))⟩
set_option maxHeartbeats 1200000 in
theorem ban27 : Removed atlas 25 1 3 := removed (C:=cv27) (by decide +kernel)
def cv28 : Cover := ⟨(.split 5 (.stop 0 321 642 708) (.split 7 (.stop 1664 577 322 23045) (.split 16 (.stop 46144 11905 139394 93892) (.split 1 (.stop 50560 8577 66822 1508999) (.split 2 (.stop 192 66 67 192) (.stop 22080 10369 196 23049)))))),
(.split 14 (.stop 192 321 1090 192) (.split 8 (.stop 2240 129 8066 6085) (.stop 1664 10817 72898 329483))),
(.split 4 (.split 8 (.stop 704 257 14850 5891) (.stop 15488 577 24258 168964)) (.stop 2560 385 578 92358)),
(.split 9 (.split 1 (.split 8 (.split 5 (.stop 0 65 67 0) (.stop 27328 19521 31746 69251)) (.stop 128 577 1219 23045)) (.stop 128 833 19395 3588)) (.stop 1408 1537 1346 92359)),
(.split 5 (.stop 0 385 1474 707) (.stop 256 1793 133698 58307)),
(.split 5 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 1 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 3 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100))⟩
set_option maxHeartbeats 1200000 in
theorem ban28 : Removed atlas 29 1 3 := removed (C:=cv28) (by decide +kernel)
def cv29 : Cover := ⟨(.split 5 (.stop 0 321 642 708) (.split 7 (.stop 1664 577 322 23045) (.split 11 (.split 2 (.stop 0 833 585 0) (.stop 5440 2561 4802 6022)) (.stop 832 129 3 3078)))),
(.split 14 (.stop 64 321 326 64) (.split 6 (.stop 704 2370 21830 704) (.stop 128 1345 14533 35210))),
(.split 4 (.split 8 (.stop 704 257 14850 5891) (.stop 15488 577 24258 168964)) (.stop 2560 385 578 92358)),
(.split 22 (.stop 128 3073 9090 131) (.stop 512 18817 1189186 328260)),
(.split 5 (.stop 0 385 1474 707) (.stop 256 1793 133698 58307)),
(.split 5 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 1 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 3 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100))⟩
set_option maxHeartbeats 1200000 in
theorem ban29 : Removed atlas 29 2 3 := removed (C:=cv29) (by decide +kernel)
def cv30 : Cover := ⟨(.split 6 (.stop 0 641 322 707) (.split 8 (.stop 1664 577 322 23046) (.split 12 (.split 0 (.stop 10816 47745 1154 9989) (.stop 6464 1153 56002 1412)) (.stop 2048 449 131 6279)))),
(.split 14 (.stop 192 321 1090 192) (.split 5 (.stop 320 2370 7239 320) (.stop 1664 10177 105730 243147))),
(.split 4 (.split 6 (.stop 704 1025 6658 7939) (.stop 1280 193 40067 38852)) (.stop 2560 385 578 92358)),
(.split 24 (.stop 0 2945 386 899) (.stop 1856 1409 69253 218822)),
(.split 5 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 8 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 1 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 3 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100))⟩
set_option maxHeartbeats 1200000 in
theorem ban30 : Removed atlas 30 1 3 := removed (C:=cv30) (by decide +kernel)
def cv31 : Cover := ⟨(.split 11 (.split 24 (.stop 0 2625 1861 0) (.stop 0 1729 3843 415814)) (.stop 512 1 1858 1092)),
(.split 14 (.stop 64 321 326 64) (.split 19 (.stop 64 129 259 4550) (.stop 64 1089 130 23047))),
(.split 4 (.split 8 (.stop 704 641 22914 15491) (.stop 2816 25793 29122 446212)) (.stop 2560 385 578 92358)),
(.split 22 (.stop 128 3073 9090 131) (.stop 512 18817 1189186 328260)),
(.split 16 (.stop 0 1409 3138 1220) (.stop 128 577 29123 54660)),
(.split 12 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 1 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 3 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100))⟩
set_option maxHeartbeats 1200000 in
theorem ban31 : Removed atlas 32 2 3 := removed (C:=cv31) (by decide +kernel)
def cv32 : Cover := ⟨(.split 6 (.split 19 (.split 16 (.stop 3008 2945 5890 207877) (.split 9 (.stop 128 67 324 128) (.stop 3 68 455 3))) (.stop 0 1 1028 23045)) (.stop 64 1217 3588 37637)),
(.split 7 (.stop 64 257 514 1093) (.stop 0 641 1154 13319)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 6 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068)),
(.split 22 (.stop 0 4609 898 260) (.stop 3776 9089 601859 102084)),
(.split 1 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 3 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100))⟩
set_option maxHeartbeats 1200000 in
theorem ban32 : Removed atlas 34 0 3 := removed (C:=cv32) (by decide +kernel)
def cv33 : Cover := ⟨(.split 8 (.split 12 (.split 0 (.split 11 (.stop 0 66 324 0) (.split 3 (.stop 14144 36417 9219 130056) (.stop 512 7041 46147 1092))) (.stop 8704 257 102082 55878)) (.stop 512 1 1092 1862)) (.stop 1600 2241 76546 6019)),
(.split 14 (.stop 192 321 1090 192) (.split 5 (.stop 704 513 258 10695) (.stop 2624 5377 58306 151947))),
(.split 4 (.split 7 (.stop 128 1 3778 4803) (.stop 512 2561 4162 10179)) (.stop 2560 385 578 92358)),
(.split 7 (.split 1 (.stop 192 641 5506 10883) (.stop 128 833 19395 3588)) (.stop 1920 257 2371 60741)),
(.split 5 (.stop 0 577 130 516) (.stop 7040 3457 226115 206660)),
(.split 5 (.stop 0 1537 450 196) (.stop 832 129 19395 3588)),
(.split 1 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 3 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100))⟩
set_option maxHeartbeats 1200000 in
theorem ban33 : Removed atlas 36 1 3 := removed (C:=cv33) (by decide +kernel)
def cv34 : Cover := ⟨(.split 2 (.split 5 (.stop 1024 705 5122 10563) (.split 0 (.stop 704 1345 19206 51207) (.stop 10816 1793 10882 55878))) (.stop 384 3201 92354 7236)),
(.split 4 (.stop 0 513 66 259) (.stop 128 513 4675 92359)),
(.split 8 (.stop 0 449 194 1028) (.split 5 (.stop 960 769 66 23044) (.stop 128 577 18180 9669))),
(.split 2 (.stop 0 449 194 1028) (.split 0 (.stop 3008 2817 66 23044) (.stop 128 449 15748 14533))),
(.split 4 (.stop 0 1025 130 260) (.stop 64 1089 130 23045)),
(.split 0 (.stop 0 2241 2562 643) (.stop 6272 1025 94786 70468)),
(.split 9 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 2 (.stop 0 129 578 708) (.stop 0 577 19395 18180))⟩
set_option maxHeartbeats 1200000 in
theorem ban34 : Removed atlas 37 3 3 := removed (C:=cv34) (by decide +kernel)
def cv35 : Cover := ⟨(.split 2 (.split 4 (.split 0 (.stop 0 65 2373 0) (.split 1 (.stop 0 67 68 0) (.stop 0 322 453 0))) (.stop 1280 1537 1475 92358)) (.stop 384 3201 92354 7236)),
(.split 4 (.stop 0 513 66 259) (.stop 128 513 4675 92359)),
(.split 9 (.split 5 (.split 8 (.stop 0 65 66 0) (.stop 1280 193 38852 40069)) (.stop 128 577 1218 23043)) (.stop 1344 130 2819 92358)),
(.split 2 (.stop 0 449 194 1028) (.split 0 (.stop 3008 2817 66 23044) (.stop 128 449 15748 14533))),
(.split 4 (.stop 0 1025 130 260) (.stop 64 1089 130 23045)),
(.split 0 (.stop 0 2241 2562 643) (.stop 6272 1025 94786 70468)),
(.split 8 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 2 (.stop 0 129 578 708) (.stop 0 577 19395 18180))⟩
set_option maxHeartbeats 1200000 in
theorem ban35 : Removed atlas 38 3 3 := removed (C:=cv35) (by decide +kernel)
def cv36 : Cover := ⟨(.split 2 (.split 7 (.stop 0 65 4293 0) (.split 0 (.stop 92352 41601 38274 814662) (.split 1 (.stop 12160 33921 23044 83973) (.stop 0 322 454 0)))) (.stop 384 3201 92354 7236)),
(.split 4 (.stop 0 513 66 259) (.stop 128 513 4675 92359)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 4 (.stop 0 1025 130 260) (.stop 64 1089 130 23045)),
(.split 0 (.stop 0 2241 2562 643) (.stop 6272 1025 94786 70468)),
(.split 5 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 2 (.stop 0 129 578 708) (.stop 0 577 19395 18180))⟩
set_option maxHeartbeats 1200000 in
theorem ban36 : Removed atlas 39 0 3 := removed (C:=cv36) (by decide +kernel)
def cv37 : Cover := ⟨(.split 2 (.split 7 (.stop 0 65 4293 0) (.split 22 (.stop 79936 46145 121603 2921990) (.stop 104576 33025 415811 278340))) (.stop 384 3201 92354 7236)),
(.split 4 (.stop 0 513 66 259) (.stop 128 513 4675 92359)),
(.split 9 (.stop 0 1281 386 707) (.split 21 (.stop 38848 27521 23938 1814214) (.stop 176192 15361 346498 15452873))),
(.split 2 (.stop 0 449 194 1028) (.split 0 (.stop 3008 2817 66 23044) (.stop 128 449 15748 14533))),
(.split 4 (.stop 0 1025 130 260) (.stop 64 1089 130 23045)),
(.split 0 (.stop 0 2241 2562 643) (.stop 6272 1025 94786 70468)),
(.split 5 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 2 (.stop 0 129 578 708) (.stop 0 577 19395 18180))⟩
set_option maxHeartbeats 1200000 in
theorem ban37 : Removed atlas 39 1 3 := removed (C:=cv37) (by decide +kernel)
def cv38 : Cover := ⟨(.split 2 (.split 4 (.split 0 (.stop 0 65 2373 0) (.split 1 (.stop 0 67 68 0) (.stop 0 322 453 0))) (.stop 1280 1537 1475 92358)) (.stop 384 3201 92354 7236)),
(.split 4 (.stop 0 513 66 259) (.stop 128 513 4675 92359)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 4 (.stop 0 1025 130 260) (.stop 64 1089 130 23045)),
(.split 0 (.stop 0 2241 2562 643) (.stop 6272 1025 94786 70468)),
(.split 9 (.split 1 (.stop 192 129 386 2627) (.stop 1664 833 29124 52229)) (.stop 1728 897 43717 42503)),
(.split 2 (.stop 0 129 578 708) (.stop 0 577 19395 18180))⟩
set_option maxHeartbeats 1200000 in
theorem ban38 : Removed atlas 40 0 3 := removed (C:=cv38) (by decide +kernel)
def cv39 : Cover := ⟨(.split 2 (.split 7 (.stop 1024 705 7298 1859) (.stop 384 3201 7236 92358)) (.stop 384 3201 92354 7236)),
(.split 4 (.stop 0 513 66 259) (.stop 128 513 4675 92359)),
(.split 7 (.stop 0 193 450 1027) (.split 5 (.stop 3008 2817 66 23043) (.stop 128 449 14532 15749))),
(.split 2 (.stop 0 449 194 1028) (.split 0 (.stop 3008 2817 66 23044) (.stop 128 449 15748 14533))),
(.split 4 (.stop 0 1025 130 260) (.stop 64 1089 130 23045)),
(.split 0 (.stop 0 2241 2562 643) (.stop 6272 1025 94786 70468)),
(.split 5 (.stop 0 2241 2562 643) (.stop 6272 1025 94786 70468)),
(.split 2 (.stop 0 129 578 708) (.stop 0 577 19395 18180))⟩
set_option maxHeartbeats 1200000 in
theorem ban39 : Removed atlas 43 3 3 := removed (C:=cv39) (by decide +kernel)
def cv40 : Cover := ⟨(.split 2 (.split 4 (.split 0 (.stop 0 65 2373 0) (.split 1 (.stop 0 67 68 0) (.stop 0 322 453 0))) (.stop 1280 1537 1475 92358)) (.stop 384 3201 92354 7236)),
(.split 4 (.stop 0 513 66 259) (.stop 128 513 4675 92359)),
(.split 7 (.split 9 (.stop 192 513 8450 3587) (.stop 128 3778 121541 108166)) (.stop 1920 257 2370 60740)),
(.split 2 (.stop 0 449 194 1028) (.split 0 (.stop 3008 2817 66 23044) (.stop 128 449 15748 14533))),
(.split 4 (.stop 0 1025 130 260) (.stop 64 1089 130 23045)),
(.split 0 (.stop 0 2241 2562 643) (.stop 6272 1025 94786 70468)),
(.split 5 (.stop 0 1537 450 196) (.stop 832 129 19395 3588)),
(.split 2 (.stop 0 129 578 708) (.stop 0 577 19395 18180))⟩
set_option maxHeartbeats 1200000 in
theorem ban40 : Removed atlas 44 3 3 := removed (C:=cv40) (by decide +kernel)
def cv41 : Cover := ⟨(.split 2 (.split 9 (.stop 128 1 1476 4293) (.stop 21952 9729 2050 46148)) (.stop 384 3201 92354 7236)),
(.split 4 (.stop 0 513 66 259) (.stop 128 513 4675 92359)),
(.split 5 (.split 22 (.stop 64 129 450 9476) (.stop 59264 219521 2166850 22121412)) (.stop 576 129 8450 9669)),
(.split 2 (.stop 0 449 194 1028) (.split 0 (.stop 3008 2817 66 23044) (.stop 128 449 15748 14533))),
(.split 4 (.stop 0 1025 130 260) (.stop 64 1089 130 23045)),
(.split 0 (.stop 0 2241 2562 643) (.stop 6272 1025 94786 70468)),
(.split 11 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 2 (.stop 0 129 578 708) (.stop 0 577 19395 18180))⟩
set_option maxHeartbeats 1200000 in
theorem ban41 : Removed atlas 45 1 3 := removed (C:=cv41) (by decide +kernel)
def cv42 : Cover := ⟨(.split 2 (.split 9 (.stop 128 1 1476 4293) (.stop 21952 9729 2050 46148)) (.stop 384 3201 92354 7236)),
(.split 4 (.stop 0 513 66 259) (.stop 128 513 4675 92359)),
(.split 17 (.stop 0 897 1410 3523) (.stop 128 8129 441346 98437)),
(.split 2 (.stop 0 449 194 1028) (.split 0 (.stop 3008 2817 66 23044) (.stop 128 449 15748 14533))),
(.split 4 (.stop 0 1025 130 260) (.stop 64 1089 130 23045)),
(.split 0 (.stop 0 2241 2562 643) (.stop 6272 1025 94786 70468)),
(.split 1 (.split 11 (.stop 640 257 3971 4485) (.stop 4544 1 706 17796)) (.stop 1664 833 29123 52228)),
(.split 2 (.stop 0 129 578 708) (.stop 0 577 19395 18180))⟩
set_option maxHeartbeats 1200000 in
theorem ban42 : Removed atlas 45 2 3 := removed (C:=cv42) (by decide +kernel)
def cv43 : Cover := ⟨(.split 2 (.split 4 (.split 0 (.stop 0 65 2373 0) (.split 1 (.stop 0 67 68 0) (.stop 0 322 453 0))) (.stop 1280 1537 1475 92358)) (.stop 384 3201 92354 7236)),
(.split 4 (.stop 0 513 66 259) (.stop 128 513 4675 92359)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 4 (.stop 0 1025 130 260) (.stop 64 1089 130 23045)),
(.split 0 (.stop 0 2241 2562 643) (.stop 6272 1025 94786 70468)),
(.split 6 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 2 (.stop 0 129 578 708) (.stop 0 577 19395 18180))⟩
set_option maxHeartbeats 1200000 in
theorem ban43 : Removed atlas 46 0 3 := removed (C:=cv43) (by decide +kernel)
def cv44 : Cover := ⟨(.split 2 (.split 4 (.split 0 (.stop 0 65 2373 0) (.split 1 (.stop 0 67 68 0) (.stop 0 322 453 0))) (.stop 1280 1537 1475 92358)) (.stop 384 3201 92354 7236)),
(.split 4 (.stop 0 513 66 259) (.stop 128 513 4675 92359)),
(.split 9 (.stop 0 641 1026 707) (.split 12 (.stop 1792 1 2949 5127) (.stop 512 2497 901 13766))),
(.split 2 (.stop 0 449 194 1028) (.split 0 (.stop 3008 2817 66 23044) (.stop 128 449 15748 14533))),
(.split 4 (.stop 0 1025 130 260) (.stop 64 1089 130 23045)),
(.split 0 (.stop 0 2241 2562 643) (.stop 6272 1025 94786 70468)),
(.split 6 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 2 (.stop 0 129 578 708) (.stop 0 577 19395 18180))⟩
set_option maxHeartbeats 1200000 in
theorem ban44 : Removed atlas 46 1 3 := removed (C:=cv44) (by decide +kernel)
def cv45 : Cover := ⟨(.split 2 (.split 4 (.split 0 (.stop 0 65 2373 0) (.split 1 (.stop 0 67 68 0) (.stop 0 322 453 0))) (.stop 1280 1537 1475 92358)) (.stop 384 3201 92354 7236)),
(.split 4 (.stop 0 513 66 259) (.stop 128 513 4675 92359)),
(.split 9 (.split 6 (.split 7 (.stop 0 65 66 0) (.stop 64 321 770 23046)) (.stop 1280 193 40067 38852)) (.stop 128 2817 1346 92359)),
(.split 2 (.stop 0 449 194 1028) (.split 0 (.stop 3008 2817 66 23044) (.stop 128 449 15748 14533))),
(.split 4 (.stop 0 1025 130 260) (.stop 64 1089 130 23045)),
(.split 0 (.stop 0 2241 2562 643) (.stop 6272 1025 94786 70468)),
(.split 6 (.stop 0 385 1474 707) (.stop 256 1793 133698 58307)),
(.split 2 (.stop 0 129 578 708) (.stop 0 577 19395 18180))⟩
set_option maxHeartbeats 1200000 in
theorem ban45 : Removed atlas 47 3 3 := removed (C:=cv45) (by decide +kernel)
def cv46 : Cover := ⟨(.split 2 (.split 4 (.split 0 (.stop 0 65 2373 0) (.split 1 (.stop 0 67 68 0) (.stop 0 322 453 0))) (.stop 1280 1537 1475 92358)) (.stop 384 3201 92354 7236)),
(.split 4 (.stop 0 513 66 259) (.stop 128 513 4675 92359)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 4 (.stop 0 1025 130 260) (.stop 64 1089 130 23045)),
(.split 0 (.stop 0 2241 2562 643) (.stop 6272 1025 94786 70468)),
(.split 19 (.split 7 (.stop 320 1 4738 325) (.stop 384 2689 51012 41286)) (.stop 1280 3905 393925 463238)),
(.split 2 (.stop 0 129 578 708) (.stop 0 577 19395 18180))⟩
set_option maxHeartbeats 1200000 in
theorem ban46 : Removed atlas 48 0 3 := removed (C:=cv46) (by decide +kernel)
def cv47 : Cover := ⟨(.split 2 (.split 4 (.split 0 (.stop 0 65 2373 0) (.split 1 (.stop 0 67 68 0) (.stop 0 322 453 0))) (.stop 1280 1537 1475 92358)) (.stop 384 3201 92354 7236)),
(.split 4 (.stop 0 513 66 259) (.stop 128 513 4675 92359)),
(.split 12 (.stop 0 129 2 195) (.split 6 (.stop 128 321 2 1668) (.stop 128 1985 9667 15748))),
(.split 2 (.stop 0 449 194 1028) (.split 0 (.stop 3008 2817 66 23044) (.stop 128 449 15748 14533))),
(.split 4 (.stop 0 1025 130 260) (.stop 64 1089 130 23045)),
(.split 0 (.stop 0 2241 2562 643) (.stop 6272 1025 94786 70468)),
(.split 11 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 2 (.stop 0 129 578 708) (.stop 0 577 19395 18180))⟩
set_option maxHeartbeats 1200000 in
theorem ban47 : Removed atlas 48 1 3 := removed (C:=cv47) (by decide +kernel)
def cv48 : Cover := ⟨(.split 2 (.split 4 (.split 0 (.stop 0 65 2373 0) (.split 1 (.stop 0 67 68 0) (.stop 0 322 453 0))) (.stop 1280 1537 1475 92358)) (.stop 384 3201 92354 7236)),
(.split 4 (.stop 0 513 66 259) (.stop 128 513 4675 92359)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 4 (.stop 0 1025 130 260) (.stop 64 1089 130 23045)),
(.split 0 (.stop 0 2241 2562 643) (.stop 6272 1025 94786 70468)),
(.split 19 (.split 7 (.stop 320 1 130 4933) (.stop 57920 29313 35202 1411716)) (.stop 1280 3905 393925 463238)),
(.split 2 (.stop 0 129 578 708) (.stop 0 577 19395 18180))⟩
set_option maxHeartbeats 1200000 in
theorem ban48 : Removed atlas 49 0 3 := removed (C:=cv48) (by decide +kernel)
def cv49 : Cover := ⟨(.split 2 (.split 16 (.split 0 (.stop 1216 641 34629 50182) (.stop 71360 6337 23042 47235)) (.stop 4352 15617 71746 497604)) (.stop 384 3201 92354 7236)),
(.split 4 (.stop 0 513 66 259) (.stop 128 513 4675 92359)),
(.split 12 (.stop 0 129 2 195) (.split 8 (.stop 2816 5505 1218 28931) (.split 21 (.stop 87488 16641 114882 4327686) (.stop 34880 23553 29123 672389)))),
(.split 2 (.stop 0 449 194 1028) (.split 0 (.stop 3008 2817 66 23044) (.stop 128 449 15748 14533))),
(.split 4 (.stop 0 1025 130 260) (.stop 64 1089 130 23045)),
(.split 0 (.stop 0 2241 2562 643) (.stop 6272 1025 94786 70468)),
(.split 11 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 2 (.stop 0 129 578 708) (.stop 0 577 19395 18180))⟩
set_option maxHeartbeats 1200000 in
theorem ban49 : Removed atlas 49 1 3 := removed (C:=cv49) (by decide +kernel)
def cv50 : Cover := ⟨(.split 2 (.split 12 (.split 0 (.stop 0 641 2309 1926) (.stop 12032 1 46146 14019)) (.stop 896 15745 3010 54084)) (.stop 384 3201 92354 7236)),
(.split 4 (.stop 0 513 66 259) (.stop 128 513 4675 92359)),
(.split 17 (.stop 0 3201 258 3523) (.split 8 (.stop 8576 897 66 69251) (.stop 512 2497 1475 115461))),
(.split 2 (.stop 0 449 194 1028) (.split 0 (.stop 3008 2817 66 23044) (.stop 128 449 15748 14533))),
(.split 4 (.stop 0 1025 130 260) (.stop 64 1089 130 23045)),
(.split 0 (.stop 0 2241 2562 643) (.stop 6272 1025 94786 70468)),
(.split 1 (.split 7 (.stop 64 1 2 1605) (.stop 19264 9729 35202 470532)) (.stop 1664 833 29123 52228)),
(.split 2 (.stop 0 129 578 708) (.stop 0 577 19395 18180))⟩
set_option maxHeartbeats 1200000 in
theorem ban50 : Removed atlas 49 2 3 := removed (C:=cv50) (by decide +kernel)
def cv51 : Cover := ⟨(.split 2 (.split 9 (.stop 640 257 7362 1860) (.split 0 (.stop 14528 1 5890 194505) (.stop 14208 1921 14532 104520))) (.stop 384 3201 92354 7236)),
(.split 4 (.stop 0 513 66 259) (.stop 128 513 4675 92359)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 4 (.stop 0 1025 130 260) (.stop 64 1089 130 23045)),
(.split 0 (.stop 0 2241 2562 643) (.stop 6272 1025 94786 70468)),
(.split 5 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068)),
(.split 2 (.stop 0 129 578 708) (.stop 0 577 19395 18180))⟩
set_option maxHeartbeats 1200000 in
theorem ban51 : Removed atlas 50 0 3 := removed (C:=cv51) (by decide +kernel)
def cv52 : Cover := ⟨(.split 2 (.split 9 (.stop 640 257 7362 1860) (.split 0 (.stop 14528 1 5890 194505) (.stop 14208 1921 14532 104520))) (.stop 384 3201 92354 7236)),
(.split 4 (.stop 0 513 66 259) (.stop 128 513 4675 92359)),
(.split 8 (.stop 128 3073 642 707) (.split 16 (.stop 512 1985 46150 512) (.split 9 (.stop 576 129 5828 115462) (.stop 259 68 455 259)))),
(.split 2 (.stop 0 449 194 1028) (.split 0 (.stop 3008 2817 66 23044) (.stop 128 449 15748 14533))),
(.split 4 (.stop 0 1025 130 260) (.stop 64 1089 130 23045)),
(.split 0 (.stop 0 2241 2562 643) (.stop 6272 1025 94786 70468)),
(.split 5 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068)),
(.split 2 (.stop 0 129 578 708) (.stop 0 577 19395 18180))⟩
set_option maxHeartbeats 1200000 in
theorem ban52 : Removed atlas 50 1 3 := removed (C:=cv52) (by decide +kernel)
def cv53 : Cover := ⟨(.split 2 (.split 6 (.split 0 (.stop 1280 23041 18498 255301) (.split 1 (.stop 1280 24129 23043 56132) (.stop 0 322 453 0))) (.stop 64 1217 3589 37638)) (.stop 384 3201 92354 7236)),
(.split 4 (.stop 0 513 66 259) (.stop 128 513 4675 92359)),
(.split 6 (.stop 0 705 450 1539) (.split 5 (.stop 4928 897 117891 111812) (.split 7 (.stop 192 321 67 192) (.stop 128 2689 323 46151)))),
(.split 2 (.stop 0 449 194 1028) (.split 0 (.stop 3008 2817 66 23044) (.stop 128 449 15748 14533))),
(.split 4 (.stop 0 1025 130 260) (.stop 64 1089 130 23045)),
(.split 0 (.stop 0 2241 2562 643) (.stop 6272 1025 94786 70468)),
(.split 8 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693)),
(.split 2 (.stop 0 129 578 708) (.stop 0 577 19395 18180))⟩
set_option maxHeartbeats 1200000 in
theorem ban53 : Removed atlas 51 3 3 := removed (C:=cv53) (by decide +kernel)
def cv54 : Cover := ⟨(.split 2 (.split 4 (.split 0 (.stop 0 65 2373 0) (.split 1 (.stop 0 67 68 0) (.stop 0 322 453 0))) (.stop 1280 1537 1475 92358)) (.stop 384 3201 92354 7236)),
(.split 4 (.stop 0 513 66 259) (.stop 128 513 4675 92359)),
(.split 8 (.split 9 (.stop 192 513 3586 8451) (.stop 2048 1858 66821 9670)) (.stop 1920 257 2371 60741)),
(.split 2 (.stop 0 449 194 1028) (.split 0 (.stop 3008 2817 66 23044) (.stop 128 449 15748 14533))),
(.split 4 (.stop 0 1025 130 260) (.stop 64 1089 130 23045)),
(.split 0 (.stop 0 2241 2562 643) (.stop 6272 1025 94786 70468)),
(.split 6 (.stop 0 577 130 516) (.stop 7040 3457 226115 206660)),
(.split 2 (.stop 0 129 578 708) (.stop 0 577 19395 18180))⟩
set_option maxHeartbeats 1200000 in
theorem ban54 : Removed atlas 52 3 3 := removed (C:=cv54) (by decide +kernel)
def cv55 : Cover := ⟨(.split 2 (.split 4 (.split 0 (.stop 0 65 2373 0) (.split 1 (.stop 0 67 68 0) (.stop 0 322 453 0))) (.stop 1280 1537 1475 92358)) (.stop 384 3201 92354 7236)),
(.split 4 (.stop 0 513 66 259) (.stop 128 513 4675 92359)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 4 (.stop 0 1025 130 260) (.stop 64 1089 130 23045)),
(.split 0 (.stop 0 2241 2562 643) (.stop 6272 1025 94786 70468)),
(.split 8 (.stop 0 1281 258 259) (.stop 128 577 18179 9668)),
(.split 2 (.stop 0 129 578 708) (.stop 0 577 19395 18180))⟩
set_option maxHeartbeats 1200000 in
theorem ban55 : Removed atlas 53 0 3 := removed (C:=cv55) (by decide +kernel)
def cv56 : Cover := ⟨(.split 3 (.split 8 (.stop 0 65 4292 0) (.split 16 (.stop 104384 66049 222722 46147) (.stop 117440 14657 207876 9627016))) (.stop 384 3201 92355 7237)),
(.split 4 (.stop 0 65 514 260) (.stop 512 129 4674 92358)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 6 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 2 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 4 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 0 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661))⟩
set_option maxHeartbeats 1200000 in
theorem ban56 : Removed atlas 54 0 3 := removed (C:=cv56) (by decide +kernel)
def cv57 : Cover := ⟨(.split 3 (.split 8 (.stop 0 65 4292 0) (.split 0 (.stop 34752 11265 28674 51267) (.split 1 (.stop 12160 41601 23044 1742473) (.stop 128 66 454 128)))) (.stop 384 3201 92355 7237)),
(.split 4 (.stop 0 65 514 260) (.stop 512 129 4674 92358)),
(.split 3 (.stop 0 449 194 1028) (.split 0 (.stop 960 769 66 23044) (.stop 128 577 18180 9669))),
(.split 9 (.stop 0 1281 386 707) (.split 16 (.stop 2880 13313 5507 369606) (.stop 0 66 9673 0))),
(.split 6 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 2 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 4 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 0 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661))⟩
set_option maxHeartbeats 1200000 in
theorem ban57 : Removed atlas 54 1 3 := removed (C:=cv57) (by decide +kernel)
def cv58 : Cover := ⟨(.split 3 (.split 8 (.stop 0 65 4292 0) (.split 17 (.stop 79936 46145 201603 1401991) (.stop 14336 4225 27971 512583))) (.stop 384 3201 92355 7237)),
(.split 4 (.stop 0 65 514 260) (.stop 512 129 4674 92358)),
(.split 3 (.stop 0 449 194 1028) (.split 0 (.stop 960 769 66 23044) (.stop 128 577 18180 9669))),
(.split 9 (.stop 0 1281 386 707) (.split 11 (.stop 192 385 6790 5895) (.stop 512 2497 898 13767))),
(.split 6 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 2 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 4 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 0 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661))⟩
set_option maxHeartbeats 1200000 in
theorem ban58 : Removed atlas 54 2 3 := removed (C:=cv58) (by decide +kernel)
def cv59 : Cover := ⟨(.split 3 (.split 4 (.split 1 (.stop 0 65 2374 0) (.split 0 (.stop 0 67 68 0) (.stop 0 322 453 0))) (.stop 1536 1281 1474 92357)) (.stop 384 3201 92355 7237)),
(.split 4 (.stop 0 65 514 260) (.stop 512 129 4674 92358)),
(.split 3 (.stop 0 449 194 1028) (.split 0 (.stop 960 769 66 23044) (.stop 128 577 18180 9669))),
(.split 9 (.split 6 (.split 7 (.stop 0 65 66 0) (.stop 1280 193 38852 40069)) (.stop 128 577 1218 23043)) (.stop 1344 1410 1539 92358)),
(.split 7 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 2 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 4 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 0 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661))⟩
set_option maxHeartbeats 1200000 in
theorem ban59 : Removed atlas 55 3 3 := removed (C:=cv59) (by decide +kernel)
def cv60 : Cover := ⟨(.split 3 (.split 4 (.split 1 (.stop 0 65 2374 0) (.split 0 (.stop 0 67 68 0) (.stop 0 322 453 0))) (.stop 1536 1281 1474 92357)) (.stop 384 3201 92355 7237)),
(.split 4 (.stop 0 65 514 260) (.stop 512 129 4674 92358)),
(.split 3 (.stop 0 449 194 1028) (.split 0 (.stop 960 769 66 23044) (.stop 128 577 18180 9669))),
(.split 7 (.stop 128 3073 642 4739) (.split 21 (.stop 1600 385 103619 62084) (.stop 384 3265 9666 59525))),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 2 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 4 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 0 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661))⟩
set_option maxHeartbeats 1200000 in
theorem ban60 : Removed atlas 56 1 3 := removed (C:=cv60) (by decide +kernel)
def cv61 : Cover := ⟨(.split 3 (.split 11 (.split 9 (.stop 768 8705 322 11014) (.stop 12032 45697 30274 92357)) (.stop 512 1 1859 1093)) (.stop 384 3201 92355 7237)),
(.split 4 (.stop 0 65 514 260) (.stop 512 129 4674 92358)),
(.split 3 (.stop 0 449 194 1028) (.split 0 (.stop 960 769 66 23044) (.stop 128 577 18180 9669))),
(.split 7 (.stop 128 3073 642 4739) (.split 5 (.split 8 (.stop 256 2625 46150 256) (.stop 0 450 323 0)) (.stop 128 2177 51012 12101))),
(.split 21 (.stop 0 6273 5762 4099) (.stop 3968 18625 1068803 787909)),
(.split 2 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 4 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 0 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661))⟩
set_option maxHeartbeats 1200000 in
theorem ban61 : Removed atlas 56 2 3 := removed (C:=cv61) (by decide +kernel)
def cv62 : Cover := ⟨(.split 3 (.split 11 (.split 8 (.stop 512 3009 2 3141) (.stop 3712 17025 2371 466885)) (.stop 512 1 1859 1093)) (.stop 384 3201 92355 7237)),
(.split 4 (.stop 0 65 514 260) (.stop 512 129 4674 92358)),
(.split 3 (.stop 0 449 194 1028) (.split 0 (.stop 960 769 66 23044) (.stop 128 577 18180 9669))),
(.split 5 (.stop 0 257 898 195) (.split 17 (.stop 512 1985 46149 512) (.split 9 (.stop 576 129 5828 115461) (.stop 256 68 455 256)))),
(.split 21 (.stop 0 6273 5762 4099) (.stop 3968 18625 1068803 787909)),
(.split 2 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 4 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 0 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661))⟩
set_option maxHeartbeats 1200000 in
theorem ban62 : Removed atlas 57 2 3 := removed (C:=cv62) (by decide +kernel)
def cv63 : Cover := ⟨(.split 3 (.split 8 (.stop 1024 705 1858 7299) (.stop 384 3201 7235 92357)) (.stop 384 3201 92355 7237)),
(.split 4 (.stop 0 65 514 260) (.stop 512 129 4674 92358)),
(.split 3 (.stop 0 449 194 1028) (.split 0 (.stop 960 769 66 23044) (.stop 128 577 18180 9669))),
(.split 8 (.stop 0 193 450 1027) (.split 5 (.stop 960 769 66 23043) (.stop 128 577 9668 18181))),
(.split 5 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661)),
(.split 2 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 4 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 0 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661))⟩
set_option maxHeartbeats 1200000 in
theorem ban63 : Removed atlas 58 3 3 := removed (C:=cv63) (by decide +kernel)
def cv64 : Cover := ⟨(.split 3 (.split 9 (.stop 128 1 4292 1477) (.stop 7616 24065 2050 46148)) (.stop 384 3201 92355 7237)),
(.split 4 (.stop 0 65 514 260) (.stop 512 129 4674 92358)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 16 (.stop 0 3137 2946 1796) (.stop 2304 769 104515 201796)),
(.split 2 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 4 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 0 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661))⟩
set_option maxHeartbeats 1200000 in
theorem ban64 : Removed atlas 60 0 3 := removed (C:=cv64) (by decide +kernel)
def cv65 : Cover := ⟨(.split 3 (.split 9 (.stop 128 1 4292 1477) (.stop 7616 24065 2050 46148)) (.stop 384 3201 92355 7237)),
(.split 4 (.stop 0 65 514 260) (.stop 512 129 4674 92358)),
(.split 3 (.stop 0 449 194 1028) (.split 0 (.stop 960 769 66 23044) (.stop 128 577 18180 9669))),
(.split 6 (.split 22 (.stop 192 641 6595 20100) (.stop 6528 24449 235842 2183876)) (.stop 576 129 8450 9669)),
(.split 21 (.stop 0 6273 5762 4099) (.stop 3968 18625 1068803 787909)),
(.split 2 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 4 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 0 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661))⟩
set_option maxHeartbeats 1200000 in
theorem ban65 : Removed atlas 60 2 3 := removed (C:=cv65) (by decide +kernel)
def cv66 : Cover := ⟨(.split 3 (.split 4 (.split 1 (.stop 0 65 2374 0) (.split 0 (.stop 0 67 68 0) (.stop 0 322 453 0))) (.stop 1536 1281 1474 92357)) (.stop 384 3201 92355 7237)),
(.split 4 (.stop 0 65 514 260) (.stop 512 129 4674 92358)),
(.split 3 (.stop 0 449 194 1028) (.split 0 (.stop 960 769 66 23044) (.stop 128 577 18180 9669))),
(.split 8 (.split 9 (.stop 192 513 8450 3587) (.stop 2048 1858 9669 66822)) (.stop 1920 257 2370 60740)),
(.split 6 (.stop 0 1537 450 196) (.stop 832 129 19395 3588)),
(.split 2 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 4 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 0 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661))⟩
set_option maxHeartbeats 1200000 in
theorem ban66 : Removed atlas 61 3 3 := removed (C:=cv66) (by decide +kernel)
def cv67 : Cover := ⟨(.split 3 (.split 4 (.split 1 (.stop 0 65 2374 0) (.split 0 (.stop 0 67 68 0) (.stop 0 322 453 0))) (.stop 1536 1281 1474 92357)) (.stop 384 3201 92355 7237)),
(.split 4 (.stop 0 65 514 260) (.stop 512 129 4674 92358)),
(.split 3 (.stop 0 449 194 1028) (.split 0 (.stop 960 769 66 23044) (.stop 128 577 18180 9669))),
(.split 9 (.split 5 (.split 8 (.stop 0 65 66 0) (.stop 64 321 770 23046)) (.stop 1280 193 40067 38852)) (.stop 1408 1537 1346 92359)),
(.split 5 (.stop 0 385 1474 707) (.stop 256 1793 133698 58307)),
(.split 2 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 4 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 0 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661))⟩
set_option maxHeartbeats 1200000 in
theorem ban67 : Removed atlas 62 3 3 := removed (C:=cv67) (by decide +kernel)
def cv68 : Cover := ⟨(.split 3 (.split 4 (.split 1 (.stop 0 65 2374 0) (.split 0 (.stop 0 67 68 0) (.stop 0 322 453 0))) (.stop 1536 1281 1474 92357)) (.stop 384 3201 92355 7237)),
(.split 4 (.stop 0 65 514 260) (.stop 512 129 4674 92358)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 5 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 2 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 4 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 0 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661))⟩
set_option maxHeartbeats 1200000 in
theorem ban68 : Removed atlas 63 0 3 := removed (C:=cv68) (by decide +kernel)
def cv69 : Cover := ⟨(.split 3 (.split 4 (.split 1 (.stop 0 65 2374 0) (.split 0 (.stop 0 67 68 0) (.stop 0 322 453 0))) (.stop 1536 1281 1474 92357)) (.stop 384 3201 92355 7237)),
(.split 4 (.stop 0 65 514 260) (.stop 512 129 4674 92358)),
(.split 3 (.stop 0 449 194 1028) (.split 0 (.stop 960 769 66 23044) (.stop 128 577 18180 9669))),
(.split 24 (.stop 0 2945 386 899) (.stop 1856 1409 69253 218822)),
(.split 5 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 2 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 4 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 0 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661))⟩
set_option maxHeartbeats 1200000 in
theorem ban69 : Removed atlas 63 1 3 := removed (C:=cv69) (by decide +kernel)
def cv70 : Cover := ⟨(.split 3 (.split 11 (.split 12 (.stop 0 65 326 0) (.stop 4480 7809 12354 3395)) (.stop 512 1 1859 1093)) (.stop 384 3201 92355 7237)),
(.split 4 (.stop 0 65 514 260) (.stop 512 129 4674 92358)),
(.split 3 (.stop 0 449 194 1028) (.split 0 (.stop 960 769 66 23044) (.stop 128 577 18180 9669))),
(.split 9 (.stop 0 641 1026 707) (.split 22 (.stop 23040 26561 835 526471) (.stop 2816 7361 41412 1030022))),
(.split 5 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 2 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 4 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 0 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661))⟩
set_option maxHeartbeats 1200000 in
theorem ban70 : Removed atlas 63 2 3 := removed (C:=cv70) (by decide +kernel)
def cv71 : Cover := ⟨(.split 3 (.split 4 (.split 1 (.stop 0 65 2374 0) (.split 0 (.stop 0 67 68 0) (.stop 0 322 453 0))) (.stop 1536 1281 1474 92357)) (.stop 384 3201 92355 7237)),
(.split 4 (.stop 0 65 514 260) (.stop 512 129 4674 92358)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 16 (.stop 0 6273 2114 451) (.stop 832 129 82627 59524)),
(.split 2 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 4 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 0 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661))⟩
set_option maxHeartbeats 1200000 in
theorem ban71 : Removed atlas 64 0 3 := removed (C:=cv71) (by decide +kernel)
def cv72 : Cover := ⟨(.split 3 (.split 11 (.split 12 (.stop 0 65 326 0) (.stop 4480 7809 12354 3395)) (.stop 512 1 1859 1093)) (.stop 384 3201 92355 7237)),
(.split 4 (.stop 0 65 514 260) (.stop 512 129 4674 92358)),
(.split 3 (.stop 0 449 194 1028) (.split 0 (.stop 960 769 66 23044) (.stop 128 577 18180 9669))),
(.split 11 (.stop 128 385 258 707) (.split 7 (.stop 128 321 2 1667) (.stop 128 1985 9667 15749))),
(.split 16 (.stop 0 8833 4610 388) (.stop 1280 193 120323 116676)),
(.split 2 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 4 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 0 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661))⟩
set_option maxHeartbeats 1200000 in
theorem ban72 : Removed atlas 64 2 3 := removed (C:=cv72) (by decide +kernel)
def cv73 : Cover := ⟨(.split 3 (.split 4 (.split 1 (.stop 0 65 2374 0) (.split 0 (.stop 0 67 68 0) (.stop 0 322 453 0))) (.stop 1536 1281 1474 92357)) (.stop 384 3201 92355 7237)),
(.split 4 (.stop 0 65 514 260) (.stop 512 129 4674 92358)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 16 (.stop 0 6273 2114 451) (.stop 832 129 82627 59524)),
(.split 2 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 4 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 0 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661))⟩
set_option maxHeartbeats 1200000 in
theorem ban73 : Removed atlas 65 0 3 := removed (C:=cv73) (by decide +kernel)
def cv74 : Cover := ⟨(.split 3 (.split 11 (.split 12 (.stop 0 65 326 0) (.stop 4480 7809 12354 3395)) (.stop 512 1 1859 1093)) (.stop 384 3201 92355 7237)),
(.split 4 (.stop 0 65 514 260) (.stop 512 129 4674 92358)),
(.split 3 (.stop 0 449 194 1028) (.split 0 (.stop 960 769 66 23044) (.stop 128 577 18180 9669))),
(.split 11 (.stop 128 385 258 707) (.split 5 (.stop 2816 5505 1218 28932) (.split 22 (.stop 65600 28801 4226 3190727) (.stop 1088 3713 10883 299078)))),
(.split 16 (.stop 0 1409 3138 1220) (.stop 128 577 29123 54660)),
(.split 2 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 4 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 0 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661))⟩
set_option maxHeartbeats 1200000 in
theorem ban74 : Removed atlas 65 2 3 := removed (C:=cv74) (by decide +kernel)
def cv75 : Cover := ⟨(.split 3 (.split 5 (.split 0 (.stop 14720 2369 10946 229763) (.split 1 (.stop 1280 37057 23043 1313224) (.stop 128 66 453 128))) (.stop 64 1217 37637 3590)) (.stop 384 3201 92355 7237)),
(.split 4 (.stop 0 65 514 260) (.stop 512 129 4674 92358)),
(.split 3 (.stop 0 449 194 1028) (.split 0 (.stop 960 769 66 23044) (.stop 128 577 18180 9669))),
(.split 5 (.stop 0 705 450 1539) (.split 6 (.stop 4928 897 117891 111812) (.split 7 (.stop 192 65 323 192) (.stop 384 2177 578 46151)))),
(.split 7 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693)),
(.split 2 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 4 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 0 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661))⟩
set_option maxHeartbeats 1200000 in
theorem ban75 : Removed atlas 66 3 3 := removed (C:=cv75) (by decide +kernel)
def cv76 : Cover := ⟨(.split 3 (.split 9 (.stop 1408 1281 7362 15429) (.split 1 (.stop 14528 5889 2 194504) (.stop 14208 1921 14533 104519))) (.stop 384 3201 92355 7237)),
(.split 4 (.stop 0 65 514 260) (.stop 512 129 4674 92358)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 6 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068)),
(.split 2 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 4 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 0 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661))⟩
set_option maxHeartbeats 1200000 in
theorem ban76 : Removed atlas 67 0 3 := removed (C:=cv76) (by decide +kernel)
def cv77 : Cover := ⟨(.split 3 (.split 9 (.stop 1408 1281 7362 15429) (.split 1 (.stop 14528 5889 2 194504) (.stop 14208 1921 14533 104519))) (.stop 384 3201 92355 7237)),
(.split 4 (.stop 0 65 514 260) (.stop 512 129 4674 92358)),
(.split 3 (.stop 0 449 194 1028) (.split 0 (.stop 960 769 66 23044) (.stop 128 577 18180 9669))),
(.split 7 (.stop 128 3073 642 707) (.split 21 (.stop 6016 7873 898 93571) (.stop 1664 5825 116675 2272645))),
(.split 6 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068)),
(.split 2 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 4 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 0 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661))⟩
set_option maxHeartbeats 1200000 in
theorem ban77 : Removed atlas 67 1 3 := removed (C:=cv77) (by decide +kernel)
def cv78 : Cover := ⟨(.split 3 (.split 4 (.split 1 (.stop 0 65 2374 0) (.split 0 (.stop 0 67 68 0) (.stop 0 322 453 0))) (.stop 1536 1281 1474 92357)) (.stop 384 3201 92355 7237)),
(.split 4 (.stop 0 65 514 260) (.stop 512 129 4674 92358)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 7 (.stop 0 1281 258 259) (.stop 128 577 18179 9668)),
(.split 2 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 4 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 0 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661))⟩
set_option maxHeartbeats 1200000 in
theorem ban78 : Removed atlas 68 0 3 := removed (C:=cv78) (by decide +kernel)
def cv79 : Cover := ⟨(.split 3 (.split 4 (.split 1 (.stop 0 65 2374 0) (.split 0 (.stop 0 67 68 0) (.stop 0 322 453 0))) (.stop 1536 1281 1474 92357)) (.stop 384 3201 92355 7237)),
(.split 4 (.stop 0 65 514 260) (.stop 512 129 4674 92358)),
(.split 3 (.stop 0 449 194 1028) (.split 0 (.stop 960 769 66 23044) (.stop 128 577 18180 9669))),
(.split 16 (.stop 0 1409 898 3524) (.stop 128 8129 441347 98436)),
(.split 7 (.stop 0 1281 258 259) (.stop 128 577 18179 9668)),
(.split 2 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 4 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 0 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661))⟩
set_option maxHeartbeats 1200000 in
theorem ban79 : Removed atlas 68 1 3 := removed (C:=cv79) (by decide +kernel)
def cv80 : Cover := ⟨(.split 3 (.split 11 (.split 12 (.stop 0 65 326 0) (.stop 4480 7809 12354 3395)) (.stop 512 1 1859 1093)) (.stop 384 3201 92355 7237)),
(.split 4 (.stop 0 65 514 260) (.stop 512 129 4674 92358)),
(.split 3 (.stop 0 449 194 1028) (.split 0 (.stop 960 769 66 23044) (.stop 128 577 18180 9669))),
(.split 5 (.split 22 (.stop 1280 2113 34882 98180) (.stop 16640 114881 787906 12983171)) (.stop 576 129 8451 9668)),
(.split 7 (.stop 0 1281 258 259) (.stop 128 577 18179 9668)),
(.split 2 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 4 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 0 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661))⟩
set_option maxHeartbeats 1200000 in
theorem ban80 : Removed atlas 68 2 3 := removed (C:=cv80) (by decide +kernel)
def cv81 : Cover := ⟨(.split 3 (.split 4 (.split 1 (.stop 0 65 2374 0) (.split 0 (.stop 0 67 68 0) (.stop 0 322 453 0))) (.stop 1536 1281 1474 92357)) (.stop 384 3201 92355 7237)),
(.split 4 (.stop 0 65 514 260) (.stop 512 129 4674 92358)),
(.split 3 (.stop 0 449 194 1028) (.split 0 (.stop 960 769 66 23044) (.stop 128 577 18180 9669))),
(.split 7 (.split 9 (.stop 192 513 3586 8451) (.stop 128 3778 108165 121542)) (.stop 1920 257 2371 60741)),
(.split 5 (.stop 0 577 130 516) (.stop 7040 3457 226115 206660)),
(.split 2 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 4 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 0 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661))⟩
set_option maxHeartbeats 1200000 in
theorem ban81 : Removed atlas 69 3 3 := removed (C:=cv81) (by decide +kernel)
def cv82 : Cover := ⟨(.split 1 (.stop 0 65 1282 707) (.split 3 (.stop 2304 705 14531 13317) (.split 7 (.stop 115456 31425 16836 1205000) (.split 11 (.stop 858432 8449 67844 125894) (.stop 3968 8897 4547 4741))))),
(.split 24 (.stop 64 2817 514 2629) (.stop 0 2307 21831 123977)),
(.split 9 (.stop 0 1281 386 707) (.split 4 (.stop 38848 7425 33538 345286) (.stop 1344 130 2819 92362))),
(.split 4 (.stop 0 1281 386 707) (.split 9 (.stop 38848 33537 7426 345286) (.stop 1344 1410 1539 92362))),
(.split 1 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 2 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 3 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 0 (.stop 0 449 130 643) (.stop 832 129 59522 47363))⟩
set_option maxHeartbeats 1200000 in
theorem ban82 : Removed atlas 70 1 3 := removed (C:=cv82) (by decide +kernel)
def cv83 : Cover := ⟨(.split 1 (.stop 0 65 1282 707) (.split 3 (.stop 2304 705 14531 13317) (.split 9 (.split 0 (.stop 11008 23041 1986 10563) (.stop 128 69 9674 128)) (.stop 17216 5377 7490 23047)))),
(.split 6 (.stop 192 641 130 3142) (.stop 1280 12289 21827 221254)),
(.split 6 (.stop 0 257 898 195) (.split 3 (.stop 10880 2049 58434 1080963) (.stop 253568 19585 240706 980036))),
(.split 4 (.stop 0 1281 386 707) (.split 7 (.stop 19392 8833 15234 783047) (.stop 15040 1409 38850 733191))),
(.split 1 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 2 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 3 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 0 (.stop 0 449 130 643) (.stop 832 129 59522 47363))⟩
set_option maxHeartbeats 1200000 in
theorem ban83 : Removed atlas 71 3 3 := removed (C:=cv83) (by decide +kernel)
def cv84 : Cover := ⟨(.split 1 (.stop 0 65 1282 707) (.split 3 (.stop 2304 705 14531 13317) (.split 8 (.split 0 (.stop 10176 46145 2050 26627) (.stop 128 69 9674 128)) (.stop 3008 24577 7042 20421)))),
(.split 5 (.stop 192 129 642 3142) (.stop 1280 12289 21826 221254)),
(.split 8 (.stop 128 3073 642 4739) (.split 3 (.split 0 (.stop 10176 44865 25986 1411) (.stop 64 321 770 23048)) (.stop 1280 193 38852 40069))),
(.split 4 (.stop 0 1281 386 707) (.split 5 (.stop 55872 18561 11523 1094342) (.stop 769 323 25542 769))),
(.split 1 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 2 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 3 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 0 (.stop 0 449 130 643) (.stop 832 129 59522 47363))⟩
set_option maxHeartbeats 1200000 in
theorem ban84 : Removed atlas 72 3 3 := removed (C:=cv84) (by decide +kernel)
def cv85 : Cover := ⟨(.split 1 (.stop 0 65 1282 707) (.split 3 (.stop 2304 705 14531 13317) (.split 0 (.split 8 (.split 9 (.split 5 (.stop 0 65 66 0) (.stop 25280 2945 39558 39112)) (.stop 1536 1281 1474 92365)) (.stop 25600 48641 48194 31428)) (.stop 128 68 9673 128)))),
(.split 9 (.stop 0 129 66 643) (.stop 512 129 4674 92357)),
(.split 4 (.split 0 (.split 3 (.stop 0 65 66 0) (.stop 1280 193 38852 40069)) (.stop 128 577 1218 23043)) (.stop 1344 130 2819 92358)),
(.split 4 (.stop 0 1281 386 707) (.split 5 (.stop 58304 46977 11394 1074887) (.stop 28160 40513 29122 1333895))),
(.split 1 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 2 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 3 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 0 (.stop 0 449 130 643) (.stop 832 129 59522 47363))⟩
set_option maxHeartbeats 1200000 in
theorem ban85 : Removed atlas 73 3 3 := removed (C:=cv85) (by decide +kernel)
def cv86 : Cover := ⟨(.split 1 (.stop 0 65 1282 707) (.split 3 (.stop 2304 705 14531 13317) (.split 16 (.stop 320 129 770 68) (.stop 0 69 9673 0)))),
(.split 9 (.stop 0 65 130 644) (.stop 128 513 4675 92356)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 1 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 2 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 3 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 0 (.stop 0 449 130 643) (.stop 832 129 59522 47363))⟩
set_option maxHeartbeats 1200000 in
theorem ban86 : Removed atlas 74 0 3 := removed (C:=cv86) (by decide +kernel)
def cv87 : Cover := ⟨(.split 1 (.stop 0 65 1282 707) (.split 3 (.stop 2304 705 14531 13317) (.split 17 (.stop 115456 16065 98756 4646280) (.stop 3008 1 10883 102089)))),
(.split 9 (.stop 0 65 130 644) (.stop 128 513 4675 92356)),
(.split 7 (.stop 0 193 450 1027) (.split 3 (.stop 58304 80001 22338 1241475) (.stop 1280 193 38852 40069))),
(.split 4 (.stop 0 1281 386 707) (.split 11 (.stop 192 385 6790 5895) (.stop 512 2497 898 13767))),
(.split 1 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 2 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 3 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 0 (.stop 0 449 130 643) (.stop 832 129 59522 47363))⟩
set_option maxHeartbeats 1200000 in
theorem ban87 : Removed atlas 74 2 3 := removed (C:=cv87) (by decide +kernel)
def cv88 : Cover := ⟨(.split 1 (.stop 0 65 1282 707) (.split 3 (.stop 2304 705 14531 13317) (.split 21 (.stop 320 129 770 68) (.stop 0 69 9673 0)))),
(.split 24 (.stop 64 513 2818 2629) (.stop 384 7299 240710 255305)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 1 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 2 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 3 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 0 (.stop 0 449 130 643) (.stop 832 129 59522 47363))⟩
set_option maxHeartbeats 1200000 in
theorem ban88 : Removed atlas 75 0 3 := removed (C:=cv88) (by decide +kernel)
def cv89 : Cover := ⟨(.split 1 (.stop 0 65 1282 707) (.split 3 (.stop 2304 705 14531 13317) (.split 8 (.split 11 (.stop 189632 3585 19075 31109) (.split 9 (.stop 366016 755073 251843 210309) (.stop 512 1857 23045 3782))) (.stop 9856 16385 2370 474185)))),
(.split 14 (.stop 192 321 1090 192) (.split 0 (.stop 2240 2817 770 36042) (.stop 1280 8129 27906 165318))),
(.split 7 (.split 3 (.stop 704 3201 53634 34947) (.stop 1280 193 38851 40068)) (.stop 1920 257 2370 60740)),
(.split 4 (.stop 0 1281 386 707) (.split 21 (.stop 2880 13313 5507 369606) (.stop 0 66 9673 0))),
(.split 1 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 2 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 3 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 0 (.stop 0 449 130 643) (.stop 832 129 59522 47363))⟩
set_option maxHeartbeats 1200000 in
theorem ban89 : Removed atlas 75 1 3 := removed (C:=cv89) (by decide +kernel)
def cv90 : Cover := ⟨(.split 1 (.stop 0 65 1282 707) (.split 3 (.stop 2304 705 14531 13317) (.split 5 (.stop 115456 35585 33156 682120) (.stop 0 3713 2 3715)))),
(.split 4 (.stop 64 129 898 837) (.split 0 (.stop 1408 129 195 23050) (.stop 896 4737 2882 46150))),
(.split 9 (.stop 0 641 1026 707) (.split 0 (.stop 92352 8257 21763 42628) (.stop 4864 33217 24259 694278))),
(.split 4 (.stop 0 1281 386 707) (.split 8 (.stop 92352 34305 30082 8259) (.stop 4864 33217 24260 694279))),
(.split 1 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 2 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 3 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 0 (.stop 0 449 130 643) (.stop 832 129 59522 47363))⟩
set_option maxHeartbeats 1200000 in
theorem ban90 : Removed atlas 77 3 3 := removed (C:=cv90) (by decide +kernel)
def cv91 : Cover := ⟨(.split 1 (.stop 0 65 1282 707) (.split 3 (.stop 2304 705 14531 13317) (.split 16 (.stop 320 129 770 68) (.stop 0 69 9673 0)))),
(.split 19 (.stop 64 513 2818 2629) (.stop 384 7299 240710 255305)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 1 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 2 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 3 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 0 (.stop 0 449 130 643) (.stop 832 129 59522 47363))⟩
set_option maxHeartbeats 1200000 in
theorem ban91 : Removed atlas 78 0 3 := removed (C:=cv91) (by decide +kernel)
def cv92 : Cover := ⟨(.split 1 (.stop 0 65 1282 707) (.split 3 (.stop 2304 705 14531 13317) (.split 8 (.stop 23040 10049 3138 215176) (.split 12 (.stop 1853120 39873 213122 181124) (.split 6 (.stop 128 321 66 2441) (.split 17 (.stop 64 1 2 198) (.stop 23168 449 84035 69259))))))),
(.split 19 (.stop 0 129 1284 1478) (.stop 1280 257 29124 72904)),
(.split 4 (.split 9 (.split 3 (.split 0 (.stop 0 65 67 0) (.stop 15872 20993 14146 46147)) (.stop 1280 193 38852 40069)) (.stop 128 2817 1346 92360)) (.stop 1344 130 2819 92358)),
(.split 4 (.stop 0 1281 386 707) (.split 9 (.stop 55872 27393 26243 1318086) (.stop 7360 5505 19522 23044))),
(.split 1 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 2 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 3 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 0 (.stop 0 449 130 643) (.stop 832 129 59522 47363))⟩
set_option maxHeartbeats 1200000 in
theorem ban92 : Removed atlas 78 2 3 := removed (C:=cv92) (by decide +kernel)
def cv93 : Cover := ⟨(.split 1 (.stop 0 65 1282 707) (.split 3 (.stop 2304 705 14531 13317) (.split 16 (.stop 320 129 770 68) (.stop 0 69 9673 0)))),
(.split 19 (.stop 64 513 2818 2629) (.stop 384 7299 240710 255305)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 1 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 2 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 3 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 0 (.stop 0 449 130 643) (.stop 832 129 59522 47363))⟩
set_option maxHeartbeats 1200000 in
theorem ban93 : Removed atlas 79 0 3 := removed (C:=cv93) (by decide +kernel)
def cv94 : Cover := ⟨(.split 1 (.stop 0 65 1282 707) (.split 3 (.stop 2304 705 14531 13317) (.split 16 (.split 17 (.stop 10432 18689 51203 38149) (.stop 8128 20865 90882 207876)) (.stop 294656 43393 65602 24769865)))),
(.split 14 (.stop 64 321 326 64) (.split 0 (.stop 448 897 4164 10630) (.stop 1664 10817 72901 329482))),
(.split 4 (.split 19 (.split 0 (.split 3 (.stop 0 65 67 0) (.stop 1280 193 38853 40070)) (.stop 15488 37057 24258 1348484)) (.stop 128 2817 1346 277191)) (.stop 1344 130 2819 92358)),
(.split 4 (.stop 0 1281 386 707) (.split 11 (.stop 192 385 6790 5895) (.stop 512 2497 898 13767))),
(.split 1 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 2 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 3 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 0 (.stop 0 449 130 643) (.stop 832 129 59522 47363))⟩
set_option maxHeartbeats 1200000 in
theorem ban94 : Removed atlas 79 2 3 := removed (C:=cv94) (by decide +kernel)
def cv95 : Cover := ⟨(.split 1 (.stop 0 65 1282 707) (.split 3 (.stop 2304 705 14531 13317) (.split 16 (.stop 320 129 770 68) (.stop 0 69 9673 0)))),
(.split 19 (.stop 64 513 2818 2629) (.stop 384 7299 240710 255305)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 1 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 2 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 3 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 0 (.stop 0 449 130 643) (.stop 832 129 59522 47363))⟩
set_option maxHeartbeats 1200000 in
theorem ban95 : Removed atlas 80 0 3 := removed (C:=cv95) (by decide +kernel)
def cv96 : Cover := ⟨(.split 1 (.stop 0 65 1282 707) (.split 3 (.stop 2304 705 14531 13317) (.split 17 (.split 12 (.split 0 (.stop 275840 1173377 53442 66372) (.stop 128 70 9675 128)) (.stop 16512 47169 6146 7428)) (.stop 12224 4865 32773 280841)))),
(.split 14 (.stop 64 321 326 64) (.split 0 (.stop 448 897 4164 10630) (.stop 1664 10817 72901 329482))),
(.split 17 (.stop 0 3201 258 3523) (.split 3 (.stop 809792 71553 454658 20187972) (.stop 1280 193 38852 40069))),
(.split 4 (.stop 0 1281 386 707) (.split 5 (.stop 27904 19329 14019 767238) (.stop 27136 102401 131266 2200904))),
(.split 1 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 2 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 3 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 0 (.stop 0 449 130 643) (.stop 832 129 59522 47363))⟩
set_option maxHeartbeats 1200000 in
theorem ban96 : Removed atlas 80 2 3 := removed (C:=cv96) (by decide +kernel)
def cv97 : Cover := ⟨(.split 1 (.stop 0 65 1282 707) (.split 3 (.stop 2304 705 14531 13317) (.split 5 (.split 9 (.stop 19584 48641 2 26757) (.split 0 (.stop 4800 129 10755 269901) (.stop 128 73 9678 128))) (.stop 24704 59137 75331 1101641)))),
(.split 8 (.stop 64 513 258 1093) (.stop 0 641 1155 13319)),
(.split 8 (.stop 128 3073 642 707) (.split 3 (.stop 7232 1665 38402 688196) (.stop 41728 3265 38850 205445))),
(.split 4 (.stop 0 1281 386 707) (.split 5 (.stop 59520 1345 17476 891271) (.stop 67328 3841 167746 3358535))),
(.split 1 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 2 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 3 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 0 (.stop 0 449 130 643) (.stop 832 129 59522 47363))⟩
set_option maxHeartbeats 1200000 in
theorem ban97 : Removed atlas 81 3 3 := removed (C:=cv97) (by decide +kernel)
def cv98 : Cover := ⟨(.split 1 (.stop 0 65 1282 707) (.split 3 (.stop 2304 705 14531 13317) (.split 6 (.split 9 (.stop 136192 17793 3970 79365) (.stop 3840 15873 11523 23046)) (.stop 3072 25217 2371 790345)))),
(.split 7 (.stop 64 257 514 1093) (.stop 0 641 1154 13319)),
(.split 6 (.stop 0 705 450 1539) (.split 3 (.stop 116672 74433 1922 42499) (.stop 1280 193 38852 40069))),
(.split 4 (.stop 0 1281 386 707) (.split 5 (.stop 27904 67329 16195 1397126) (.stop 4096 100353 116674 3635784))),
(.split 1 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 2 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 3 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 0 (.stop 0 449 130 643) (.stop 832 129 59522 47363))⟩
set_option maxHeartbeats 1200000 in
theorem ban98 : Removed atlas 82 3 3 := removed (C:=cv98) (by decide +kernel)
def cv99 : Cover := ⟨(.split 1 (.stop 0 65 1282 707) (.split 3 (.stop 2304 705 14531 13317) (.split 16 (.stop 320 129 770 68) (.stop 0 69 9673 0)))),
(.split 19 (.stop 64 513 2818 2629) (.stop 384 7299 240710 255305)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 1 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 2 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 3 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 0 (.stop 0 449 130 643) (.stop 832 129 59522 47363))⟩
set_option maxHeartbeats 1200000 in
theorem ban99 : Removed atlas 83 0 3 := removed (C:=cv99) (by decide +kernel)
def cv100 : Cover := ⟨(.split 1 (.stop 0 65 1282 707) (.split 3 (.stop 2304 705 14531 13317) (.split 16 (.split 12 (.stop 7210816 367169 266626 712067) (.split 9 (.stop 136128 258945 88517 100359) (.stop 9536 513 23045 3782))) (.stop 8384 18817 3589 1681673)))),
(.split 19 (.stop 192 129 2818 6852) (.stop 896 257 130 69252)),
(.split 8 (.split 3 (.stop 192 1025 12034 17411) (.stop 1280 193 38851 40068)) (.stop 1920 257 2371 60741)),
(.split 4 (.stop 0 1281 386 707) (.split 5 (.stop 92352 46977 2 26435) (.stop 576 129 8455 9672))),
(.split 1 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 2 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 3 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 0 (.stop 0 449 130 643) (.stop 832 129 59522 47363))⟩
set_option maxHeartbeats 1200000 in
theorem ban100 : Removed atlas 83 2 3 := removed (C:=cv100) (by decide +kernel)
def cv101 : Cover := ⟨(.split 1 (.stop 0 65 1282 707) (.split 3 (.stop 2304 705 14531 13317) (.split 21 (.stop 320 129 770 68) (.stop 0 69 9673 0)))),
(.split 24 (.stop 64 513 2818 2629) (.stop 384 7299 240710 255305)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 1 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 2 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 3 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 0 (.stop 0 449 130 643) (.stop 832 129 59522 47363))⟩
set_option maxHeartbeats 1200000 in
theorem ban101 : Removed atlas 84 0 3 := removed (C:=cv101) (by decide +kernel)
def cv102 : Cover := ⟨(.split 1 (.stop 0 65 1282 707) (.split 3 (.stop 2304 705 14531 13317) (.split 17 (.split 9 (.stop 6144 2049 8259 9157) (.split 12 (.stop 33280 4545 1925 8007) (.stop 107072 295553 55811 21448))) (.stop 114560 54017 21827 10907465)))),
(.split 14 (.stop 64 321 326 64) (.split 0 (.stop 448 897 4164 10630) (.stop 1664 10817 72901 329482))),
(.split 6 (.split 0 (.stop 128 129 770 643) (.stop 512 1537 38851 36421)) (.stop 576 129 8451 9668)),
(.split 4 (.stop 0 1281 386 707) (.split 7 (.stop 55872 99713 23555 2431942) (.stop 59200 22401 66818 2203336))),
(.split 1 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 2 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 3 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 0 (.stop 0 449 130 643) (.stop 832 129 59522 47363))⟩
set_option maxHeartbeats 1200000 in
theorem ban102 : Removed atlas 84 2 3 := removed (C:=cv102) (by decide +kernel)
def cv103 : Cover := ⟨(.split 0 (.stop 0 513 834 707) (.split 2 (.stop 2304 705 14532 13318) (.split 7 (.split 1 (.stop 10176 46145 2050 26627) (.stop 128 69 9673 128)) (.stop 3008 24577 7042 20421)))),
(.split 6 (.stop 192 641 130 3142) (.stop 1280 12289 21827 221254)),
(.split 4 (.stop 0 1281 386 707) (.split 6 (.stop 235840 2305 27779 2718918) (.stop 769 322 25542 769))),
(.split 7 (.stop 128 3073 642 4739) (.split 2 (.split 1 (.stop 10176 44865 25986 1411) (.stop 64 321 770 23048)) (.stop 1280 193 38852 40069))),
(.split 2 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 1 (.stop 0 449 130 643) (.stop 832 129 59522 47363)),
(.split 0 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 3 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021))⟩
set_option maxHeartbeats 1200000 in
theorem ban103 : Removed atlas 85 3 3 := removed (C:=cv103) (by decide +kernel)
def cv104 : Cover := ⟨(.split 0 (.stop 0 513 834 707) (.split 2 (.stop 2304 705 14532 13318) (.split 9 (.split 1 (.stop 11008 23041 1986 10563) (.stop 128 69 9673 128)) (.stop 5376 17217 7491 23047)))),
(.split 5 (.stop 192 129 642 3142) (.stop 1280 12289 21826 221254)),
(.split 4 (.stop 0 1281 386 707) (.split 8 (.stop 19392 15233 8834 783047) (.stop 15040 1409 38851 733191))),
(.split 5 (.stop 0 257 898 195) (.split 2 (.stop 10880 2049 58434 1080963) (.stop 253568 19585 240706 980036))),
(.split 2 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 1 (.stop 0 449 130 643) (.stop 832 129 59522 47363)),
(.split 0 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 3 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021))⟩
set_option maxHeartbeats 1200000 in
theorem ban104 : Removed atlas 86 3 3 := removed (C:=cv104) (by decide +kernel)
def cv105 : Cover := ⟨(.split 0 (.stop 0 513 834 707) (.split 2 (.stop 2304 705 14532 13318) (.split 5 (.split 8 (.stop 137152 136769 38530 85635) (.stop 64 705 2 23049)) (.stop 320 1 131 453)))),
(.split 9 (.stop 0 129 66 643) (.stop 512 129 4674 92357)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 2 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 1 (.stop 0 449 130 643) (.stop 832 129 59522 47363)),
(.split 0 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 3 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021))⟩
set_option maxHeartbeats 1200000 in
theorem ban105 : Removed atlas 87 0 3 := removed (C:=cv105) (by decide +kernel)
def cv106 : Cover := ⟨(.split 0 (.stop 0 513 834 707) (.split 2 (.stop 2304 705 14532 13318) (.split 5 (.split 8 (.stop 137152 136769 38530 85635) (.stop 64 705 2 23049)) (.stop 320 1 131 453)))),
(.split 9 (.stop 0 129 66 643) (.stop 512 129 4674 92357)),
(.split 4 (.stop 0 1281 386 707) (.split 16 (.stop 58304 88961 109186 6152903) (.stop 512 6337 13762 334983))),
(.split 8 (.stop 0 193 450 1027) (.split 2 (.stop 58304 80001 22338 1241475) (.stop 1280 193 38852 40069))),
(.split 2 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 1 (.stop 0 449 130 643) (.stop 832 129 59522 47363)),
(.split 0 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 3 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021))⟩
set_option maxHeartbeats 1200000 in
theorem ban106 : Removed atlas 87 1 3 := removed (C:=cv106) (by decide +kernel)
def cv107 : Cover := ⟨(.split 0 (.stop 0 513 834 707) (.split 2 (.stop 2304 705 14532 13318) (.split 5 (.split 8 (.stop 137152 136769 38530 85635) (.stop 64 705 2 23049)) (.stop 320 1 131 453)))),
(.split 9 (.stop 0 129 66 643) (.stop 512 129 4674 92357)),
(.split 24 (.stop 0 705 2626 899) (.stop 896 65 76548 72902)),
(.split 8 (.stop 0 193 450 1027) (.split 2 (.stop 58304 80001 22338 1241475) (.stop 1280 193 38852 40069))),
(.split 2 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 1 (.stop 0 449 130 643) (.stop 832 129 59522 47363)),
(.split 0 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 3 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021))⟩
set_option maxHeartbeats 1200000 in
theorem ban107 : Removed atlas 87 2 3 := removed (C:=cv107) (by decide +kernel)
def cv108 : Cover := ⟨(.split 0 (.stop 0 513 834 707) (.split 2 (.stop 2304 705 14532 13318) (.split 1 (.split 7 (.split 9 (.split 6 (.stop 0 65 66 0) (.stop 25280 2945 39558 39112)) (.stop 1280 1537 1475 92364)) (.stop 25600 48641 48194 31428)) (.stop 128 68 9672 128)))),
(.split 9 (.stop 0 65 130 644) (.stop 128 513 4675 92356)),
(.split 4 (.stop 0 1281 386 707) (.split 6 (.stop 58304 11393 46978 1074887) (.stop 14592 27713 9666 570247))),
(.split 4 (.split 1 (.split 2 (.stop 0 65 66 0) (.stop 1280 193 38852 40069)) (.stop 128 577 1218 23043)) (.stop 1344 1410 1539 92358)),
(.split 2 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 1 (.stop 0 449 130 643) (.stop 832 129 59522 47363)),
(.split 0 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 3 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021))⟩
set_option maxHeartbeats 1200000 in
theorem ban108 : Removed atlas 88 3 3 := removed (C:=cv108) (by decide +kernel)
def cv109 : Cover := ⟨(.split 0 (.stop 0 513 834 707) (.split 2 (.stop 2304 705 14532 13318) (.split 16 (.stop 46144 17665 112898 34756) (.stop 458240 30721 948421 21603400)))),
(.split 19 (.stop 0 513 515 1862) (.stop 384 7299 240709 255304)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 2 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 1 (.stop 0 449 130 643) (.stop 832 129 59522 47363)),
(.split 0 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 3 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021))⟩
set_option maxHeartbeats 1200000 in
theorem ban109 : Removed atlas 91 0 3 := removed (C:=cv109) (by decide +kernel)
def cv110 : Cover := ⟨(.split 0 (.stop 0 513 834 707) (.split 2 (.stop 2304 705 14532 13318) (.split 7 (.stop 23040 10049 3138 215175) (.split 21 (.stop 81472 50689 6658 137158) (.stop 23168 449 69251 84037))))),
(.split 24 (.stop 64 2817 514 2629) (.stop 0 2307 21831 123977)),
(.split 4 (.stop 0 1281 386 707) (.split 9 (.stop 65600 9089 24452 972742) (.stop 5504 7361 19523 23045))),
(.split 4 (.split 9 (.split 2 (.split 1 (.stop 0 65 67 0) (.stop 15872 20993 14146 46147)) (.stop 1280 193 38852 40069)) (.stop 1408 1537 1346 92360)) (.stop 1344 1410 1539 92358)),
(.split 2 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 1 (.stop 0 449 130 643) (.stop 832 129 59522 47363)),
(.split 0 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 3 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021))⟩
set_option maxHeartbeats 1200000 in
theorem ban110 : Removed atlas 91 1 3 := removed (C:=cv110) (by decide +kernel)
def cv111 : Cover := ⟨(.split 0 (.stop 0 513 834 707) (.split 2 (.stop 2304 705 14532 13318) (.split 6 (.stop 115456 35585 33156 682119) (.stop 0 3713 2 3715)))),
(.split 4 (.stop 64 897 130 837) (.split 1 (.stop 1664 1 196 23050) (.stop 896 4737 2883 46151))),
(.split 4 (.stop 0 1281 386 707) (.split 7 (.stop 92352 21761 42626 8259) (.stop 4864 33217 24261 694279))),
(.split 9 (.stop 0 641 1026 707) (.split 1 (.stop 92352 8257 34307 30084) (.stop 4864 33217 24258 694278))),
(.split 2 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 1 (.stop 0 449 130 643) (.stop 832 129 59522 47363)),
(.split 0 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 3 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021))⟩
set_option maxHeartbeats 1200000 in
theorem ban111 : Removed atlas 92 3 3 := removed (C:=cv111) (by decide +kernel)
def cv112 : Cover := ⟨(.split 0 (.stop 0 513 834 707) (.split 2 (.stop 2304 705 14532 13318) (.split 11 (.split 22 (.stop 19392 241921 95363 70789) (.stop 4288 12161 706434 47364)) (.stop 2048 449 133 6280)))),
(.split 14 (.stop 64 321 326 64) (.split 3 (.stop 320 2371 7238 320) (.stop 1664 10177 105733 243146))),
(.split 19 (.stop 0 705 2626 899) (.stop 896 65 76548 72902)),
(.split 11 (.stop 128 385 258 707) (.split 7 (.stop 128 321 2 1667) (.stop 128 1985 9667 15749))),
(.split 2 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 1 (.stop 0 449 130 643) (.stop 832 129 59522 47363)),
(.split 0 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 3 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021))⟩
set_option maxHeartbeats 1200000 in
theorem ban112 : Removed atlas 93 2 3 := removed (C:=cv112) (by decide +kernel)
def cv113 : Cover := ⟨(.split 0 (.stop 0 513 834 707) (.split 2 (.stop 2304 705 14532 13318) (.split 5 (.split 9 (.stop 136192 17793 3970 79365) (.stop 15872 3841 11522 23046)) (.stop 3072 25217 2371 790344)))),
(.split 8 (.stop 64 513 258 1093) (.stop 0 641 1155 13319)),
(.split 4 (.stop 0 1281 386 707) (.split 6 (.stop 117888 73217 10307 640774) (.stop 4096 100353 116675 3635784))),
(.split 5 (.stop 0 705 450 1539) (.split 2 (.stop 116672 74433 1922 42499) (.stop 1280 193 38852 40069))),
(.split 2 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 1 (.stop 0 449 130 643) (.stop 832 129 59522 47363)),
(.split 0 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 3 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021))⟩
set_option maxHeartbeats 1200000 in
theorem ban113 : Removed atlas 95 3 3 := removed (C:=cv113) (by decide +kernel)
def cv114 : Cover := ⟨(.split 0 (.stop 0 513 834 707) (.split 2 (.stop 2304 705 14532 13318) (.split 6 (.split 9 (.stop 19584 48641 2 26757) (.split 1 (.stop 38848 513 82436 2020940) (.stop 128 73 9677 128))) (.stop 24704 59137 75331 1101640)))),
(.split 7 (.stop 64 257 514 1093) (.stop 0 641 1154 13319)),
(.split 4 (.stop 0 1281 386 707) (.split 6 (.stop 3584 1345 323 96007) (.stop 67328 3841 167747 3358535))),
(.split 7 (.stop 128 3073 642 707) (.split 2 (.stop 7232 1665 38402 688196) (.stop 41728 3265 38850 205445))),
(.split 2 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 1 (.stop 0 449 130 643) (.stop 832 129 59522 47363)),
(.split 0 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 3 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021))⟩
set_option maxHeartbeats 1200000 in
theorem ban114 : Removed atlas 96 3 3 := removed (C:=cv114) (by decide +kernel)
def cv115 : Cover := ⟨(.split 0 (.stop 0 513 834 707) (.split 2 (.stop 2304 705 14532 13318) (.split 11 (.stop 46144 257 6402 7364) (.split 21 (.stop 10816 42497 3586 18374) (.split 1 (.stop 192 65 70 192) (.stop 128 72 9676 128)))))),
(.split 24 (.stop 64 2817 514 2629) (.stop 0 2307 21831 123977)),
(.split 4 (.stop 0 1281 386 707) (.split 8 (.stop 235840 109569 13699 2509766) (.stop 59200 22401 66819 2203336))),
(.split 16 (.stop 0 1409 898 3524) (.stop 128 8129 441347 98436)),
(.split 2 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 1 (.stop 0 449 130 643) (.stop 832 129 59522 47363)),
(.split 0 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 3 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021))⟩
set_option maxHeartbeats 1200000 in
theorem ban115 : Removed atlas 97 1 3 := removed (C:=cv115) (by decide +kernel)
def cv116 : Cover := ⟨(.split 0 (.stop 0 513 834 707) (.split 2 (.stop 2304 705 14532 13318) (.split 11 (.split 9 (.stop 19392 258945 54787 36357) (.stop 4608 33153 697924 46150)) (.stop 2048 449 133 6280)))),
(.split 14 (.stop 64 321 326 64) (.split 3 (.stop 320 2371 7238 320) (.stop 1664 10177 105733 243146))),
(.split 19 (.stop 0 705 2626 899) (.stop 896 65 76548 72902)),
(.split 7 (.split 2 (.stop 192 1025 12034 17411) (.stop 1280 193 38851 40068)) (.stop 1920 257 2371 60741)),
(.split 2 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 1 (.stop 0 449 130 643) (.stop 832 129 59522 47363)),
(.split 0 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 3 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021))⟩
set_option maxHeartbeats 1200000 in
theorem ban116 : Removed atlas 98 2 3 := removed (C:=cv116) (by decide +kernel)
def cv117 : Cover := ⟨(.split 2 (.split 21 (.stop 192 385 5700 18693) (.split 5 (.stop 61376 3201 13442 138565) (.stop 85120 21633 153156 2256838))) (.stop 64 1217 37634 3587)),
(.split 1 (.stop 192 641 130 3142) (.stop 1280 12289 21827 221254)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 5 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661)),
(.split 0 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693)),
(.split 7 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 2 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068))⟩
set_option maxHeartbeats 1200000 in
theorem ban117 : Removed atlas 100 0 3 := removed (C:=cv117) (by decide +kernel)
def cv118 : Cover := ⟨(.split 2 (.split 1 (.split 12 (.stop 6016 1025 258 2371) (.split 5 (.stop 3008 5121 14850 31814) (.stop 85120 21633 153157 2256839))) (.stop 320 65 770 23046)) (.stop 64 1217 37634 3587)),
(.split 1 (.stop 192 641 130 3142) (.stop 1280 12289 21827 221254)),
(.split 1 (.stop 0 257 898 195) (.split 21 (.stop 7232 129 19074 617667) (.stop 27968 19841 24130 94595))),
(.split 2 (.stop 128 3073 642 4739) (.split 0 (.split 3 (.stop 256 2625 46150 256) (.stop 0 450 323 0)) (.stop 128 2177 51012 12101))),
(.split 5 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661)),
(.split 0 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693)),
(.split 7 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 2 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068))⟩
set_option maxHeartbeats 1200000 in
theorem ban118 : Removed atlas 100 2 3 := removed (C:=cv118) (by decide +kernel)
def cv119 : Cover := ⟨(.split 2 (.split 7 (.split 5 (.stop 1280 18497 23042 255300) (.split 6 (.stop 1280 24129 56131 23044) (.stop 0 322 452 0))) (.stop 384 3201 7236 92358)) (.stop 64 1217 37634 3587)),
(.split 1 (.stop 192 641 130 3142) (.stop 1280 12289 21827 221254)),
(.split 1 (.stop 0 257 898 195) (.split 5 (.split 3 (.stop 18048 23041 706 6979) (.stop 128 385 2628 46149)) (.stop 512 36737 37378 8067))),
(.split 2 (.stop 128 3073 642 4739) (.split 0 (.split 3 (.stop 256 2625 46150 256) (.stop 0 450 323 0)) (.stop 128 2177 51012 12101))),
(.split 7 (.stop 0 129 578 708) (.stop 0 577 19395 18180)),
(.split 0 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693)),
(.split 5 (.stop 0 2241 2562 643) (.stop 6272 1025 94786 70468)),
(.split 2 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068))⟩
set_option maxHeartbeats 1200000 in
theorem ban119 : Removed atlas 101 3 3 := removed (C:=cv119) (by decide +kernel)
def cv120 : Cover := ⟨(.split 2 (.split 8 (.split 16 (.stop 6656 1601 25474 201796) (.split 4 (.split 1 (.stop 0 65 69 0) (.stop 404480 298497 74692 742981)) (.stop 1792 5057 2564 3462))) (.stop 14144 20545 6018 779398)) (.stop 64 1217 37634 3587)),
(.split 1 (.stop 192 641 130 3142) (.stop 1280 12289 21827 221254)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 16 (.stop 0 3137 2946 1796) (.stop 2304 769 104515 201796)),
(.split 0 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693)),
(.split 5 (.stop 0 1537 450 196) (.stop 832 129 19395 3588)),
(.split 2 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068))⟩
set_option maxHeartbeats 1200000 in
theorem ban120 : Removed atlas 102 0 3 := removed (C:=cv120) (by decide +kernel)
def cv121 : Cover := ⟨(.split 2 (.split 23 (.stop 0 321 12997 0) (.split 4 (.stop 104384 11265 28674 153923) (.split 6 (.stop 92352 28801 2434 66759) (.stop 3456 2689 4802 255306)))) (.stop 64 1217 37634 3587)),
(.split 1 (.stop 192 641 130 3142) (.stop 1280 12289 21827 221254)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 6 (.stop 0 1537 450 196) (.stop 832 129 19395 3588)),
(.split 0 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693)),
(.split 21 (.stop 0 5761 7618 2755) (.stop 896 6529 838978 175043)),
(.split 2 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068))⟩
set_option maxHeartbeats 1200000 in
theorem ban121 : Removed atlas 103 0 3 := removed (C:=cv121) (by decide +kernel)
def cv122 : Cover := ⟨(.split 2 (.split 18 (.stop 0 321 12997 0) (.split 12 (.stop 1984448 66689 14466 474179) (.stop 2240 641 2 9734))) (.stop 64 1217 37634 3587)),
(.split 1 (.stop 192 641 130 3142) (.stop 1280 12289 21827 221254)),
(.split 1 (.stop 0 257 898 195) (.split 5 (.stop 21824 5889 26498 235843) (.stop 4160 2177 9667 261380))),
(.split 2 (.stop 128 3073 642 4739) (.split 0 (.split 3 (.stop 256 2625 46150 256) (.stop 0 450 323 0)) (.stop 128 2177 51012 12101))),
(.split 6 (.stop 0 1537 450 196) (.stop 832 129 19395 3588)),
(.split 0 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693)),
(.split 11 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 2 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068))⟩
set_option maxHeartbeats 1200000 in
theorem ban122 : Removed atlas 103 1 3 := removed (C:=cv122) (by decide +kernel)
def cv123 : Cover := ⟨(.split 2 (.split 1 (.split 5 (.stop 9664 5505 2434 205444) (.split 4 (.stop 0 67 68 0) (.stop 7616 3841 19778 23045))) (.stop 320 65 770 23046)) (.stop 64 1217 37634 3587)),
(.split 1 (.stop 192 641 130 3142) (.stop 1280 12289 21827 221254)),
(.split 1 (.stop 0 257 898 195) (.split 8 (.stop 10880 2049 14658 402435) (.stop 4736 1921 12099 143428))),
(.split 2 (.stop 128 3073 642 4739) (.split 5 (.stop 116672 74433 1922 42500) (.stop 1280 193 40068 38853))),
(.split 5 (.stop 0 385 1474 707) (.stop 256 1793 133698 58307)),
(.split 0 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693)),
(.split 6 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 2 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068))⟩
set_option maxHeartbeats 1200000 in
theorem ban123 : Removed atlas 104 3 3 := removed (C:=cv123) (by decide +kernel)
def cv124 : Cover := ⟨(.split 2 (.split 8 (.stop 128 1 1986 4933) (.split 4 (.stop 59328 129 81026 147011) (.split 7 (.stop 24256 49409 514 1211081) (.stop 128 70 9674 128)))) (.stop 64 1217 37634 3587)),
(.split 1 (.stop 192 641 130 3142) (.stop 1280 12289 21827 221254)),
(.split 1 (.stop 0 257 898 195) (.split 6 (.stop 7232 1665 38402 688195) (.stop 41728 3265 38850 205444))),
(.split 2 (.stop 128 3073 642 4739) (.split 9 (.stop 38848 6849 11906 504580) (.stop 3840 145282 55876 2974278))),
(.split 5 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 0 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693)),
(.split 6 (.stop 0 385 1474 707) (.stop 256 1793 133698 58307)),
(.split 2 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068))⟩
set_option maxHeartbeats 1200000 in
theorem ban124 : Removed atlas 105 3 3 := removed (C:=cv124) (by decide +kernel)
def cv125 : Cover := ⟨(.split 2 (.split 19 (.split 16 (.stop 3008 2945 5890 207876) (.split 4 (.stop 128 67 324 128) (.stop 0 68 455 0))) (.stop 0 1 1028 23048)) (.stop 64 1217 37634 3587)),
(.split 1 (.stop 192 641 130 3142) (.stop 1280 12289 21827 221254)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 16 (.stop 0 6273 8258 3523) (.stop 896 65 29122 40069)),
(.split 0 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693)),
(.split 4 (.split 7 (.stop 64 1 2 1604) (.stop 12224 25217 20610 470532)) (.stop 1728 897 43717 42503)),
(.split 2 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068))⟩
set_option maxHeartbeats 1200000 in
theorem ban125 : Removed atlas 106 0 3 := removed (C:=cv125) (by decide +kernel)
def cv126 : Cover := ⟨(.split 2 (.split 1 (.split 12 (.split 4 (.stop 0 66 67 0) (.stop 3456 2689 7106 92356)) (.stop 512 1 1093 1863)) (.stop 320 65 770 23046)) (.stop 64 1217 37634 3587)),
(.split 1 (.stop 192 641 130 3142) (.stop 1280 12289 21827 221254)),
(.split 1 (.stop 0 257 898 195) (.split 6 (.stop 2368 1793 5762 89923) (.stop 128 1985 9667 210308))),
(.split 2 (.stop 128 3073 642 4739) (.split 0 (.split 3 (.stop 256 2625 46150 256) (.stop 0 450 323 0)) (.stop 128 2177 51012 12101))),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 0 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693)),
(.split 11 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 2 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068))⟩
set_option maxHeartbeats 1200000 in
theorem ban126 : Removed atlas 106 1 3 := removed (C:=cv126) (by decide +kernel)
def cv127 : Cover := ⟨(.split 2 (.split 21 (.split 1 (.stop 1024 1153 3906 2371) (.stop 215040 140801 128834 8813510)) (.stop 3200 385 21827 299078)) (.stop 64 1217 37634 3587)),
(.split 1 (.stop 192 641 130 3142) (.stop 1280 12289 21827 221254)),
(.split 1 (.stop 0 257 898 195) (.split 6 (.stop 2368 1793 5762 89923) (.stop 128 1985 9667 210308))),
(.split 2 (.stop 128 3073 642 4739) (.split 0 (.split 3 (.stop 256 2625 46150 256) (.stop 0 450 323 0)) (.stop 128 2177 51012 12101))),
(.split 21 (.stop 0 8833 4610 388) (.stop 1280 193 120323 116676)),
(.split 0 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693)),
(.split 22 (.stop 0 8065 6082 452) (.stop 1664 10817 656579 988548)),
(.split 2 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068))⟩
set_option maxHeartbeats 1200000 in
theorem ban127 : Removed atlas 106 2 3 := removed (C:=cv127) (by decide +kernel)
def cv128 : Cover := ⟨(.split 2 (.split 19 (.split 16 (.stop 3008 2945 5890 207876) (.split 4 (.stop 128 67 324 128) (.stop 0 68 455 0))) (.stop 0 1 1028 23048)) (.stop 64 1217 37634 3587)),
(.split 1 (.stop 192 641 130 3142) (.stop 1280 12289 21827 221254)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 16 (.stop 0 6273 8258 3523) (.stop 896 65 29122 40069)),
(.split 0 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693)),
(.split 4 (.split 7 (.stop 64 1 1538 68) (.split 9 (.stop 3648 897 6146 138565) (.stop 384 6658 6980 138569))) (.stop 1728 897 43717 42503)),
(.split 2 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068))⟩
set_option maxHeartbeats 1200000 in
theorem ban128 : Removed atlas 107 0 3 := removed (C:=cv128) (by decide +kernel)
def cv129 : Cover := ⟨(.split 2 (.split 1 (.split 16 (.stop 2368 7681 642 18180) (.stop 2432 250241 1364291 20662213)) (.stop 320 65 770 23046)) (.stop 64 1217 37634 3587)),
(.split 1 (.stop 192 641 130 3142) (.stop 1280 12289 21827 221254)),
(.split 1 (.stop 0 257 898 195) (.split 8 (.stop 10880 5505 30786 686979) (.stop 4352 11777 12099 7236))),
(.split 2 (.stop 128 3073 642 4739) (.split 0 (.split 3 (.stop 256 2625 46150 256) (.stop 0 450 323 0)) (.stop 128 2177 51012 12101))),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 0 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693)),
(.split 11 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 2 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068))⟩
set_option maxHeartbeats 1200000 in
theorem ban129 : Removed atlas 107 1 3 := removed (C:=cv129) (by decide +kernel)
def cv130 : Cover := ⟨(.split 2 (.split 1 (.split 12 (.stop 6016 1025 258 2371) (.split 21 (.stop 12672 14657 36420 775814) (.stop 1664 3265 78979 131271))) (.stop 320 65 770 23046)) (.stop 64 1217 37634 3587)),
(.split 1 (.stop 192 641 130 3142) (.stop 1280 12289 21827 221254)),
(.split 1 (.stop 0 257 898 195) (.split 8 (.stop 10880 5505 30786 686979) (.stop 4352 11777 12099 7236))),
(.split 2 (.stop 128 3073 642 4739) (.split 0 (.split 3 (.stop 256 2625 46150 256) (.stop 0 450 323 0)) (.stop 128 2177 51012 12101))),
(.split 21 (.stop 0 1409 3138 1220) (.stop 128 577 29123 54660)),
(.split 0 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693)),
(.split 4 (.split 24 (.stop 64 129 4738 324) (.stop 0 12289 5571 831686)) (.stop 1728 897 43717 42503)),
(.split 2 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068))⟩
set_option maxHeartbeats 1200000 in
theorem ban130 : Removed atlas 107 2 3 := removed (C:=cv130) (by decide +kernel)
def cv131 : Cover := ⟨(.split 2 (.split 9 (.stop 512 257 5954 1859) (.split 1 (.stop 4800 385 8963 196937) (.stop 45312 27265 31554 1573450))) (.stop 64 1217 37634 3587)),
(.split 1 (.stop 192 641 130 3142) (.stop 1280 12289 21827 221254)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 7 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693)),
(.split 0 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693)),
(.split 5 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068)),
(.split 2 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068))⟩
set_option maxHeartbeats 1200000 in
theorem ban131 : Removed atlas 108 0 3 := removed (C:=cv131) (by decide +kernel)
def cv132 : Cover := ⟨(.split 2 (.split 6 (.stop 128 65 1154 324) (.stop 64 1217 3589 37638)) (.stop 64 1217 37634 3587)),
(.split 1 (.stop 192 641 130 3142) (.stop 1280 12289 21827 221254)),
(.split 1 (.stop 0 257 898 195) (.split 5 (.stop 21824 13953 13058 337987) (.stop 0 67 1351 0))),
(.split 2 (.stop 128 3073 642 4739) (.split 0 (.split 3 (.stop 256 2625 46150 256) (.stop 0 450 323 0)) (.stop 128 2177 51012 12101))),
(.split 6 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068)),
(.split 0 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693)),
(.split 8 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693)),
(.split 2 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068))⟩
set_option maxHeartbeats 1200000 in
theorem ban132 : Removed atlas 109 3 3 := removed (C:=cv132) (by decide +kernel)
def cv133 : Cover := ⟨(.split 2 (.split 1 (.split 4 (.stop 0 65 66 0) (.split 7 (.stop 92352 52609 6274 7619) (.stop 88448 121089 12100 4200009))) (.stop 320 65 770 23046)) (.stop 64 1217 37634 3587)),
(.split 1 (.stop 192 641 130 3142) (.stop 1280 12289 21827 221254)),
(.split 1 (.stop 0 257 898 195) (.split 9 (.stop 7232 129 21506 337987) (.stop 58752 55618 9668 1659782))),
(.split 2 (.stop 128 3073 642 4739) (.split 0 (.split 3 (.stop 256 2625 46150 256) (.stop 0 450 323 0)) (.stop 128 2177 51012 12101))),
(.split 7 (.stop 0 1281 258 259) (.stop 128 577 18179 9668)),
(.split 0 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693)),
(.split 6 (.stop 0 577 130 516) (.stop 7040 3457 226115 206660)),
(.split 2 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068))⟩
set_option maxHeartbeats 1200000 in
theorem ban133 : Removed atlas 110 3 3 := removed (C:=cv133) (by decide +kernel)
def cv134 : Cover := ⟨(.split 2 (.split 1 (.split 4 (.stop 0 65 66 0) (.split 9 (.stop 3584 4161 2115 212744) (.stop 3456 19457 11394 23044))) (.stop 320 65 770 23046)) (.stop 64 1217 37634 3587)),
(.split 1 (.stop 192 641 130 3142) (.stop 1280 12289 21827 221254)),
(.split 1 (.stop 0 257 898 195) (.split 7 (.stop 2368 1537 514 4803) (.stop 320 1921 13315 248004))),
(.split 2 (.stop 128 3073 642 4739) (.split 0 (.split 3 (.stop 256 2625 46150 256) (.stop 0 450 323 0)) (.stop 128 2177 51012 12101))),
(.split 5 (.stop 0 577 130 516) (.stop 7040 3457 226115 206660)),
(.split 0 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693)),
(.split 8 (.stop 0 1281 258 259) (.stop 128 577 18179 9668)),
(.split 2 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068))⟩
set_option maxHeartbeats 1200000 in
theorem ban134 : Removed atlas 111 3 3 := removed (C:=cv134) (by decide +kernel)
def cv135 : Cover := ⟨(.split 3 (.split 8 (.split 5 (.stop 1280 19841 23042 229763) (.split 6 (.stop 1280 37057 23044 1313221) (.stop 128 66 452 128))) (.stop 384 3201 7235 92357)) (.stop 64 1217 3586 37635)),
(.split 0 (.stop 192 129 642 3142) (.stop 1280 12289 21826 221254)),
(.split 3 (.stop 128 3073 642 4739) (.split 1 (.split 2 (.stop 256 2625 46150 256) (.stop 0 450 323 0)) (.stop 128 2177 51012 12101))),
(.split 0 (.stop 0 257 898 195) (.split 5 (.split 2 (.stop 13184 12097 3714 137348) (.stop 128 385 2628 46149)) (.stop 0 7041 7170 1667))),
(.split 5 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661)),
(.split 3 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068)),
(.split 7 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 1 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693))⟩
set_option maxHeartbeats 1200000 in
theorem ban135 : Removed atlas 112 3 3 := removed (C:=cv135) (by decide +kernel)
def cv136 : Cover := ⟨(.split 3 (.split 0 (.split 17 (.split 6 (.stop 15744 2753 8962 71684) (.stop 85120 21633 153156 2256837)) (.stop 896 7553 35650 138564)) (.stop 320 65 770 23045)) (.stop 64 1217 3586 37635)),
(.split 0 (.stop 192 129 642 3142) (.stop 1280 12289 21826 221254)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 7 (.stop 0 129 578 708) (.stop 0 577 19395 18180)),
(.split 3 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068)),
(.split 5 (.stop 0 2241 2562 643) (.stop 6272 1025 94786 70468)),
(.split 1 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693))⟩
set_option maxHeartbeats 1200000 in
theorem ban136 : Removed atlas 113 0 3 := removed (C:=cv136) (by decide +kernel)
def cv137 : Cover := ⟨(.split 3 (.split 11 (.stop 256 1 2 196) (.stop 512 1 1859 1093)) (.stop 64 1217 3586 37635)),
(.split 0 (.stop 192 129 642 3142) (.stop 1280 12289 21826 221254)),
(.split 3 (.stop 128 3073 642 4739) (.split 19 (.split 2 (.stop 256 833 46150 256) (.stop 128 450 1091 128)) (.stop 6656 1410 663878 620103))),
(.split 0 (.stop 0 257 898 195) (.split 17 (.stop 512 1985 46149 512) (.split 4 (.stop 576 129 5828 115461) (.stop 256 68 455 256)))),
(.split 7 (.stop 0 129 578 708) (.stop 0 577 19395 18180)),
(.split 3 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068)),
(.split 5 (.stop 0 2241 2562 643) (.stop 6272 1025 94786 70468)),
(.split 1 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693))⟩
set_option maxHeartbeats 1200000 in
theorem ban137 : Removed atlas 113 2 3 := removed (C:=cv137) (by decide +kernel)
def cv138 : Cover := ⟨(.split 3 (.split 0 (.split 5 (.split 4 (.stop 0 66 67 0) (.stop 2432 28801 92356 66758)) (.stop 88576 44033 19394 2750532)) (.stop 320 65 770 23045)) (.stop 64 1217 3586 37635)),
(.split 0 (.stop 192 129 642 3142) (.stop 1280 12289 21826 221254)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 16 (.stop 0 3137 2946 1796) (.stop 2304 769 104515 201796)),
(.split 3 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068)),
(.split 5 (.stop 0 1537 450 196) (.stop 832 129 19395 3588)),
(.split 1 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693))⟩
set_option maxHeartbeats 1200000 in
theorem ban138 : Removed atlas 114 0 3 := removed (C:=cv138) (by decide +kernel)
def cv139 : Cover := ⟨(.split 3 (.split 7 (.split 11 (.stop 6656 193 1282 22723) (.split 9 (.stop 6912 9025 10051 8196) (.stop 1856 513 23045 3782))) (.stop 14144 20545 6018 779397)) (.stop 64 1217 3586 37635)),
(.split 0 (.stop 192 129 642 3142) (.stop 1280 12289 21826 221254)),
(.split 3 (.stop 128 3073 642 4739) (.split 8 (.stop 768 65 19459 14724) (.stop 0 3713 3714 3))),
(.split 0 (.stop 0 257 898 195) (.split 22 (.stop 512 129 3266 42499) (.stop 128 1345 131268 105733))),
(.split 6 (.stop 0 1537 450 196) (.stop 832 129 19395 3588)),
(.split 3 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068)),
(.split 11 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 1 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693))⟩
set_option maxHeartbeats 1200000 in
theorem ban139 : Removed atlas 115 1 3 := removed (C:=cv139) (by decide +kernel)
def cv140 : Cover := ⟨(.split 3 (.split 11 (.stop 256 1 2 196) (.stop 512 1 1859 1093)) (.stop 64 1217 3586 37635)),
(.split 0 (.stop 192 129 642 3142) (.stop 1280 12289 21826 221254)),
(.split 17 (.stop 0 897 1410 3523) (.stop 128 8129 441346 98437)),
(.split 0 (.stop 0 257 898 195) (.split 16 (.stop 21824 50817 126722 2643523) (.stop 128 3521 43715 660228))),
(.split 6 (.stop 0 1537 450 196) (.stop 832 129 19395 3588)),
(.split 3 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068)),
(.split 21 (.stop 0 1985 2050 3075) (.stop 128 3265 806146 579971)),
(.split 1 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693))⟩
set_option maxHeartbeats 1200000 in
theorem ban140 : Removed atlas 115 2 3 := removed (C:=cv140) (by decide +kernel)
def cv141 : Cover := ⟨(.split 3 (.split 7 (.stop 256 385 1986 11332) (.split 4 (.stop 59328 129 81026 147011) (.split 8 (.stop 24256 513 49410 1211080) (.stop 128 70 9673 128)))) (.stop 64 1217 3586 37635)),
(.split 0 (.stop 192 129 642 3142) (.stop 1280 12289 21826 221254)),
(.split 3 (.stop 128 3073 642 4739) (.split 9 (.stop 38848 6849 11906 504580) (.stop 3840 236547 94788 4798278))),
(.split 0 (.stop 0 257 898 195) (.split 5 (.stop 7232 1665 38402 688195) (.stop 41728 3265 38850 205444))),
(.split 5 (.stop 0 385 1474 707) (.stop 256 1793 133698 58307)),
(.split 3 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068)),
(.split 6 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 1 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693))⟩
set_option maxHeartbeats 1200000 in
theorem ban141 : Removed atlas 116 3 3 := removed (C:=cv141) (by decide +kernel)
def cv142 : Cover := ⟨(.split 3 (.split 0 (.split 6 (.stop 9664 5505 2434 205443) (.split 4 (.stop 0 67 68 0) (.stop 3840 7617 19779 23045))) (.stop 320 65 770 23045)) (.stop 64 1217 3586 37635)),
(.split 0 (.stop 192 129 642 3142) (.stop 1280 12289 21826 221254)),
(.split 3 (.stop 128 3073 642 4739) (.split 6 (.stop 116672 74433 1922 42500) (.stop 1280 193 40068 38853))),
(.split 0 (.stop 0 257 898 195) (.split 7 (.stop 10880 2049 14658 402435) (.stop 4736 1921 12099 143428))),
(.split 5 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 3 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068)),
(.split 6 (.stop 0 385 1474 707) (.stop 256 1793 133698 58307)),
(.split 1 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693))⟩
set_option maxHeartbeats 1200000 in
theorem ban142 : Removed atlas 117 3 3 := removed (C:=cv142) (by decide +kernel)
def cv143 : Cover := ⟨(.split 3 (.split 17 (.split 11 (.stop 4992 193 1666 23747) (.stop 69120 132609 22466 44867)) (.stop 8192 1025 226115 590917)) (.stop 64 1217 3586 37635)),
(.split 0 (.stop 192 129 642 3142) (.stop 1280 12289 21826 221254)),
(.split 3 (.stop 128 3073 642 4739) (.split 1 (.split 2 (.stop 256 2625 46150 256) (.stop 0 450 323 0)) (.stop 128 2177 51012 12101))),
(.split 0 (.stop 0 257 898 195) (.split 5 (.stop 2368 1793 5762 89923) (.stop 128 1985 9667 210308))),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 3 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068)),
(.split 11 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 1 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693))⟩
set_option maxHeartbeats 1200000 in
theorem ban143 : Removed atlas 119 1 3 := removed (C:=cv143) (by decide +kernel)
def cv144 : Cover := ⟨(.split 3 (.split 5 (.stop 64 129 322 1156) (.stop 64 1217 37637 3590)) (.stop 64 1217 3586 37635)),
(.split 0 (.stop 192 129 642 3142) (.stop 1280 12289 21826 221254)),
(.split 3 (.stop 128 3073 642 4739) (.split 1 (.split 2 (.stop 256 2625 46150 256) (.stop 0 450 323 0)) (.stop 128 2177 51012 12101))),
(.split 0 (.stop 0 257 898 195) (.split 6 (.stop 21824 13953 13058 337987) (.stop 0 67 1351 0))),
(.split 7 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693)),
(.split 3 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068)),
(.split 5 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068)),
(.split 1 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693))⟩
set_option maxHeartbeats 1200000 in
theorem ban144 : Removed atlas 120 3 3 := removed (C:=cv144) (by decide +kernel)
def cv145 : Cover := ⟨(.split 3 (.split 9 (.stop 512 257 1858 5955) (.split 0 (.stop 38848 1281 62724 1252424) (.stop 136704 11137 94786 2614345))) (.stop 64 1217 3586 37635)),
(.split 0 (.stop 192 129 642 3142) (.stop 1280 12289 21826 221254)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 6 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068)),
(.split 3 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068)),
(.split 8 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693)),
(.split 1 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693))⟩
set_option maxHeartbeats 1200000 in
theorem ban145 : Removed atlas 121 0 3 := removed (C:=cv145) (by decide +kernel)
def cv146 : Cover := ⟨(.split 3 (.split 0 (.split 4 (.stop 0 65 66 0) (.split 9 (.stop 4800 641 1668 114247) (.stop 8000 14913 11394 23045))) (.stop 320 65 770 23045)) (.stop 64 1217 3586 37635)),
(.split 0 (.stop 192 129 642 3142) (.stop 1280 12289 21826 221254)),
(.split 3 (.stop 128 3073 642 4739) (.split 1 (.split 2 (.stop 256 2625 46150 256) (.stop 0 450 323 0)) (.stop 128 2177 51012 12101))),
(.split 0 (.stop 0 257 898 195) (.split 8 (.stop 2368 1537 514 4803) (.stop 320 1921 13315 248004))),
(.split 7 (.stop 0 1281 258 259) (.stop 128 577 18179 9668)),
(.split 3 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068)),
(.split 6 (.stop 0 577 130 516) (.stop 7040 3457 226115 206660)),
(.split 1 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693))⟩
set_option maxHeartbeats 1200000 in
theorem ban146 : Removed atlas 122 3 3 := removed (C:=cv146) (by decide +kernel)
def cv147 : Cover := ⟨(.split 3 (.split 0 (.split 4 (.stop 0 65 66 0) (.split 8 (.stop 92352 6273 52610 7620) (.stop 17664 27009 2372 868168))) (.stop 320 65 770 23045)) (.stop 64 1217 3586 37635)),
(.split 0 (.stop 192 129 642 3142) (.stop 1280 12289 21826 221254)),
(.split 3 (.stop 128 3073 642 4739) (.split 1 (.split 2 (.stop 256 2625 46150 256) (.stop 0 450 323 0)) (.stop 128 2177 51012 12101))),
(.split 0 (.stop 0 257 898 195) (.split 9 (.stop 7232 129 21506 337987) (.stop 128 3778 108166 121543))),
(.split 5 (.stop 0 577 130 516) (.stop 7040 3457 226115 206660)),
(.split 3 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068)),
(.split 8 (.stop 0 1281 258 259) (.stop 128 577 18179 9668)),
(.split 1 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693))⟩
set_option maxHeartbeats 1200000 in
theorem ban147 : Removed atlas 123 3 3 := removed (C:=cv147) (by decide +kernel)
def cv148 : Cover := ⟨(.split 3 (.split 6 (.stop 1408 1281 5122 17669) (.split 1 (.stop 704 1345 19204 51205) (.stop 25344 6081 35202 335558))) (.stop 384 3201 7234 92356)),
(.split 4 (.stop 0 129 66 643) (.stop 512 129 4674 92357)),
(.split 7 (.stop 0 193 450 1027) (.split 5 (.stop 3008 2817 66 23043) (.stop 128 449 14532 15749))),
(.split 3 (.stop 0 193 450 1027) (.split 0 (.stop 960 769 66 23043) (.stop 128 577 9668 18181))),
(.split 0 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661)),
(.split 4 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 2 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 9 (.stop 0 1025 130 260) (.stop 64 1089 130 23045))⟩
set_option maxHeartbeats 1200000 in
theorem ban148 : Removed atlas 124 3 3 := removed (C:=cv148) (by decide +kernel)
def cv149 : Cover := ⟨(.split 3 (.split 4 (.split 1 (.stop 0 65 2371 0) (.split 0 (.stop 0 67 68 0) (.stop 0 322 453 0))) (.stop 1536 1281 1474 92360)) (.stop 384 3201 7234 92356)),
(.split 4 (.stop 0 129 66 643) (.stop 512 129 4674 92357)),
(.split 7 (.split 9 (.stop 192 513 8450 3587) (.stop 128 3778 121541 108166)) (.stop 1920 257 2370 60740)),
(.split 3 (.stop 0 193 450 1027) (.split 0 (.stop 960 769 66 23043) (.stop 128 577 9668 18181))),
(.split 0 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661)),
(.split 4 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 2 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 5 (.stop 0 577 130 516) (.stop 7040 3457 226115 206660))⟩
set_option maxHeartbeats 1200000 in
theorem ban149 : Removed atlas 125 3 3 := removed (C:=cv149) (by decide +kernel)
def cv150 : Cover := ⟨(.split 3 (.split 4 (.split 1 (.stop 0 65 2371 0) (.split 0 (.stop 0 67 68 0) (.stop 0 322 453 0))) (.stop 1536 1281 1474 92360)) (.stop 384 3201 7234 92356)),
(.split 4 (.stop 0 129 66 643) (.stop 512 129 4674 92357)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 0 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661)),
(.split 4 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 2 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 7 (.stop 0 1281 258 259) (.stop 128 577 18179 9668))⟩
set_option maxHeartbeats 1200000 in
theorem ban150 : Removed atlas 126 0 3 := removed (C:=cv150) (by decide +kernel)
def cv151 : Cover := ⟨(.split 3 (.split 11 (.split 1 (.stop 0 641 1603 2628) (.stop 6400 769 46146 3011)) (.stop 896 11393 2242 37190)) (.stop 384 3201 7234 92356)),
(.split 4 (.stop 0 129 66 643) (.stop 512 129 4674 92357)),
(.split 5 (.split 21 (.stop 960 1281 26562 73220) (.stop 16640 114881 787906 12983172)) (.stop 576 129 8450 9669)),
(.split 3 (.stop 0 193 450 1027) (.split 0 (.stop 960 769 66 23043) (.stop 128 577 9668 18181))),
(.split 0 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661)),
(.split 4 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 2 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 7 (.stop 0 1281 258 259) (.stop 128 577 18179 9668))⟩
set_option maxHeartbeats 1200000 in
theorem ban151 : Removed atlas 126 1 3 := removed (C:=cv151) (by decide +kernel)
def cv152 : Cover := ⟨(.split 3 (.split 4 (.split 1 (.stop 0 65 2371 0) (.split 0 (.stop 0 67 68 0) (.stop 0 322 453 0))) (.stop 1536 1281 1474 92360)) (.stop 384 3201 7234 92356)),
(.split 4 (.stop 0 129 66 643) (.stop 512 129 4674 92357)),
(.split 17 (.stop 0 897 1410 3523) (.stop 128 8129 441346 98437)),
(.split 3 (.stop 0 193 450 1027) (.split 0 (.stop 960 769 66 23043) (.stop 128 577 9668 18181))),
(.split 0 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661)),
(.split 4 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 2 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 7 (.stop 0 1281 258 259) (.stop 128 577 18179 9668))⟩
set_option maxHeartbeats 1200000 in
theorem ban152 : Removed atlas 126 2 3 := removed (C:=cv152) (by decide +kernel)
def cv153 : Cover := ⟨(.split 3 (.split 5 (.stop 0 65 4291 0) (.split 16 (.stop 104384 66049 222722 46147) (.stop 117440 14657 207876 9627013))) (.stop 384 3201 7234 92356)),
(.split 4 (.stop 0 129 66 643) (.stop 512 129 4674 92357)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 0 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661)),
(.split 4 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 2 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 7 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372))⟩
set_option maxHeartbeats 1200000 in
theorem ban153 : Removed atlas 127 0 3 := removed (C:=cv153) (by decide +kernel)
def cv154 : Cover := ⟨(.split 3 (.split 5 (.stop 0 65 4291 0) (.split 16 (.stop 79936 46145 201603 1401988) (.stop 119936 43265 415811 3246661))) (.stop 384 3201 7234 92356)),
(.split 4 (.stop 0 129 66 643) (.stop 512 129 4674 92357)),
(.split 9 (.stop 0 641 1026 707) (.split 12 (.stop 1792 1 2949 5127) (.stop 512 2497 901 13766))),
(.split 3 (.stop 0 193 450 1027) (.split 0 (.stop 960 769 66 23043) (.stop 128 577 9668 18181))),
(.split 0 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661)),
(.split 4 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 2 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 7 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372))⟩
set_option maxHeartbeats 1200000 in
theorem ban154 : Removed atlas 127 1 3 := removed (C:=cv154) (by decide +kernel)
def cv155 : Cover := ⟨(.split 3 (.split 5 (.stop 0 65 4291 0) (.split 0 (.stop 34752 11265 28674 51267) (.split 1 (.stop 12160 41601 23044 1742470) (.stop 128 66 454 128)))) (.stop 384 3201 7234 92356)),
(.split 4 (.stop 0 129 66 643) (.stop 512 129 4674 92357)),
(.split 9 (.stop 0 641 1026 707) (.split 16 (.stop 12352 10241 8579 369605) (.stop 0 69 9672 0))),
(.split 3 (.stop 0 193 450 1027) (.split 0 (.stop 960 769 66 23043) (.stop 128 577 9668 18181))),
(.split 0 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661)),
(.split 4 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 2 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 7 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372))⟩
set_option maxHeartbeats 1200000 in
theorem ban155 : Removed atlas 127 2 3 := removed (C:=cv155) (by decide +kernel)
def cv156 : Cover := ⟨(.split 3 (.split 4 (.split 1 (.stop 0 65 2371 0) (.split 0 (.stop 0 67 68 0) (.stop 0 322 453 0))) (.stop 1536 1281 1474 92360)) (.stop 384 3201 7234 92356)),
(.split 4 (.stop 0 129 66 643) (.stop 512 129 4674 92357)),
(.split 9 (.split 6 (.split 7 (.stop 0 65 66 0) (.stop 64 321 770 23046)) (.stop 1280 193 40067 38852)) (.stop 128 2817 1346 92359)),
(.split 3 (.stop 0 193 450 1027) (.split 0 (.stop 960 769 66 23043) (.stop 128 577 9668 18181))),
(.split 0 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661)),
(.split 4 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 2 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 6 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653))⟩
set_option maxHeartbeats 1200000 in
theorem ban156 : Removed atlas 128 3 3 := removed (C:=cv156) (by decide +kernel)
def cv157 : Cover := ⟨(.split 3 (.split 4 (.split 1 (.stop 0 65 2371 0) (.split 0 (.stop 0 67 68 0) (.stop 0 322 453 0))) (.stop 1536 1281 1474 92360)) (.stop 384 3201 7234 92356)),
(.split 4 (.stop 0 129 66 643) (.stop 512 129 4674 92357)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 0 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661)),
(.split 4 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 2 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 16 (.stop 0 6849 6402 387) (.stop 256 1793 41283 133700))⟩
set_option maxHeartbeats 1200000 in
theorem ban157 : Removed atlas 129 0 3 := removed (C:=cv157) (by decide +kernel)
def cv158 : Cover := ⟨(.split 3 (.split 11 (.split 1 (.stop 0 641 1603 2628) (.stop 6400 769 46146 3011)) (.stop 896 11393 2242 37190)) (.stop 384 3201 7234 92356)),
(.split 4 (.stop 0 129 66 643) (.stop 512 129 4674 92357)),
(.split 12 (.stop 0 129 2 195) (.split 6 (.stop 128 321 2 1668) (.stop 128 1985 9667 15748))),
(.split 3 (.stop 0 193 450 1027) (.split 0 (.stop 960 769 66 23043) (.stop 128 577 9668 18181))),
(.split 0 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661)),
(.split 4 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 2 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 17 (.stop 0 8833 4610 388) (.stop 1280 193 120323 116676))⟩
set_option maxHeartbeats 1200000 in
theorem ban158 : Removed atlas 129 1 3 := removed (C:=cv158) (by decide +kernel)
def cv159 : Cover := ⟨(.split 3 (.split 4 (.split 1 (.stop 0 65 2371 0) (.split 0 (.stop 0 67 68 0) (.stop 0 322 453 0))) (.stop 1536 1281 1474 92360)) (.stop 384 3201 7234 92356)),
(.split 4 (.stop 0 129 66 643) (.stop 512 129 4674 92357)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 0 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661)),
(.split 4 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 2 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 16 (.stop 0 6849 6402 387) (.stop 256 1793 41283 133700))⟩
set_option maxHeartbeats 1200000 in
theorem ban159 : Removed atlas 130 0 3 := removed (C:=cv159) (by decide +kernel)
def cv160 : Cover := ⟨(.split 3 (.split 11 (.split 1 (.stop 0 641 1603 2628) (.stop 6400 769 46146 3011)) (.stop 896 11393 2242 37190)) (.stop 384 3201 7234 92356)),
(.split 4 (.stop 0 129 66 643) (.stop 512 129 4674 92357)),
(.split 12 (.stop 0 129 2 195) (.split 8 (.stop 2816 5505 1218 28931) (.split 21 (.stop 60736 23553 187394 6381511) (.stop 1088 3713 10883 299079)))),
(.split 3 (.stop 0 193 450 1027) (.split 0 (.stop 960 769 66 23043) (.stop 128 577 9668 18181))),
(.split 0 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661)),
(.split 4 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 2 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 16 (.stop 0 1409 3138 1220) (.stop 128 577 29123 54660))⟩
set_option maxHeartbeats 1200000 in
theorem ban160 : Removed atlas 130 1 3 := removed (C:=cv160) (by decide +kernel)
def cv161 : Cover := ⟨(.split 3 (.split 11 (.split 1 (.stop 0 641 1603 2628) (.stop 6400 769 46146 3011)) (.stop 896 11393 2242 37190)) (.stop 384 3201 7234 92356)),
(.split 4 (.stop 0 129 66 643) (.stop 512 129 4674 92357)),
(.split 8 (.stop 128 3073 642 707) (.split 21 (.stop 512 1985 46150 512) (.split 9 (.stop 576 129 5828 115462) (.stop 259 68 455 259)))),
(.split 3 (.stop 0 193 450 1027) (.split 0 (.stop 960 769 66 23043) (.stop 128 577 9668 18181))),
(.split 0 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661)),
(.split 4 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 2 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 17 (.stop 0 6273 5762 4099) (.stop 3968 18625 1068803 787909))⟩
set_option maxHeartbeats 1200000 in
theorem ban161 : Removed atlas 131 1 3 := removed (C:=cv161) (by decide +kernel)
def cv162 : Cover := ⟨(.split 3 (.split 11 (.split 1 (.stop 0 641 1603 2628) (.stop 6400 769 46146 3011)) (.stop 896 11393 2242 37190)) (.stop 384 3201 7234 92356)),
(.split 4 (.stop 0 129 66 643) (.stop 512 129 4674 92357)),
(.split 6 (.stop 0 705 450 1539) (.split 5 (.stop 4928 897 117891 111812) (.split 7 (.stop 192 321 67 192) (.stop 128 2689 323 46151)))),
(.split 3 (.stop 0 193 450 1027) (.split 0 (.stop 960 769 66 23043) (.stop 128 577 9668 18181))),
(.split 0 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661)),
(.split 4 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 2 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 22 (.stop 0 6273 5762 4099) (.stop 3968 18625 1068803 787909))⟩
set_option maxHeartbeats 1200000 in
theorem ban162 : Removed atlas 132 1 3 := removed (C:=cv162) (by decide +kernel)
def cv163 : Cover := ⟨(.split 3 (.split 4 (.split 1 (.stop 0 65 2371 0) (.split 0 (.stop 0 67 68 0) (.stop 0 322 453 0))) (.stop 1536 1281 1474 92360)) (.stop 384 3201 7234 92356)),
(.split 4 (.stop 0 129 66 643) (.stop 512 129 4674 92357)),
(.split 6 (.stop 0 705 450 1539) (.split 22 (.stop 1600 385 62083 103620) (.stop 384 3265 9666 59524))),
(.split 3 (.stop 0 193 450 1027) (.split 0 (.stop 960 769 66 23043) (.stop 128 577 9668 18181))),
(.split 0 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661)),
(.split 4 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 2 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban163 : Removed atlas 132 2 3 := removed (C:=cv163) (by decide +kernel)
def cv164 : Cover := ⟨(.split 3 (.split 4 (.split 1 (.stop 0 65 2371 0) (.split 0 (.stop 0 67 68 0) (.stop 0 322 453 0))) (.stop 1536 1281 1474 92360)) (.stop 384 3201 7234 92356)),
(.split 4 (.stop 0 129 66 643) (.stop 512 129 4674 92357)),
(.split 8 (.split 9 (.stop 192 513 3586 8451) (.stop 2048 1858 66821 9670)) (.stop 1920 257 2371 60741)),
(.split 3 (.stop 0 193 450 1027) (.split 0 (.stop 960 769 66 23043) (.stop 128 577 9668 18181))),
(.split 0 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661)),
(.split 4 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 2 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 6 (.stop 0 1537 450 196) (.stop 832 129 19395 3588))⟩
set_option maxHeartbeats 1200000 in
theorem ban164 : Removed atlas 133 3 3 := removed (C:=cv164) (by decide +kernel)
def cv165 : Cover := ⟨(.split 3 (.split 9 (.stop 128 1 1474 4291) (.stop 7616 24065 2050 46148)) (.stop 384 3201 7234 92356)),
(.split 4 (.stop 0 129 66 643) (.stop 512 129 4674 92357)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 0 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661)),
(.split 4 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 2 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 16 (.stop 0 2817 5954 3523) (.stop 896 8065 1203778 335555))⟩
set_option maxHeartbeats 1200000 in
theorem ban165 : Removed atlas 134 0 3 := removed (C:=cv165) (by decide +kernel)
def cv166 : Cover := ⟨(.split 3 (.split 9 (.stop 128 1 1474 4291) (.stop 7616 24065 2050 46148)) (.stop 384 3201 7234 92356)),
(.split 4 (.stop 0 129 66 643) (.stop 512 129 4674 92357)),
(.split 6 (.split 21 (.stop 192 641 6594 20101) (.stop 6528 24449 235842 2183875)) (.stop 576 129 8451 9668)),
(.split 3 (.stop 0 193 450 1027) (.split 0 (.stop 960 769 66 23043) (.stop 128 577 9668 18181))),
(.split 0 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661)),
(.split 4 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 2 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 22 (.stop 0 6273 5762 4099) (.stop 3968 18625 1068803 787909))⟩
set_option maxHeartbeats 1200000 in
theorem ban166 : Removed atlas 134 1 3 := removed (C:=cv166) (by decide +kernel)
def cv167 : Cover := ⟨(.split 2 (.split 4 (.split 0 (.stop 0 65 2372 0) (.split 1 (.stop 0 67 68 0) (.stop 0 322 453 0))) (.stop 1280 1537 1475 92359)) (.stop 384 3201 7235 92357)),
(.split 4 (.stop 0 65 130 644) (.stop 128 513 4675 92356)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 2 (.stop 0 129 578 708) (.stop 0 577 19395 18180)),
(.split 8 (.stop 0 1281 258 259) (.stop 128 577 18179 9668)),
(.split 0 (.stop 0 2241 2562 643) (.stop 6272 1025 94786 70468)),
(.split 4 (.stop 0 1025 130 260) (.stop 64 1089 130 23045))⟩
set_option maxHeartbeats 1200000 in
theorem ban167 : Removed atlas 135 0 3 := removed (C:=cv167) (by decide +kernel)
def cv168 : Cover := ⟨(.split 2 (.split 4 (.split 0 (.stop 0 65 2372 0) (.split 1 (.stop 0 67 68 0) (.stop 0 322 453 0))) (.stop 1280 1537 1475 92359)) (.stop 384 3201 7235 92357)),
(.split 4 (.stop 0 65 130 644) (.stop 128 513 4675 92356)),
(.split 2 (.stop 0 193 450 1027) (.split 0 (.stop 3008 2817 66 23043) (.stop 128 449 14532 15749))),
(.split 8 (.split 9 (.stop 192 513 8450 3587) (.stop 2048 1858 9669 66822)) (.stop 1920 257 2370 60740)),
(.split 2 (.stop 0 129 578 708) (.stop 0 577 19395 18180)),
(.split 6 (.stop 0 577 130 516) (.stop 7040 3457 226115 206660)),
(.split 0 (.stop 0 2241 2562 643) (.stop 6272 1025 94786 70468)),
(.split 4 (.stop 0 1025 130 260) (.stop 64 1089 130 23045))⟩
set_option maxHeartbeats 1200000 in
theorem ban168 : Removed atlas 136 3 3 := removed (C:=cv168) (by decide +kernel)
def cv169 : Cover := ⟨(.split 2 (.split 4 (.split 0 (.stop 0 65 2372 0) (.split 1 (.stop 0 67 68 0) (.stop 0 322 453 0))) (.stop 1280 1537 1475 92359)) (.stop 384 3201 7235 92357)),
(.split 4 (.stop 0 65 130 644) (.stop 128 513 4675 92356)),
(.split 2 (.stop 0 193 450 1027) (.split 0 (.stop 3008 2817 66 23043) (.stop 128 449 14532 15749))),
(.split 9 (.split 5 (.split 8 (.stop 0 65 66 0) (.stop 64 321 770 23046)) (.stop 1280 193 40067 38852)) (.stop 1408 1537 1346 92359)),
(.split 2 (.stop 0 129 578 708) (.stop 0 577 19395 18180)),
(.split 5 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 0 (.stop 0 2241 2562 643) (.stop 6272 1025 94786 70468)),
(.split 4 (.stop 0 1025 130 260) (.stop 64 1089 130 23045))⟩
set_option maxHeartbeats 1200000 in
theorem ban169 : Removed atlas 137 3 3 := removed (C:=cv169) (by decide +kernel)
def cv170 : Cover := ⟨(.split 2 (.split 6 (.stop 0 65 4290 0) (.split 0 (.stop 92352 41601 38274 814661) (.split 1 (.stop 12160 33921 23044 83973) (.stop 0 322 454 0)))) (.stop 384 3201 7235 92357)),
(.split 4 (.stop 0 65 130 644) (.stop 128 513 4675 92356)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 2 (.stop 0 129 578 708) (.stop 0 577 19395 18180)),
(.split 8 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 0 (.stop 0 2241 2562 643) (.stop 6272 1025 94786 70468)),
(.split 4 (.stop 0 1025 130 260) (.stop 64 1089 130 23045))⟩
set_option maxHeartbeats 1200000 in
theorem ban170 : Removed atlas 138 0 3 := removed (C:=cv170) (by decide +kernel)
def cv171 : Cover := ⟨(.split 2 (.split 6 (.stop 0 65 4290 0) (.split 22 (.stop 79936 46145 121603 2921989) (.stop 104576 33025 415811 278340))) (.stop 384 3201 7235 92357)),
(.split 4 (.stop 0 65 130 644) (.stop 128 513 4675 92356)),
(.split 2 (.stop 0 193 450 1027) (.split 0 (.stop 3008 2817 66 23043) (.stop 128 449 14532 15749))),
(.split 9 (.stop 0 641 1026 707) (.split 21 (.stop 55872 27521 174083 5097413) (.stop 46976 13441 95362 83460))),
(.split 2 (.stop 0 129 578 708) (.stop 0 577 19395 18180)),
(.split 8 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 0 (.stop 0 2241 2562 643) (.stop 6272 1025 94786 70468)),
(.split 4 (.stop 0 1025 130 260) (.stop 64 1089 130 23045))⟩
set_option maxHeartbeats 1200000 in
theorem ban171 : Removed atlas 138 2 3 := removed (C:=cv171) (by decide +kernel)
def cv172 : Cover := ⟨(.split 2 (.split 4 (.split 0 (.stop 0 65 2372 0) (.split 1 (.stop 0 67 68 0) (.stop 0 322 453 0))) (.stop 1280 1537 1475 92359)) (.stop 384 3201 7235 92357)),
(.split 4 (.stop 0 65 130 644) (.stop 128 513 4675 92356)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 2 (.stop 0 129 578 708) (.stop 0 577 19395 18180)),
(.split 24 (.split 6 (.stop 320 1 4738 325) (.stop 384 2689 51012 41286)) (.stop 320 705 642 69254)),
(.split 0 (.stop 0 2241 2562 643) (.stop 6272 1025 94786 70468)),
(.split 4 (.stop 0 1025 130 260) (.stop 64 1089 130 23045))⟩
set_option maxHeartbeats 1200000 in
theorem ban172 : Removed atlas 139 0 3 := removed (C:=cv172) (by decide +kernel)
def cv173 : Cover := ⟨(.split 2 (.split 4 (.split 0 (.stop 0 65 2372 0) (.split 1 (.stop 0 67 68 0) (.stop 0 322 453 0))) (.stop 1280 1537 1475 92359)) (.stop 384 3201 7235 92357)),
(.split 4 (.stop 0 65 130 644) (.stop 128 513 4675 92356)),
(.split 2 (.stop 0 193 450 1027) (.split 0 (.stop 3008 2817 66 23043) (.stop 128 449 14532 15749))),
(.split 11 (.stop 128 385 258 707) (.split 7 (.stop 128 321 2 1667) (.stop 128 1985 9667 15749))),
(.split 2 (.stop 0 129 578 708) (.stop 0 577 19395 18180)),
(.split 12 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 0 (.stop 0 2241 2562 643) (.stop 6272 1025 94786 70468)),
(.split 4 (.stop 0 1025 130 260) (.stop 64 1089 130 23045))⟩
set_option maxHeartbeats 1200000 in
theorem ban173 : Removed atlas 139 2 3 := removed (C:=cv173) (by decide +kernel)
def cv174 : Cover := ⟨(.split 2 (.split 4 (.split 0 (.stop 0 65 2372 0) (.split 1 (.stop 0 67 68 0) (.stop 0 322 453 0))) (.stop 1280 1537 1475 92359)) (.stop 384 3201 7235 92357)),
(.split 4 (.stop 0 65 130 644) (.stop 128 513 4675 92356)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 2 (.stop 0 129 578 708) (.stop 0 577 19395 18180)),
(.split 24 (.split 6 (.stop 320 1 130 4933) (.stop 57920 29313 35202 1411716)) (.stop 320 705 642 69254)),
(.split 0 (.stop 0 2241 2562 643) (.stop 6272 1025 94786 70468)),
(.split 4 (.stop 0 1025 130 260) (.stop 64 1089 130 23045))⟩
set_option maxHeartbeats 1200000 in
theorem ban174 : Removed atlas 140 0 3 := removed (C:=cv174) (by decide +kernel)
def cv175 : Cover := ⟨(.split 2 (.split 11 (.split 0 (.stop 0 641 1923 2308) (.stop 12032 1 46146 14019)) (.stop 896 15745 3010 54085)) (.stop 384 3201 7235 92357)),
(.split 4 (.stop 0 65 130 644) (.stop 128 513 4675 92356)),
(.split 2 (.stop 0 193 450 1027) (.split 0 (.stop 3008 2817 66 23043) (.stop 128 449 14532 15749))),
(.split 17 (.stop 128 4481 6146 10691) (.split 5 (.stop 8576 897 66 69252) (.stop 512 2497 1475 115460))),
(.split 2 (.stop 0 129 578 708) (.stop 0 577 19395 18180)),
(.split 1 (.split 6 (.stop 64 1 2 1605) (.stop 19264 9729 35202 470532)) (.stop 1664 833 29123 52228)),
(.split 0 (.stop 0 2241 2562 643) (.stop 6272 1025 94786 70468)),
(.split 4 (.stop 0 1025 130 260) (.stop 64 1089 130 23045))⟩
set_option maxHeartbeats 1200000 in
theorem ban175 : Removed atlas 140 1 3 := removed (C:=cv175) (by decide +kernel)
def cv176 : Cover := ⟨(.split 2 (.split 16 (.split 0 (.stop 1216 641 50179 34628) (.stop 71360 6337 23042 47235)) (.stop 128 4225 36418 393923)) (.stop 384 3201 7235 92357)),
(.split 4 (.stop 0 65 130 644) (.stop 128 513 4675 92356)),
(.split 2 (.stop 0 193 450 1027) (.split 0 (.stop 3008 2817 66 23043) (.stop 128 449 14532 15749))),
(.split 11 (.stop 128 385 258 707) (.split 5 (.stop 2816 5505 1218 28932) (.split 21 (.stop 87488 16641 114882 4327685) (.stop 34880 23553 29123 672389)))),
(.split 2 (.stop 0 129 578 708) (.stop 0 577 19395 18180)),
(.split 12 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 0 (.stop 0 2241 2562 643) (.stop 6272 1025 94786 70468)),
(.split 4 (.stop 0 1025 130 260) (.stop 64 1089 130 23045))⟩
set_option maxHeartbeats 1200000 in
theorem ban176 : Removed atlas 140 2 3 := removed (C:=cv176) (by decide +kernel)
def cv177 : Cover := ⟨(.split 2 (.split 4 (.split 0 (.stop 0 65 2372 0) (.split 1 (.stop 0 67 68 0) (.stop 0 322 453 0))) (.stop 1280 1537 1475 92359)) (.stop 384 3201 7235 92357)),
(.split 4 (.stop 0 65 130 644) (.stop 128 513 4675 92356)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 2 (.stop 0 129 578 708) (.stop 0 577 19395 18180)),
(.split 9 (.split 1 (.stop 192 129 386 2627) (.stop 1664 833 29124 52229)) (.stop 0 1025 642 23047)),
(.split 0 (.stop 0 2241 2562 643) (.stop 6272 1025 94786 70468)),
(.split 4 (.stop 0 1025 130 260) (.stop 64 1089 130 23045))⟩
set_option maxHeartbeats 1200000 in
theorem ban177 : Removed atlas 142 0 3 := removed (C:=cv177) (by decide +kernel)
def cv178 : Cover := ⟨(.split 2 (.split 9 (.stop 128 1 4290 1475) (.stop 21952 9729 2050 46148)) (.stop 384 3201 7235 92357)),
(.split 4 (.stop 0 65 130 644) (.stop 128 513 4675 92356)),
(.split 2 (.stop 0 193 450 1027) (.split 0 (.stop 3008 2817 66 23043) (.stop 128 449 14532 15749))),
(.split 16 (.stop 0 1409 898 3524) (.stop 128 8129 441347 98436)),
(.split 2 (.stop 0 129 578 708) (.stop 0 577 19395 18180)),
(.split 1 (.split 12 (.stop 640 257 3971 4485) (.stop 4544 1 706 17796)) (.stop 1664 833 29123 52228)),
(.split 0 (.stop 0 2241 2562 643) (.stop 6272 1025 94786 70468)),
(.split 4 (.stop 0 1025 130 260) (.stop 64 1089 130 23045))⟩
set_option maxHeartbeats 1200000 in
theorem ban178 : Removed atlas 143 1 3 := removed (C:=cv178) (by decide +kernel)
def cv179 : Cover := ⟨(.split 2 (.split 9 (.stop 128 1 4290 1475) (.stop 21952 9729 2050 46148)) (.stop 384 3201 7235 92357)),
(.split 4 (.stop 0 65 130 644) (.stop 128 513 4675 92356)),
(.split 2 (.stop 0 193 450 1027) (.split 0 (.stop 3008 2817 66 23043) (.stop 128 449 14532 15749))),
(.split 5 (.split 22 (.stop 192 513 962 19973) (.stop 59264 219521 2166850 22121411)) (.stop 576 129 8451 9668)),
(.split 2 (.stop 0 129 578 708) (.stop 0 577 19395 18180)),
(.split 12 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 0 (.stop 0 2241 2562 643) (.stop 6272 1025 94786 70468)),
(.split 4 (.stop 0 1025 130 260) (.stop 64 1089 130 23045))⟩
set_option maxHeartbeats 1200000 in
theorem ban179 : Removed atlas 143 2 3 := removed (C:=cv179) (by decide +kernel)
def cv180 : Cover := ⟨(.split 2 (.split 4 (.split 0 (.stop 0 65 2372 0) (.split 1 (.stop 0 67 68 0) (.stop 0 322 453 0))) (.stop 1280 1537 1475 92359)) (.stop 384 3201 7235 92357)),
(.split 4 (.stop 0 65 130 644) (.stop 128 513 4675 92356)),
(.split 2 (.stop 0 193 450 1027) (.split 0 (.stop 3008 2817 66 23043) (.stop 128 449 14532 15749))),
(.split 7 (.split 9 (.stop 192 513 3586 8451) (.stop 128 3778 108165 121542)) (.stop 1920 257 2371 60741)),
(.split 2 (.stop 0 129 578 708) (.stop 0 577 19395 18180)),
(.split 5 (.stop 0 1537 450 196) (.stop 832 129 19395 3588)),
(.split 0 (.stop 0 2241 2562 643) (.stop 6272 1025 94786 70468)),
(.split 4 (.stop 0 1025 130 260) (.stop 64 1089 130 23045))⟩
set_option maxHeartbeats 1200000 in
theorem ban180 : Removed atlas 144 3 3 := removed (C:=cv180) (by decide +kernel)
def cv181 : Cover := ⟨(.split 3 (.split 5 (.stop 384 193 2626 6147) (.split 7 (.stop 1664 577 322 23046) (.split 21 (.stop 64 1 2 196) (.stop 0 67 9671 0)))) (.stop 2048 3329 12098 114245)),
(.split 24 (.stop 0 513 515 1862) (.stop 384 7299 240709 255304)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 5 (.stop 0 385 1474 707) (.stop 256 1793 133698 58307)),
(.split 3 (.stop 0 1281 258 259) (.stop 128 577 18179 9668)),
(.split 0 (.stop 0 1537 450 196) (.stop 832 129 19395 3588)),
(.split 0 (.stop 0 577 130 516) (.stop 7040 3457 226115 206660))⟩
set_option maxHeartbeats 1200000 in
theorem ban181 : Removed atlas 146 0 3 := removed (C:=cv181) (by decide +kernel)
def cv182 : Cover := ⟨(.split 3 (.split 19 (.split 22 (.stop 3008 769 107459 181380) (.stop 704 14145 23042 127620)) (.stop 4736 1409 21444 277191)) (.stop 2048 3329 12098 114245)),
(.split 14 (.stop 192 321 1090 192) (.split 0 (.stop 1088 705 1410 4227) (.stop 1 66 2502 1))),
(.split 2 (.split 4 (.stop 192 513 8450 3587) (.stop 128 3778 121541 108166)) (.stop 1920 257 2370 60740)),
(.split 1 (.split 8 (.stop 128 129 642 771) (.stop 640 1217 15748 24261)) (.stop 576 129 8450 9669)),
(.split 5 (.stop 0 385 1474 707) (.stop 256 1793 133698 58307)),
(.split 3 (.stop 0 1281 258 259) (.stop 128 577 18179 9668)),
(.split 0 (.stop 0 1537 450 196) (.stop 832 129 19395 3588)),
(.split 0 (.stop 0 577 130 516) (.stop 7040 3457 226115 206660))⟩
set_option maxHeartbeats 1200000 in
theorem ban182 : Removed atlas 146 1 3 := removed (C:=cv182) (by decide +kernel)
def cv183 : Cover := ⟨(.split 3 (.split 6 (.stop 448 129 9602 2052) (.split 8 (.stop 96832 45057 9986 46147) (.split 12 (.split 4 (.stop 19392 258945 36355 54789) (.stop 4608 33153 697924 46152)) (.stop 2048 449 131 6280)))) (.stop 2048 3329 12098 114245)),
(.split 14 (.stop 192 321 1090 192) (.split 0 (.stop 1088 705 1410 4227) (.stop 1 66 2502 1))),
(.split 2 (.split 4 (.stop 192 513 8450 3587) (.stop 128 3778 121541 108166)) (.stop 1920 257 2370 60740)),
(.split 24 (.stop 0 2945 386 899) (.stop 1856 1409 69253 218822)),
(.split 5 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 3 (.stop 0 1281 258 259) (.stop 128 577 18179 9668)),
(.split 0 (.stop 0 1537 450 196) (.stop 832 129 19395 3588)),
(.split 0 (.stop 0 577 130 516) (.stop 7040 3457 226115 206660))⟩
set_option maxHeartbeats 1200000 in
theorem ban183 : Removed atlas 147 1 3 := removed (C:=cv183) (by decide +kernel)
def cv184 : Cover := ⟨(.split 3 (.split 5 (.split 8 (.split 9 (.stop 0 65 66 0) (.stop 1280 6273 58946 92358)) (.stop 320 65 770 23045)) (.stop 2688 21377 2370 624965)) (.stop 2048 3329 12098 114245)),
(.split 8 (.stop 64 513 258 1093) (.stop 0 641 1155 13319)),
(.split 2 (.split 4 (.stop 192 513 8450 3587) (.stop 128 3778 121541 108166)) (.stop 1920 257 2370 60740)),
(.split 1 (.split 8 (.stop 896 705 6402 4995) (.stop 128 833 15748 3589)) (.stop 576 129 8450 9669)),
(.split 7 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693)),
(.split 3 (.stop 0 1281 258 259) (.stop 128 577 18179 9668)),
(.split 0 (.stop 0 1537 450 196) (.stop 832 129 19395 3588)),
(.split 0 (.stop 0 577 130 516) (.stop 7040 3457 226115 206660))⟩
set_option maxHeartbeats 1200000 in
theorem ban184 : Removed atlas 150 3 3 := removed (C:=cv184) (by decide +kernel)
def cv185 : Cover := ⟨(.split 3 (.split 6 (.split 7 (.split 9 (.stop 0 65 66 0) (.split 4 (.stop 25472 4161 3906 472970) (.stop 3456 19457 11394 23047))) (.stop 320 65 770 23044)) (.stop 17408 98049 140994 552004)) (.stop 2048 3329 12098 114245)),
(.split 7 (.stop 64 257 514 1093) (.stop 0 641 1154 13319)),
(.split 2 (.split 4 (.stop 192 513 8450 3587) (.stop 128 3778 121541 108166)) (.stop 1920 257 2370 60740)),
(.split 1 (.split 9 (.stop 960 897 10179 26244) (.stop 5184 49666 11651 92356)) (.stop 576 129 8450 9669)),
(.split 6 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068)),
(.split 3 (.stop 0 1281 258 259) (.stop 128 577 18179 9668)),
(.split 0 (.stop 0 1537 450 196) (.stop 832 129 19395 3588)),
(.split 0 (.stop 0 577 130 516) (.stop 7040 3457 226115 206660))⟩
set_option maxHeartbeats 1200000 in
theorem ban185 : Removed atlas 151 3 3 := removed (C:=cv185) (by decide +kernel)
def cv186 : Cover := ⟨(.split 3 (.split 24 (.split 7 (.split 9 (.stop 14720 11457 2370 280836) (.split 11 (.stop 92352 1025 2818 14277) (.stop 35840 105601 3396 9799))) (.stop 1600 2241 6020 76549)) (.stop 4736 1409 21444 277191)) (.stop 2048 3329 12098 114245)),
(.split 14 (.stop 192 321 1090 192) (.split 0 (.stop 1088 705 1410 4227) (.stop 1 66 2502 1))),
(.split 2 (.split 4 (.stop 192 513 8450 3587) (.stop 128 3778 121541 108166)) (.stop 1920 257 2370 60740)),
(.split 16 (.stop 0 1409 898 3524) (.stop 128 8129 441347 98436)),
(.split 7 (.stop 0 1281 258 259) (.stop 128 577 18179 9668)),
(.split 3 (.stop 0 1281 258 259) (.stop 128 577 18179 9668)),
(.split 0 (.stop 0 1537 450 196) (.stop 832 129 19395 3588)),
(.split 0 (.stop 0 577 130 516) (.stop 7040 3457 226115 206660))⟩
set_option maxHeartbeats 1200000 in
theorem ban186 : Removed atlas 152 1 3 := removed (C:=cv186) (by decide +kernel)
def cv187 : Cover := ⟨(.split 3 (.split 8 (.split 0 (.split 4 (.stop 0 65 67 0) (.split 9 (.stop 4800 1089 773 110601) (.stop 2944 89857 3139 92357))) (.stop 12224 1985 23042 7683)) (.stop 27648 48129 12098 1634243)) (.stop 2048 3329 12098 114245)),
(.split 0 (.stop 192 1 2178 964) (.split 5 (.stop 6336 1 22979 57349) (.stop 1024 2689 1026 2691))),
(.split 2 (.split 4 (.stop 192 513 8450 3587) (.stop 128 3778 121541 108166)) (.stop 1920 257 2370 60740)),
(.split 1 (.split 7 (.stop 256 193 2306 7171) (.stop 37312 6593 66818 1462789)) (.stop 576 129 8450 9669)),
(.split 5 (.stop 0 577 130 516) (.stop 7040 3457 226115 206660)),
(.split 3 (.stop 0 1281 258 259) (.stop 128 577 18179 9668)),
(.split 0 (.stop 0 1537 450 196) (.stop 832 129 19395 3588)),
(.split 0 (.stop 0 577 130 516) (.stop 7040 3457 226115 206660))⟩
set_option maxHeartbeats 1200000 in
theorem ban187 : Removed atlas 153 3 3 := removed (C:=cv187) (by decide +kernel)
def cv188 : Cover := ⟨(.split 2 (.split 5 (.stop 448 129 9603 2053) (.split 7 (.stop 96832 45057 9986 46147) (.split 21 (.stop 64 1 2 196) (.stop 0 67 9671 0)))) (.stop 2048 3329 12099 114244)),
(.split 24 (.stop 0 513 515 1862) (.stop 384 7299 240709 255304)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 1 (.stop 0 1537 450 196) (.stop 832 129 19395 3588)),
(.split 1 (.stop 0 577 130 516) (.stop 7040 3457 226115 206660)),
(.split 6 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 2 (.stop 0 1281 258 259) (.stop 128 577 18179 9668))⟩
set_option maxHeartbeats 1200000 in
theorem ban188 : Removed atlas 154 0 3 := removed (C:=cv188) (by decide +kernel)
def cv189 : Cover := ⟨(.split 2 (.split 5 (.stop 448 129 9603 2053) (.split 7 (.stop 96832 45057 9986 46147) (.split 16 (.split 11 (.stop 2098752 96001 88834 144133) (.split 4 (.stop 136128 258945 100357 88519) (.stop 9536 513 23045 3782))) (.stop 8384 18817 3587 1681671)))) (.stop 2048 3329 12099 114244)),
(.split 19 (.stop 192 6657 130 3011) (.stop 2432 12929 194 831685)),
(.split 0 (.split 9 (.stop 960 2049 28611 22788) (.stop 0 26369 47043 92356)) (.stop 576 129 8450 9669)),
(.split 3 (.split 4 (.stop 192 513 8450 3587) (.stop 2048 1858 9669 66822)) (.stop 1920 257 2370 60740)),
(.split 1 (.stop 0 1537 450 196) (.stop 832 129 19395 3588)),
(.split 1 (.stop 0 577 130 516) (.stop 7040 3457 226115 206660)),
(.split 6 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 2 (.stop 0 1281 258 259) (.stop 128 577 18179 9668))⟩
set_option maxHeartbeats 1200000 in
theorem ban189 : Removed atlas 154 1 3 := removed (C:=cv189) (by decide +kernel)
def cv190 : Cover := ⟨(.split 2 (.split 6 (.stop 384 193 6146 2627) (.split 8 (.stop 1664 577 322 23047) (.split 12 (.stop 138560 897 22530 19012) (.split 21 (.split 22 (.stop 2624 1985 23042 23043) (.stop 0 450 1096 0)) (.stop 1 68 9674 1))))) (.stop 2048 3329 12099 114244)),
(.split 24 (.stop 0 129 1284 1478) (.stop 1280 257 29124 72904)),
(.split 17 (.stop 0 897 1410 3523) (.stop 128 8129 441346 98437)),
(.split 3 (.split 4 (.stop 192 513 8450 3587) (.stop 2048 1858 9669 66822)) (.stop 1920 257 2370 60740)),
(.split 1 (.stop 0 1537 450 196) (.stop 832 129 19395 3588)),
(.split 1 (.stop 0 577 130 516) (.stop 7040 3457 226115 206660)),
(.split 6 (.stop 0 385 1474 707) (.stop 256 1793 133698 58307)),
(.split 2 (.stop 0 1281 258 259) (.stop 128 577 18179 9668))⟩
set_option maxHeartbeats 1200000 in
theorem ban190 : Removed atlas 155 2 3 := removed (C:=cv190) (by decide +kernel)
def cv191 : Cover := ⟨(.split 2 (.split 16 (.stop 1280 4097 3266 6659) (.split 11 (.split 12 (.stop 0 65 325 0) (.stop 384 129 578 3399)) (.stop 1664 3649 259 13766))) (.stop 2048 3329 12099 114244)),
(.split 24 (.stop 192 6657 130 3011) (.stop 2432 12929 194 831685)),
(.split 0 (.split 19 (.stop 192 1665 22979 17028) (.stop 70400 21953 11906 415812)) (.stop 576 129 8450 9669)),
(.split 3 (.split 4 (.stop 192 513 8450 3587) (.stop 2048 1858 9669 66822)) (.stop 1920 257 2370 60740)),
(.split 1 (.stop 0 1537 450 196) (.stop 832 129 19395 3588)),
(.split 1 (.stop 0 577 130 516) (.stop 7040 3457 226115 206660)),
(.split 11 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 2 (.stop 0 1281 258 259) (.stop 128 577 18179 9668))⟩
set_option maxHeartbeats 1200000 in
theorem ban191 : Removed atlas 156 1 3 := removed (C:=cv191) (by decide +kernel)
def cv192 : Cover := ⟨(.split 2 (.split 11 (.split 24 (.split 21 (.split 22 (.stop 0 65 66 0) (.stop 64 321 770 23044)) (.stop 704 65 2 69256)) (.stop 128 2817 1346 277190)) (.stop 3968 385 322 15299)) (.stop 2048 3329 12099 114244)),
(.split 14 (.stop 64 321 326 64) (.split 21 (.stop 0 65 1156 2441) (.stop 1536 9217 41282 503369))),
(.split 17 (.stop 0 897 1410 3523) (.stop 128 8129 441346 98437)),
(.split 3 (.split 4 (.stop 192 513 8450 3587) (.stop 2048 1858 9669 66822)) (.stop 1920 257 2370 60740)),
(.split 1 (.stop 0 1537 450 196) (.stop 832 129 19395 3588)),
(.split 1 (.stop 0 577 130 516) (.stop 7040 3457 226115 206660)),
(.split 22 (.stop 0 8065 6082 452) (.stop 1664 10817 656579 988548)),
(.split 2 (.stop 0 1281 258 259) (.stop 128 577 18179 9668))⟩
set_option maxHeartbeats 1200000 in
theorem ban192 : Removed atlas 156 2 3 := removed (C:=cv192) (by decide +kernel)
def cv193 : Cover := ⟨(.split 2 (.split 11 (.split 22 (.split 4 (.stop 128 1 1794 5511) (.stop 29312 1665 35204 657797)) (.stop 8192 1025 590917 226119)) (.stop 3968 385 322 15299)) (.stop 2048 3329 12099 114244)),
(.split 14 (.stop 64 321 326 64) (.split 24 (.stop 64 129 259 4550) (.stop 64 1089 130 23047))),
(.split 17 (.stop 0 897 1410 3523) (.stop 128 8129 441346 98437)),
(.split 3 (.split 4 (.stop 192 513 8450 3587) (.stop 2048 1858 9669 66822)) (.stop 1920 257 2370 60740)),
(.split 1 (.stop 0 1537 450 196) (.stop 832 129 19395 3588)),
(.split 1 (.stop 0 577 130 516) (.stop 7040 3457 226115 206660)),
(.split 11 (.stop 0 257 130 4) (.split 9 (.stop 64 3585 18180 9669) (.stop 0 11458 66820 38856))),
(.split 2 (.stop 0 1281 258 259) (.stop 128 577 18179 9668))⟩
set_option maxHeartbeats 1200000 in
theorem ban193 : Removed atlas 157 2 3 := removed (C:=cv193) (by decide +kernel)
def cv194 : Cover := ⟨(.split 2 (.split 5 (.split 8 (.split 9 (.stop 0 65 66 0) (.split 4 (.stop 25472 3905 4162 472971) (.stop 8000 14913 11394 23046))) (.stop 320 65 770 23045)) (.stop 17408 98049 140994 552003)) (.stop 2048 3329 12099 114244)),
(.split 8 (.stop 64 513 258 1093) (.stop 0 641 1155 13319)),
(.split 0 (.split 9 (.stop 960 897 10179 26244) (.stop 5184 6402 54915 92356)) (.stop 576 129 8450 9669)),
(.split 3 (.split 4 (.stop 192 513 8450 3587) (.stop 2048 1858 9669 66822)) (.stop 1920 257 2370 60740)),
(.split 1 (.stop 0 1537 450 196) (.stop 832 129 19395 3588)),
(.split 1 (.stop 0 577 130 516) (.stop 7040 3457 226115 206660)),
(.split 5 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068)),
(.split 2 (.stop 0 1281 258 259) (.stop 128 577 18179 9668))⟩
set_option maxHeartbeats 1200000 in
theorem ban194 : Removed atlas 158 3 3 := removed (C:=cv194) (by decide +kernel)
def cv195 : Cover := ⟨(.split 2 (.split 6 (.split 7 (.split 9 (.stop 0 65 66 0) (.stop 6272 1281 58947 92358)) (.stop 320 65 770 23044)) (.stop 2688 21377 2370 624966)) (.stop 2048 3329 12099 114244)),
(.split 7 (.stop 64 257 514 1093) (.stop 0 641 1154 13319)),
(.split 0 (.split 7 (.stop 896 705 6402 4995) (.stop 128 833 15748 3589)) (.stop 576 129 8450 9669)),
(.split 3 (.split 4 (.stop 192 513 8450 3587) (.stop 2048 1858 9669 66822)) (.stop 1920 257 2370 60740)),
(.split 1 (.stop 0 1537 450 196) (.stop 832 129 19395 3588)),
(.split 1 (.stop 0 577 130 516) (.stop 7040 3457 226115 206660)),
(.split 8 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693)),
(.split 2 (.stop 0 1281 258 259) (.stop 128 577 18179 9668))⟩
set_option maxHeartbeats 1200000 in
theorem ban195 : Removed atlas 159 3 3 := removed (C:=cv195) (by decide +kernel)
def cv196 : Cover := ⟨(.split 2 (.split 7 (.split 1 (.split 4 (.stop 0 65 67 0) (.split 9 (.stop 4800 321 2309 110600) (.stop 89856 2945 3138 92356))) (.stop 12224 1985 23042 7683)) (.stop 27648 48129 12098 1634244)) (.stop 2048 3329 12099 114244)),
(.split 1 (.stop 192 2177 2 963) (.split 6 (.stop 6336 1 22980 57350) (.stop 1024 2689 1026 2691))),
(.split 0 (.split 8 (.stop 256 193 2306 7171) (.stop 37312 6593 66818 1462789)) (.stop 576 129 8450 9669)),
(.split 3 (.split 4 (.stop 192 513 8450 3587) (.stop 2048 1858 9669 66822)) (.stop 1920 257 2370 60740)),
(.split 1 (.stop 0 1537 450 196) (.stop 832 129 19395 3588)),
(.split 1 (.stop 0 577 130 516) (.stop 7040 3457 226115 206660)),
(.split 6 (.stop 0 577 130 516) (.stop 7040 3457 226115 206660)),
(.split 2 (.stop 0 1281 258 259) (.stop 128 577 18179 9668))⟩
set_option maxHeartbeats 1200000 in
theorem ban196 : Removed atlas 160 3 3 := removed (C:=cv196) (by decide +kernel)
def cv197 : Cover := ⟨(.split 2 (.split 8 (.split 24 (.split 4 (.stop 14720 2369 11459 280839) (.split 11 (.stop 2699456 165633 134146 140997) (.stop 44288 4865 5062 19528))) (.stop 1408 16003 48708 970311)) (.stop 1600 2241 76547 6020)) (.stop 2048 3329 12099 114244)),
(.split 14 (.stop 64 321 326 64) (.split 5 (.stop 1088 1409 2754 2180) (.stop 1 69 2505 1))),
(.split 17 (.stop 0 897 1410 3523) (.stop 128 8129 441346 98437)),
(.split 3 (.split 4 (.stop 192 513 8450 3587) (.stop 2048 1858 9669 66822)) (.stop 1920 257 2370 60740)),
(.split 1 (.stop 0 1537 450 196) (.stop 832 129 19395 3588)),
(.split 1 (.stop 0 577 130 516) (.stop 7040 3457 226115 206660)),
(.split 8 (.stop 0 1281 258 259) (.stop 128 577 18179 9668)),
(.split 2 (.stop 0 1281 258 259) (.stop 128 577 18179 9668))⟩
set_option maxHeartbeats 1200000 in
theorem ban197 : Removed atlas 161 2 3 := removed (C:=cv197) (by decide +kernel)
def cv198 : Cover := ⟨(.split 0 (.stop 0 321 642 708) (.split 2 (.stop 1664 577 322 23045) (.split 6 (.stop 23040 5185 6466 280837) (.split 11 (.stop 238272 833 15106 37638) (.stop 83840 8449 7810 12035))))),
(.split 24 (.stop 0 129 1284 1478) (.stop 1280 257 29124 72904)),
(.split 4 (.stop 0 641 1026 707) (.split 9 (.stop 2368 129 3204 38853) (.stop 128 2817 1346 92363))),
(.split 9 (.stop 0 641 1026 707) (.split 4 (.stop 55872 7425 86147 1172165) (.stop 1408 1537 1346 92363))),
(.split 0 (.stop 0 385 1474 707) (.stop 256 1793 133698 58307)),
(.split 0 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 1 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 2 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372))⟩
set_option maxHeartbeats 1200000 in
theorem ban198 : Removed atlas 162 2 3 := removed (C:=cv198) (by decide +kernel)
def cv199 : Cover := ⟨(.split 0 (.stop 0 321 642 708) (.split 2 (.stop 1664 577 322 23045) (.split 16 (.stop 64 1 2 196) (.stop 0 67 9670 0)))),
(.split 19 (.stop 0 513 515 1862) (.stop 384 7299 240709 255304)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 0 (.stop 0 385 1474 707) (.stop 256 1793 133698 58307)),
(.split 0 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 1 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 2 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372))⟩
set_option maxHeartbeats 1200000 in
theorem ban199 : Removed atlas 163 0 3 := removed (C:=cv199) (by decide +kernel)
def cv200 : Cover := ⟨(.split 0 (.stop 0 321 642 708) (.split 2 (.stop 1664 577 322 23045) (.split 16 (.stop 46144 18689 97026 10436) (.split 3 (.stop 1636928 8577 393602 319430) (.stop 128 68 9672 128))))),
(.split 14 (.stop 192 321 1090 192) (.split 3 (.stop 2240 129 8066 6085) (.stop 1664 10817 72898 329483))),
(.split 4 (.stop 0 641 1026 707) (.split 12 (.stop 1792 1 2949 5127) (.stop 512 2497 901 13766))),
(.split 4 (.split 19 (.split 0 (.split 3 (.stop 0 65 67 0) (.stop 64 321 770 23047)) (.stop 1280 193 40068 38853)) (.stop 7040 40449 44354 277188)) (.stop 1408 1537 1346 92359)),
(.split 0 (.stop 0 385 1474 707) (.stop 256 1793 133698 58307)),
(.split 0 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 1 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 2 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372))⟩
set_option maxHeartbeats 1200000 in
theorem ban200 : Removed atlas 163 1 3 := removed (C:=cv200) (by decide +kernel)
def cv201 : Cover := ⟨(.split 0 (.stop 0 321 642 708) (.split 2 (.stop 1664 577 322 23045) (.split 16 (.stop 64 1 2 196) (.stop 0 67 9670 0)))),
(.split 19 (.stop 0 513 515 1862) (.stop 384 7299 240709 255304)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 0 (.stop 0 385 1474 707) (.stop 256 1793 133698 58307)),
(.split 0 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 1 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 2 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372))⟩
set_option maxHeartbeats 1200000 in
theorem ban201 : Removed atlas 164 0 3 := removed (C:=cv201) (by decide +kernel)
def cv202 : Cover := ⟨(.split 0 (.stop 0 321 642 708) (.split 2 (.stop 1664 577 322 23045) (.split 17 (.split 11 (.split 3 (.stop 370304 2778497 2370 66371) (.stop 128 68 9672 128)) (.stop 16512 47169 6146 7430)) (.stop 12224 4865 32771 280838)))),
(.split 14 (.stop 192 321 1090 192) (.split 3 (.stop 2240 129 8066 6085) (.stop 1664 10817 72898 329483))),
(.split 4 (.stop 0 641 1026 707) (.split 5 (.stop 94784 11905 132868 1660997) (.stop 54208 23937 3586 1611145))),
(.split 17 (.stop 128 4481 6146 10691) (.split 0 (.stop 809792 71553 454658 20187971) (.stop 1280 193 40068 38853))),
(.split 0 (.stop 0 385 1474 707) (.stop 256 1793 133698 58307)),
(.split 0 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 1 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 2 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372))⟩
set_option maxHeartbeats 1200000 in
theorem ban202 : Removed atlas 164 1 3 := removed (C:=cv202) (by decide +kernel)
def cv203 : Cover := ⟨(.split 0 (.stop 0 321 642 708) (.split 2 (.stop 1664 577 322 23045) (.split 5 (.split 3 (.stop 23424 115457 6274 63493) (.stop 128 67 9671 128)) (.stop 512 57985 21250 58243)))),
(.split 8 (.stop 64 513 258 1093) (.stop 0 641 1155 13319)),
(.split 4 (.stop 0 641 1026 707) (.split 8 (.stop 235840 27777 2307 2718917) (.stop 769 324 25543 769))),
(.split 5 (.stop 0 705 450 1539) (.split 0 (.split 3 (.stop 10176 44865 25986 1411) (.stop 64 321 770 23047)) (.stop 1280 193 40068 38853))),
(.split 0 (.stop 0 385 1474 707) (.stop 256 1793 133698 58307)),
(.split 0 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 1 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 2 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372))⟩
set_option maxHeartbeats 1200000 in
theorem ban203 : Removed atlas 165 3 3 := removed (C:=cv203) (by decide +kernel)
def cv204 : Cover := ⟨(.split 0 (.stop 0 321 642 708) (.split 2 (.stop 1664 577 322 23045) (.split 9 (.split 3 (.stop 51200 115457 12226 46917) (.stop 128 67 9671 128)) (.stop 5376 2049 22659 23045)))),
(.split 7 (.stop 64 257 514 1093) (.stop 0 641 1154 13319)),
(.split 4 (.stop 0 641 1026 707) (.split 6 (.stop 140992 10369 85378 136133) (.stop 15040 1409 38853 733190))),
(.split 7 (.stop 128 3073 642 707) (.split 0 (.stop 10880 2049 58434 1080964) (.stop 253568 19585 240706 980037))),
(.split 0 (.stop 0 385 1474 707) (.stop 256 1793 133698 58307)),
(.split 0 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 1 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 2 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372))⟩
set_option maxHeartbeats 1200000 in
theorem ban204 : Removed atlas 166 3 3 := removed (C:=cv204) (by decide +kernel)
def cv205 : Cover := ⟨(.split 0 (.stop 0 321 642 708) (.split 2 (.stop 1664 577 322 23045) (.split 21 (.stop 64 1 2 196) (.stop 0 67 9670 0)))),
(.split 24 (.stop 0 513 515 1862) (.stop 384 7299 240709 255304)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 0 (.stop 0 385 1474 707) (.stop 256 1793 133698 58307)),
(.split 0 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 1 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 2 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372))⟩
set_option maxHeartbeats 1200000 in
theorem ban205 : Removed atlas 168 0 3 := removed (C:=cv205) (by decide +kernel)
def cv206 : Cover := ⟨(.split 0 (.stop 0 321 642 708) (.split 2 (.stop 1664 577 322 23045) (.split 8 (.split 11 (.split 9 (.stop 20160 755073 42370 92358) (.stop 3456 13569 588484 46153)) (.stop 331904 85633 56386 33732)) (.stop 46400 68481 6018 2180230)))),
(.split 14 (.stop 64 321 326 64) (.split 1 (.stop 704 2370 21830 704) (.stop 128 1345 14533 35210))),
(.split 4 (.stop 0 641 1026 707) (.split 16 (.stop 12352 10241 8579 369605) (.stop 0 69 9672 0))),
(.split 7 (.split 0 (.stop 704 3201 34946 53635) (.stop 1280 193 40067 38852)) (.stop 1920 257 2371 60741)),
(.split 0 (.stop 0 385 1474 707) (.stop 256 1793 133698 58307)),
(.split 0 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 1 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 2 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372))⟩
set_option maxHeartbeats 1200000 in
theorem ban206 : Removed atlas 168 2 3 := removed (C:=cv206) (by decide +kernel)
def cv207 : Cover := ⟨(.split 1 (.stop 0 641 322 707) (.split 3 (.stop 1664 577 322 23046) (.split 12 (.split 16 (.stop 19392 241921 70787 95365) (.stop 4288 12161 706434 47366)) (.stop 2048 449 131 6279)))),
(.split 14 (.stop 192 321 1090 192) (.split 0 (.stop 320 2370 7239 320) (.stop 1664 10177 105730 243147))),
(.split 12 (.stop 0 129 2 195) (.split 6 (.stop 128 321 2 1668) (.stop 128 1985 9667 15748))),
(.split 24 (.stop 0 2945 386 899) (.stop 1856 1409 69253 218822)),
(.split 0 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 3 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 1 (.stop 0 385 1474 707) (.stop 256 1793 133698 58307)),
(.split 1 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653))⟩
set_option maxHeartbeats 1200000 in
theorem ban207 : Removed atlas 169 1 3 := removed (C:=cv207) (by decide +kernel)
def cv208 : Cover := ⟨(.split 1 (.stop 0 641 322 707) (.split 3 (.stop 1664 577 322 23046) (.split 9 (.split 2 (.stop 51200 115457 12226 46917) (.stop 128 67 9672 128)) (.stop 2048 5377 22658 23045)))),
(.split 8 (.stop 64 513 258 1093) (.stop 0 641 1155 13319)),
(.split 8 (.stop 128 3073 642 707) (.split 1 (.stop 10880 2049 58434 1080964) (.stop 253568 19585 240706 980037))),
(.split 4 (.stop 0 641 1026 707) (.split 5 (.stop 140992 85377 10370 136133) (.stop 15040 1409 38852 733190))),
(.split 0 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 3 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 1 (.stop 0 385 1474 707) (.stop 256 1793 133698 58307)),
(.split 1 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653))⟩
set_option maxHeartbeats 1200000 in
theorem ban208 : Removed atlas 171 3 3 := removed (C:=cv208) (by decide +kernel)
def cv209 : Cover := ⟨(.split 1 (.stop 0 641 322 707) (.split 3 (.stop 1664 577 322 23046) (.split 6 (.split 2 (.stop 23424 115457 6274 63493) (.stop 128 67 9672 128)) (.stop 512 57985 21250 58243)))),
(.split 7 (.stop 64 257 514 1093) (.stop 0 641 1154 13319)),
(.split 6 (.stop 0 705 450 1539) (.split 1 (.split 2 (.stop 10176 44865 25986 1411) (.stop 64 321 770 23047)) (.stop 1280 193 40068 38853))),
(.split 4 (.stop 0 641 1026 707) (.split 7 (.stop 55872 11521 18563 1094341) (.stop 769 325 25543 769))),
(.split 0 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 3 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 1 (.stop 0 385 1474 707) (.stop 256 1793 133698 58307)),
(.split 1 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653))⟩
set_option maxHeartbeats 1200000 in
theorem ban209 : Removed atlas 172 3 3 := removed (C:=cv209) (by decide +kernel)
def cv210 : Cover := ⟨(.split 12 (.split 17 (.split 11 (.stop 0 66 323 0) (.stop 64 321 2 771)) (.stop 8192 1025 226115 590917)) (.stop 512 1 1091 1861)),
(.split 14 (.stop 192 321 1090 192) (.split 19 (.stop 64 1281 643 9159) (.stop 64 1089 130 23044))),
(.split 12 (.stop 0 129 2 195) (.split 1 (.stop 128 321 2 1668) (.stop 128 1985 9667 15748))),
(.split 17 (.stop 128 4481 6146 10691) (.split 2 (.stop 1152 65 2 15747) (.stop 12416 35777 9667 190853))),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 21 (.stop 0 8065 6082 452) (.stop 1664 10817 656579 988548)),
(.split 11 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 16 (.stop 0 1409 3138 1220) (.stop 128 577 29123 54660))⟩
set_option maxHeartbeats 1200000 in
theorem ban210 : Removed atlas 175 1 3 := removed (C:=cv210) (by decide +kernel)
def cv211 : Cover := ⟨(.split 11 (.split 17 (.split 12 (.stop 0 66 326 0) (.stop 64 321 2 771)) (.stop 8192 1025 590916 226118)) (.stop 512 1 1858 1092)),
(.split 14 (.stop 64 321 326 64) (.split 19 (.stop 64 129 259 4550) (.stop 64 1089 130 23047))),
(.split 17 (.stop 0 3201 258 3523) (.split 1 (.stop 1152 65 2 15748) (.stop 12416 35777 9667 190852))),
(.split 11 (.stop 128 385 258 707) (.split 2 (.stop 128 321 2 1667) (.stop 128 1985 9667 15749))),
(.split 16 (.stop 0 1409 3138 1220) (.stop 128 577 29123 54660)),
(.split 12 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 22 (.stop 0 8065 6082 452) (.stop 1664 10817 656579 988548)),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban211 : Removed atlas 175 2 3 := removed (C:=cv211) (by decide +kernel)
def cv212 : Cover := ⟨(.split 6 (.split 19 (.split 16 (.stop 3008 2945 5890 207877) (.split 9 (.stop 128 67 324 128) (.stop 3 68 455 3))) (.stop 0 1 1028 23045)) (.stop 64 1217 3588 37637)),
(.split 7 (.stop 64 257 514 1093) (.stop 0 641 1154 13319)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 6 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068)),
(.split 9 (.split 1 (.stop 64 1 2 1604) (.stop 12224 25217 20610 470532)) (.stop 0 1025 642 23047)),
(.split 8 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693)),
(.split 16 (.stop 0 6273 8258 3523) (.stop 896 65 29122 40069))⟩
set_option maxHeartbeats 1200000 in
theorem ban212 : Removed atlas 177 0 3 := removed (C:=cv212) (by decide +kernel)
def cv213 : Cover := ⟨(.split 6 (.split 22 (.split 7 (.stop 896 1153 4226 6019) (.stop 215040 140801 128834 8813509)) (.stop 12800 2561 1101635 65605)) (.stop 64 1217 3588 37637)),
(.split 7 (.stop 64 257 514 1093) (.stop 0 641 1154 13319)),
(.split 6 (.stop 0 705 450 1539) (.split 1 (.stop 55872 1921 23426 286916) (.split 5 (.stop 21824 9729 15618 325829) (.stop 23168 449 23043 27972)))),
(.split 7 (.stop 128 3073 642 707) (.split 2 (.stop 2368 1793 5762 89924) (.stop 128 1985 9667 210309))),
(.split 6 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068)),
(.split 21 (.stop 0 8065 6082 452) (.stop 1664 10817 656579 988548)),
(.split 8 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693)),
(.split 22 (.stop 0 8833 4610 388) (.stop 1280 193 120323 116676))⟩
set_option maxHeartbeats 1200000 in
theorem ban213 : Removed atlas 177 1 3 := removed (C:=cv213) (by decide +kernel)
def cv214 : Cover := ⟨(.split 6 (.split 7 (.split 11 (.split 9 (.stop 0 66 67 0) (.stop 2688 4353 6211 92356)) (.stop 512 1 1860 1094)) (.stop 320 65 770 23043)) (.stop 64 1217 3588 37637)),
(.split 7 (.stop 64 257 514 1093) (.stop 0 641 1154 13319)),
(.split 6 (.stop 0 705 450 1539) (.split 1 (.stop 55872 1921 23426 286916) (.split 5 (.stop 21824 9729 15618 325829) (.stop 23168 449 23043 27972)))),
(.split 7 (.stop 128 3073 642 707) (.split 2 (.stop 2368 1793 5762 89924) (.stop 128 1985 9667 210309))),
(.split 6 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068)),
(.split 12 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 8 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693)),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban214 : Removed atlas 177 2 3 := removed (C:=cv214) (by decide +kernel)
def cv215 : Cover := ⟨(.split 7 (.split 12 (.split 24 (.split 22 (.split 21 (.stop 0 65 66 0) (.stop 64 321 770 23044)) (.stop 704 65 2 69253)) (.stop 1344 1410 1539 277193)) (.stop 3968 385 322 15302)) (.stop 1600 2241 6018 76547)),
(.split 14 (.stop 192 321 1090 192) (.split 22 (.stop 0 1217 130 3210) (.stop 4864 8577 132482 820744))),
(.split 8 (.split 1 (.stop 704 2049 33794 52483) (.stop 27008 79553 87490 949635)) (.stop 1920 257 2371 60741)),
(.split 16 (.stop 0 1409 898 3524) (.stop 128 8129 441347 98436)),
(.split 7 (.stop 0 1281 258 259) (.stop 128 577 18179 9668)),
(.split 21 (.stop 0 8065 6082 452) (.stop 1664 10817 656579 988548)),
(.split 6 (.stop 0 577 130 516) (.stop 7040 3457 226115 206660)),
(.split 6 (.stop 0 1537 450 196) (.stop 832 129 19395 3588))⟩
set_option maxHeartbeats 1200000 in
theorem ban215 : Removed atlas 178 1 3 := removed (C:=cv215) (by decide +kernel)
def cv216 : Cover := ⟨(.split 7 (.split 22 (.stop 256 449 1538 8387) (.split 11 (.split 12 (.stop 0 65 328 0) (.stop 640 833 450 4)) (.stop 896 65 3 8583))) (.stop 1600 2241 6018 76547)),
(.split 19 (.stop 192 129 2818 6852) (.stop 896 257 130 69252)),
(.split 8 (.split 1 (.stop 704 2049 33794 52483) (.stop 27008 79553 87490 949635)) (.stop 1920 257 2371 60741)),
(.split 5 (.split 24 (.stop 384 1537 40258 22724) (.stop 11904 9986 82371 415812)) (.stop 576 129 8451 9668)),
(.split 7 (.stop 0 1281 258 259) (.stop 128 577 18179 9668)),
(.split 12 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 6 (.stop 0 577 130 516) (.stop 7040 3457 226115 206660)),
(.split 6 (.stop 0 1537 450 196) (.stop 832 129 19395 3588))⟩
set_option maxHeartbeats 1200000 in
theorem ban216 : Removed atlas 178 2 3 := removed (C:=cv216) (by decide +kernel)
def cv217 : Cover := ⟨(.split 5 (.split 17 (.split 12 (.stop 4992 193 1666 23750) (.stop 69120 132609 22466 44867)) (.stop 8192 1025 590916 226118)) (.stop 64 1217 37636 3589)),
(.split 8 (.stop 64 513 258 1093) (.stop 0 641 1155 13319)),
(.split 8 (.stop 128 3073 642 707) (.split 3 (.stop 2368 1793 5762 89924) (.stop 128 1985 9667 210309))),
(.split 5 (.stop 0 705 450 1539) (.split 0 (.stop 55872 1921 23426 286916) (.split 6 (.stop 21824 9729 15618 325829) (.stop 23168 449 23043 27972)))),
(.split 7 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693)),
(.split 12 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 5 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068)),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban217 : Removed atlas 180 2 3 := removed (C:=cv217) (by decide +kernel)
def cv218 : Cover := ⟨(.split 6 (.split 19 (.split 16 (.stop 3008 2945 5890 207877) (.split 9 (.stop 128 67 324 128) (.stop 3 68 455 3))) (.stop 0 1 1028 23045)) (.stop 64 1217 3588 37637)),
(.split 7 (.stop 64 257 514 1093) (.stop 0 641 1154 13319)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 6 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068)),
(.split 9 (.split 1 (.stop 64 1 1538 68) (.split 4 (.stop 3648 897 6146 138565) (.stop 384 3969 4036 92361))) (.stop 0 1025 642 23047)),
(.split 8 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693)),
(.split 16 (.stop 0 6273 8258 3523) (.stop 896 65 29122 40069))⟩
set_option maxHeartbeats 1200000 in
theorem ban218 : Removed atlas 181 0 3 := removed (C:=cv218) (by decide +kernel)
def cv219 : Cover := ⟨(.split 6 (.split 3 (.split 7 (.split 11 (.stop 6656 257 706 388) (.split 21 (.stop 12672 14657 36421 775816) (.stop 128 577 8451 29127))) (.stop 86016 59137 94786 1651268)) (.stop 10560 3009 3586 278404)) (.stop 64 1217 3588 37637)),
(.split 7 (.stop 64 257 514 1093) (.stop 0 641 1154 13319)),
(.split 6 (.stop 0 705 450 1539) (.split 3 (.stop 6080 705 1922 79363) (.split 7 (.stop 81152 15105 52290 388) (.stop 12224 125377 10882 2340743)))),
(.split 7 (.stop 128 3073 642 707) (.split 0 (.stop 10880 5505 30786 686980) (.stop 4352 11777 12099 7237))),
(.split 6 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068)),
(.split 9 (.split 24 (.stop 64 129 4738 324) (.stop 0 12289 5571 831686)) (.stop 0 1025 642 23047)),
(.split 8 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693)),
(.split 21 (.stop 0 1409 3138 1220) (.stop 128 577 29123 54660))⟩
set_option maxHeartbeats 1200000 in
theorem ban219 : Removed atlas 181 1 3 := removed (C:=cv219) (by decide +kernel)
def cv220 : Cover := ⟨(.split 6 (.split 3 (.split 7 (.split 21 (.stop 6656 12097 4930 93572) (.stop 2432 250241 1364292 20662215)) (.stop 86016 59137 94786 1651268)) (.stop 10560 3009 3586 278404)) (.stop 64 1217 3588 37637)),
(.split 7 (.stop 64 257 514 1093) (.stop 0 641 1154 13319)),
(.split 6 (.stop 0 705 450 1539) (.split 3 (.stop 6080 705 1922 79363) (.split 7 (.stop 81152 15105 52290 388) (.stop 12224 125377 10882 2340743)))),
(.split 7 (.stop 128 3073 642 707) (.split 0 (.stop 10880 5505 30786 686980) (.stop 4352 11777 12099 7237))),
(.split 6 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068)),
(.split 12 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 8 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693)),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban220 : Removed atlas 181 2 3 := removed (C:=cv220) (by decide +kernel)
def cv221 : Cover := ⟨(.split 7 (.split 12 (.split 22 (.split 9 (.stop 128 1 1794 5508) (.stop 29312 1665 35204 657797)) (.stop 8192 1025 226116 590918)) (.stop 3968 385 322 15302)) (.stop 1600 2241 6018 76547)),
(.split 14 (.stop 192 321 1090 192) (.split 24 (.stop 64 1281 643 9159) (.stop 64 1089 130 23044))),
(.split 8 (.split 3 (.stop 192 641 13698 14979) (.stop 5888 19649 29122 504580)) (.stop 1920 257 2371 60741)),
(.split 16 (.stop 0 1409 898 3524) (.stop 128 8129 441347 98436)),
(.split 7 (.stop 0 1281 258 259) (.stop 128 577 18179 9668)),
(.split 12 (.stop 0 257 130 4) (.split 4 (.stop 64 3585 18180 9669) (.stop 0 6657 38852 24264))),
(.split 6 (.stop 0 577 130 516) (.stop 7040 3457 226115 206660)),
(.split 6 (.stop 0 1537 450 196) (.stop 832 129 19395 3588))⟩
set_option maxHeartbeats 1200000 in
theorem ban221 : Removed atlas 182 1 3 := removed (C:=cv221) (by decide +kernel)
def cv222 : Cover := ⟨(.split 0 (.split 12 (.stop 896 65 130 388) (.stop 512 1 1092 1862)) (.stop 64 1217 37636 3589)),
(.split 3 (.stop 64 513 258 1093) (.stop 0 641 1155 13319)),
(.split 3 (.stop 128 3073 642 707) (.split 17 (.stop 21824 50817 126722 2643524) (.stop 128 3521 43715 660229))),
(.split 16 (.stop 0 1409 898 3524) (.stop 128 8129 441347 98436)),
(.split 2 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693)),
(.split 22 (.stop 0 1985 2050 3075) (.stop 128 3265 806146 579971)),
(.split 0 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068)),
(.split 6 (.stop 0 1537 450 196) (.stop 832 129 19395 3588))⟩
set_option maxHeartbeats 1200000 in
theorem ban222 : Removed atlas 185 1 3 := removed (C:=cv222) (by decide +kernel)
def cv223 : Cover := ⟨(.split 0 (.split 7 (.split 12 (.stop 6656 193 1282 22726) (.split 9 (.stop 6912 9025 10051 8196) (.stop 1856 513 23045 3782))) (.stop 14144 20545 6018 779396)) (.stop 64 1217 37636 3589)),
(.split 3 (.stop 64 513 258 1093) (.stop 0 641 1155 13319)),
(.split 3 (.stop 128 3073 642 707) (.split 17 (.stop 512 129 3266 42500) (.stop 128 1345 105732 131269))),
(.split 0 (.stop 0 705 450 1539) (.split 8 (.stop 768 65 14723 19460) (.stop 0 3713 3714 3))),
(.split 2 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693)),
(.split 12 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 0 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068)),
(.split 6 (.stop 0 1537 450 196) (.stop 832 129 19395 3588))⟩
set_option maxHeartbeats 1200000 in
theorem ban223 : Removed atlas 185 2 3 := removed (C:=cv223) (by decide +kernel)
def cv224 : Cover := ⟨(.split 0 (.split 3 (.split 5 (.split 4 (.stop 0 66 67 0) (.stop 2432 15618 46148 28358)) (.stop 88576 44033 19394 2750535)) (.stop 320 65 770 23044)) (.stop 64 1217 37636 3589)),
(.split 3 (.stop 64 513 258 1093) (.stop 0 641 1155 13319)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 2 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693)),
(.split 5 (.stop 0 1537 450 196) (.stop 832 129 19395 3588)),
(.split 0 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068)),
(.split 16 (.stop 0 2817 5954 3523) (.stop 896 8065 1203778 335555))⟩
set_option maxHeartbeats 1200000 in
theorem ban224 : Removed atlas 186 0 3 := removed (C:=cv224) (by decide +kernel)
def cv225 : Cover := ⟨(.split 1 (.split 20 (.stop 0 321 12994 0) (.split 4 (.stop 104384 11265 28674 153923) (.split 6 (.stop 46144 769 15620 31687) (.stop 28672 8961 4802 824395)))) (.stop 64 1217 3588 37637)),
(.split 2 (.stop 64 257 514 1093) (.stop 0 641 1154 13319)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 1 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068)),
(.split 22 (.stop 0 5761 7618 2755) (.stop 896 6529 838978 175043)),
(.split 3 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693)),
(.split 6 (.stop 0 1537 450 196) (.stop 832 129 19395 3588))⟩
set_option maxHeartbeats 1200000 in
theorem ban225 : Removed atlas 187 0 3 := removed (C:=cv225) (by decide +kernel)
def cv226 : Cover := ⟨(.split 1 (.split 18 (.stop 0 321 12994 0) (.split 11 (.stop 1984448 66689 14466 474179) (.stop 2240 641 2 9735))) (.stop 64 1217 3588 37637)),
(.split 2 (.stop 64 257 514 1093) (.stop 0 641 1154 13319)),
(.split 1 (.stop 0 705 450 1539) (.split 0 (.stop 4928 897 117891 111812) (.split 2 (.stop 192 321 67 192) (.stop 128 2689 323 46151)))),
(.split 2 (.stop 128 3073 642 707) (.split 5 (.stop 21824 5889 26498 235844) (.stop 4160 2177 9667 261381))),
(.split 1 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068)),
(.split 12 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 3 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693)),
(.split 6 (.stop 0 1537 450 196) (.stop 832 129 19395 3588))⟩
set_option maxHeartbeats 1200000 in
theorem ban226 : Removed atlas 187 2 3 := removed (C:=cv226) (by decide +kernel)
def cv227 : Cover := ⟨(.split 1 (.split 8 (.split 16 (.stop 13376 46721 25474 548357) (.split 4 (.split 2 (.stop 0 65 69 0) (.stop 113920 60033 57666 46147)) (.stop 131 69 5323 131))) (.stop 14144 20545 6018 779395)) (.stop 64 1217 3588 37637)),
(.split 2 (.stop 64 257 514 1093) (.stop 0 641 1154 13319)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 1 (.stop 0 2689 1602 196) (.stop 192 1281 38851 40068)),
(.split 5 (.stop 0 1537 450 196) (.stop 832 129 19395 3588)),
(.split 3 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693)),
(.split 16 (.stop 0 2817 5954 3523) (.stop 896 8065 1203778 335555))⟩
set_option maxHeartbeats 1200000 in
theorem ban227 : Removed atlas 188 0 3 := removed (C:=cv227) (by decide +kernel)
def cv228 : Cover := ⟨(.split 8 (.split 24 (.stop 128 385 1474 3523) (.stop 3776 1 1794 415815)) (.stop 64 1217 3586 37635)),
(.split 5 (.stop 192 129 642 3142) (.stop 1280 12289 21826 221254)),
(.split 21 (.stop 0 3009 962 3) (.stop 128 2177 116675 36420)),
(.split 36 (.stop 128 8705 26114 6083) (.stop 128 3265 127618 806149)),
(.split 0 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 2 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 11 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 6 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693))⟩
set_option maxHeartbeats 1200000 in
theorem ban228 : Removed atlas 6 1 2 := removed (C:=cv228) (by decide +kernel)
def cv229 : Cover := ⟨(.split 7 (.split 11 (.split 27 (.stop 1600 2561 130 21828) (.split 12 (.stop 0 67 328 0) (.stop 1 66 452 1))) (.stop 3968 385 322 15299)) (.stop 2048 3329 12099 114244)),
(.split 14 (.stop 64 321 326 64) (.split 31 (.stop 64 897 7172 15689) (.stop 24704 58369 390276 10210695))),
(.split 17 (.stop 0 897 1410 3523) (.stop 128 8129 441346 98437)),
(.split 26 (.stop 128 1537 258 707) (.stop 320 1 2819 1668)),
(.split 0 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 2 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 36 (.stop 0 4993 8770 11203) (.stop 1664 24193 14730562 11688131)),
(.split 7 (.stop 0 1281 258 259) (.stop 128 577 18179 9668))⟩
set_option maxHeartbeats 1200000 in
theorem ban229 : Removed atlas 10 2 0 := removed (C:=cv229) (by decide +kernel)
def cv230 : Cover := ⟨(.split 31 (.split 33 (.stop 11392 2817 2134020 700357) (.split 34 (.split 27 (.stop 1152 65 68 1152) (.stop 2368 25473 3203 3525)) (.stop 704 1409 4226 1247562))) (.stop 2240 18241 3556738 3315971)),
(.split 29 (.stop 192 897 514 709) (.split 21 (.stop 704 257 2756 46602) (.stop 1664 4737 20611 18181))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 0 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 2 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 22 (.stop 0 4609 898 260) (.stop 3776 9089 601859 102084)),
(.split 24 (.stop 0 2241 4354 899) (.stop 4736 2945 5570 831684))⟩
set_option maxHeartbeats 1200000 in
theorem ban230 : Removed atlas 14 0 2 := removed (C:=cv230) (by decide +kernel)
def cv231 : Cover := ⟨(.split 8 (.split 16 (.stop 1280 2305 25475 53444) (.split 9 (.stop 13568 1089 834 207877) (.split 26 (.stop 277184 15105 60418 44998) (.stop 65600 921665 387586 67331)))) (.stop 1600 2241 76546 6019)),
(.split 29 (.stop 192 129 514 1478) (.split 5 (.stop 20672 20097 4994 405445) (.stop 31040 436545 142210 818307))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 0 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 2 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 8 (.stop 0 1281 258 259) (.stop 128 577 18179 9668)),
(.split 16 (.stop 0 2817 5954 3523) (.stop 896 8065 1203778 335555))⟩
set_option maxHeartbeats 1200000 in
theorem ban231 : Removed atlas 18 0 1 := removed (C:=cv231) (by decide +kernel)
def cv232 : Cover := ⟨(.split 8 (.split 15 (.stop 448 897 10882 18180) (.split 34 (.stop 114240 6273 106114 23638981) (.split 9 (.stop 320 69 70 320) (.split 27 (.stop 1065152 967041 3001474 427975) (.stop 65600 921665 387586 67331))))) (.stop 2048 3329 12098 114245)),
(.split 29 (.stop 192 897 514 709) (.split 5 (.stop 31040 4993 27652 517192) (.stop 31040 436545 818308 142213))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 16 (.stop 0 3137 2946 1796) (.stop 2304 769 104515 201796)),
(.split 8 (.stop 0 1281 258 259) (.stop 128 577 18179 9668)),
(.split 1 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 3 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100))⟩
set_option maxHeartbeats 1200000 in
theorem ban232 : Removed atlas 27 0 2 := removed (C:=cv232) (by decide +kernel)
def cv233 : Cover := ⟨(.split 36 (.split 38 (.stop 11392 2817 700354 2134019) (.split 39 (.split 26 (.stop 1152 65 68 1152) (.stop 2368 25473 3203 3525)) (.stop 704 1409 4226 1247559))) (.stop 2240 18241 3315972 3556741)),
(.split 29 (.stop 192 129 514 1478) (.split 16 (.stop 320 705 258 18953) (.stop 1664 4737 18178 20612))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 19 (.stop 0 2241 4354 899) (.stop 4736 2945 5570 831684)),
(.split 17 (.stop 0 4609 898 260) (.stop 3776 9089 601859 102084)),
(.split 1 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 3 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100))⟩
set_option maxHeartbeats 1200000 in
theorem ban233 : Removed atlas 32 0 1 := removed (C:=cv233) (by decide +kernel)
def cv234 : Cover := ⟨(.split 5 (.split 19 (.stop 1152 3969 10690 27589) (.stop 0 1729 3843 415814)) (.stop 64 1217 37636 3589)),
(.split 8 (.stop 64 513 258 1093) (.stop 0 641 1155 13319)),
(.split 37 (.stop 0 9345 2178 1987) (.stop 128 3265 127619 806148)),
(.split 17 (.stop 128 3073 9090 131) (.stop 512 18817 1189186 328260)),
(.split 7 (.stop 0 897 1922 1283) (.stop 4352 385 99650 26693)),
(.split 12 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 1 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 3 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100))⟩
set_option maxHeartbeats 1200000 in
theorem ban234 : Removed atlas 33 2 1 := removed (C:=cv234) (by decide +kernel)
def cv235 : Cover := ⟨(.split 7 (.split 12 (.split 26 (.stop 1600 2561 130 21829) (.split 11 (.stop 0 67 325 0) (.stop 1 66 452 1))) (.stop 3968 385 322 15302)) (.stop 1600 2241 6018 76547)),
(.split 14 (.stop 192 321 1090 192) (.split 31 (.stop 64 1153 1538 11077) (.stop 2304 769 104514 605515))),
(.split 27 (.stop 0 129 386 195) (.stop 896 1 10306 5700)),
(.split 16 (.stop 0 1409 898 3524) (.stop 128 8129 441347 98436)),
(.split 7 (.stop 0 1281 258 259) (.stop 128 577 18179 9668)),
(.split 36 (.stop 0 4993 8770 11203) (.stop 1664 24193 14730562 11688131)),
(.split 1 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100)),
(.split 3 (.stop 0 3521 2818 259) (.stop 0 641 2370 12100))⟩
set_option maxHeartbeats 1200000 in
theorem ban235 : Removed atlas 35 1 0 := removed (C:=cv235) (by decide +kernel)
def cv236 : Cover := ⟨(.split 2 (.split 4 (.split 0 (.stop 0 65 2373 0) (.split 1 (.stop 0 67 68 0) (.stop 0 322 453 0))) (.stop 1280 1537 1475 92358)) (.stop 384 3201 92354 7236)),
(.split 4 (.stop 0 513 66 259) (.stop 128 513 4675 92359)),
(.split 27 (.stop 0 129 386 195) (.stop 896 1 10306 5700)),
(.split 2 (.stop 0 449 194 1028) (.split 0 (.stop 3008 2817 66 23044) (.stop 128 449 15748 14533))),
(.split 4 (.stop 0 1025 130 260) (.stop 64 1089 130 23045)),
(.split 0 (.stop 0 2241 2562 643) (.stop 6272 1025 94786 70468)),
(.split 7 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 2 (.stop 0 129 578 708) (.stop 0 577 19395 18180))⟩
set_option maxHeartbeats 1200000 in
theorem ban236 : Removed atlas 42 1 0 := removed (C:=cv236) (by decide +kernel)
def cv237 : Cover := ⟨(.split 3 (.split 11 (.split 7 (.stop 832 5505 898 9219) (.stop 8256 49089 3587 1445767)) (.stop 512 1 1859 1093)) (.stop 384 3201 92355 7237)),
(.split 4 (.stop 0 65 514 260) (.stop 512 129 4674 92358)),
(.split 3 (.stop 0 449 194 1028) (.split 0 (.stop 960 769 66 23044) (.stop 128 577 18180 9669))),
(.split 26 (.stop 128 1537 258 707) (.stop 320 1 2819 1668)),
(.split 7 (.stop 0 129 578 708) (.stop 0 577 19395 18180)),
(.split 2 (.stop 0 1153 0 1153) (.stop 128 1345 43715 35204)),
(.split 4 (.stop 0 1025 130 260) (.stop 896 257 130 23045)),
(.split 0 (.stop 0 1217 1666 1411) (.stop 11776 3329 196931 206661))⟩
set_option maxHeartbeats 1200000 in
theorem ban237 : Removed atlas 59 2 0 := removed (C:=cv237) (by decide +kernel)
def cv238 : Cover := ⟨(.split 1 (.stop 0 65 1282 707) (.split 3 (.stop 2304 705 14531 13317) (.split 31 (.stop 3392 1025 1282 600646) (.stop 896 1 10307 109385)))),
(.split 14 (.stop 64 321 326 64) (.split 0 (.stop 448 897 4164 10630) (.stop 1664 10817 72901 329482))),
(.split 17 (.stop 0 897 1410 3523) (.stop 128 8129 441346 98437)),
(.split 26 (.stop 128 1537 258 707) (.stop 320 1 2819 1668)),
(.split 1 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 2 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 3 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 0 (.stop 0 449 130 643) (.stop 832 129 59522 47363))⟩
set_option maxHeartbeats 1200000 in
theorem ban238 : Removed atlas 76 2 0 := removed (C:=cv238) (by decide +kernel)
def cv239 : Cover := ⟨(.split 1 (.stop 0 65 1282 707) (.split 3 (.stop 2304 705 14531 13317) (.split 11 (.stop 138560 1281 11522 20420) (.split 37 (.stop 5056 19073 32388 981450) (.split 12 (.stop 59520 833 130 23044) (.stop 128 1 69 1101)))))),
(.split 14 (.stop 192 321 1090 192) (.split 0 (.stop 2240 2817 770 36042) (.stop 1280 8129 27906 165318))),
(.split 39 (.split 22 (.stop 9344 2561 597826 228035) (.stop 33536 321 9666 1630596)) (.stop 128 2817 1346 831686)),
(.split 4 (.stop 0 1281 386 707) (.split 7 (.stop 55872 99713 23555 2431942) (.stop 59200 22401 66818 2203336))),
(.split 1 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 2 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 3 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 0 (.stop 0 449 130 643) (.stop 832 129 59522 47363))⟩
set_option maxHeartbeats 1200000 in
theorem ban239 : Removed atlas 84 1 1 := removed (C:=cv239) (by decide +kernel)
def cv240 : Cover := ⟨(.split 1 (.stop 0 65 1282 707) (.split 3 (.stop 2304 705 14531 13317) (.split 11 (.stop 138560 1281 11522 20420) (.split 31 (.stop 1984 13313 72898 5892) (.stop 128 1 1093 65611))))),
(.split 14 (.stop 192 321 1090 192) (.split 0 (.stop 2240 2817 770 36042) (.stop 1280 8129 27906 165318))),
(.split 6 (.split 0 (.stop 128 129 770 643) (.stop 512 1537 38851 36421)) (.stop 576 129 8451 9668)),
(.split 4 (.stop 0 1281 386 707) (.split 7 (.stop 55872 99713 23555 2431942) (.stop 59200 22401 66818 2203336))),
(.split 1 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372)),
(.split 2 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 3 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 0 (.stop 0 449 130 643) (.stop 832 129 59522 47363))⟩
set_option maxHeartbeats 1200000 in
theorem ban240 : Removed atlas 84 1 2 := removed (C:=cv240) (by decide +kernel)
def cv241 : Cover := ⟨(.split 3 (.split 5 (.stop 384 193 2626 6147) (.split 7 (.stop 1664 577 322 23046) (.split 11 (.split 31 (.stop 2944 42433 4930 394119) (.stop 3008 14465 5632450 623750)) (.stop 832 129 3 3079)))) (.stop 2048 3329 12098 114245)),
(.split 14 (.stop 64 321 326 64) (.split 0 (.stop 1472 257 2372 24326) (.stop 2624 5377 58309 151946))),
(.split 2 (.split 4 (.stop 192 513 8450 3587) (.stop 128 3778 121541 108166)) (.stop 1920 257 2370 60740)),
(.split 1 (.split 8 (.stop 128 129 642 771) (.stop 640 1217 15748 24261)) (.stop 576 129 8450 9669)),
(.split 5 (.stop 0 385 1474 707) (.stop 256 1793 133698 58307)),
(.split 3 (.stop 0 1281 258 259) (.stop 128 577 18179 9668)),
(.split 0 (.stop 0 1537 450 196) (.stop 832 129 19395 3588)),
(.split 0 (.stop 0 577 130 516) (.stop 7040 3457 226115 206660))⟩
set_option maxHeartbeats 1200000 in
theorem ban241 : Removed atlas 146 2 1 := removed (C:=cv241) (by decide +kernel)
def cv242 : Cover := ⟨(.split 3 (.split 5 (.stop 384 193 2626 6147) (.split 7 (.stop 1664 577 322 23046) (.split 11 (.split 31 (.stop 384 19073 4933 103047) (.stop 12416 961 3082498 207878)) (.stop 832 129 3 3079)))) (.stop 2048 3329 12098 114245)),
(.split 14 (.stop 64 321 326 64) (.split 0 (.stop 1472 257 2372 24326) (.stop 2624 5377 58309 151946))),
(.split 2 (.split 4 (.stop 192 513 8450 3587) (.stop 128 3778 121541 108166)) (.stop 1920 257 2370 60740)),
(.split 34 (.split 17 (.stop 9344 2561 228034 597827) (.stop 33536 321 9666 1630595)) (.stop 1344 1410 1539 831687)),
(.split 5 (.stop 0 385 1474 707) (.stop 256 1793 133698 58307)),
(.split 3 (.stop 0 1281 258 259) (.stop 128 577 18179 9668)),
(.split 0 (.stop 0 1537 450 196) (.stop 832 129 19395 3588)),
(.split 0 (.stop 0 577 130 516) (.stop 7040 3457 226115 206660))⟩
set_option maxHeartbeats 1200000 in
theorem ban242 : Removed atlas 146 2 2 := removed (C:=cv242) (by decide +kernel)
def cv243 : Cover := ⟨(.split 3 (.split 15 (.stop 448 897 10882 18180) (.split 32 (.stop 54656 3521 27202 7525764) (.split 16 (.stop 2042816 72705 613890 98298951) (.split 26 (.stop 258944 22209 13186 1156) (.stop 149504 13313 12227 113992))))) (.stop 2048 3329 12098 114245)),
(.split 29 (.stop 192 897 514 709) (.split 0 (.stop 31040 4993 27652 517192) (.stop 31040 436545 818308 142213))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 16 (.stop 0 3137 2946 1796) (.stop 2304 769 104515 201796)),
(.split 3 (.stop 0 1281 258 259) (.stop 128 577 18179 9668)),
(.split 0 (.stop 0 1537 450 196) (.stop 832 129 19395 3588)),
(.split 0 (.stop 0 577 130 516) (.stop 7040 3457 226115 206660))⟩
set_option maxHeartbeats 1200000 in
theorem ban243 : Removed atlas 148 0 2 := removed (C:=cv243) (by decide +kernel)
def cv244 : Cover := ⟨(.split 2 (.split 12 (.split 32 (.stop 832 8449 6274 94787) (.stop 3200 385 299074 65604)) (.stop 512 1 1092 1862)) (.stop 2048 3329 12099 114244)),
(.split 24 (.stop 192 6657 130 3011) (.stop 2432 12929 194 831685)),
(.split 0 (.split 31 (.stop 896 2433 9666 136131) (.stop 2048 1025 41410 415813)) (.stop 576 129 8450 9669)),
(.split 3 (.split 4 (.stop 192 513 8450 3587) (.stop 2048 1858 9669 66822)) (.stop 1920 257 2370 60740)),
(.split 1 (.stop 0 1537 450 196) (.stop 832 129 19395 3588)),
(.split 1 (.stop 0 577 130 516) (.stop 7040 3457 226115 206660)),
(.split 11 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 2 (.stop 0 1281 258 259) (.stop 128 577 18179 9668))⟩
set_option maxHeartbeats 1200000 in
theorem ban244 : Removed atlas 157 1 2 := removed (C:=cv244) (by decide +kernel)
def cv245 : Cover := ⟨(.split 0 (.stop 0 321 642 708) (.split 37 (.stop 3392 1025 1282 600645) (.stop 896 1 10307 109380))),
(.split 14 (.stop 192 321 1090 192) (.split 3 (.stop 2240 129 8066 6085) (.stop 1664 10817 72898 329483))),
(.split 27 (.stop 0 129 386 195) (.stop 896 1 10306 5700)),
(.split 16 (.stop 0 1409 898 3524) (.stop 128 8129 441347 98436)),
(.split 0 (.stop 0 385 1474 707) (.stop 256 1793 133698 58307)),
(.split 0 (.stop 0 705 1794 1027) (.stop 2432 6145 41282 99653)),
(.split 1 (.stop 0 1153 0 1153) (.stop 2112 897 43715 6021)),
(.split 2 (.stop 0 2049 2498 707) (.stop 128 769 21826 2372))⟩
set_option maxHeartbeats 1200000 in
theorem ban245 : Removed atlas 167 1 0 := removed (C:=cv245) (by decide +kernel)
def cv246 : Cover := ⟨(.split 8 (.split 16 (.stop 1280 2305 25475 53444) (.split 9 (.stop 13568 1089 834 207877) (.split 26 (.stop 277184 15105 60418 44998) (.stop 65600 921665 387586 67331)))) (.stop 1600 2241 76546 6019)),
(.split 29 (.stop 192 129 514 1478) (.split 5 (.stop 20672 20097 4994 405445) (.stop 31040 436545 142210 818307))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 5 (.stop 0 577 130 516) (.stop 7040 3457 226115 206660)),
(.split 5 (.stop 0 1537 450 196) (.stop 832 129 19395 3588)),
(.split 8 (.stop 0 1281 258 259) (.stop 128 577 18179 9668)),
(.split 16 (.stop 0 2817 5954 3523) (.stop 896 8065 1203778 335555))⟩
set_option maxHeartbeats 1200000 in
theorem ban246 : Removed atlas 179 0 1 := removed (C:=cv246) (by decide +kernel)
def cv247 : Cover := ⟨(.split 7 (.split 11 (.split 36 (.stop 832 8449 6274 94790) (.stop 6656 1 430402 590918)) (.stop 512 1 1859 1093)) (.stop 1600 2241 6018 76547)),
(.split 19 (.stop 192 129 2818 6852) (.stop 896 257 130 69252)),
(.split 8 (.split 3 (.stop 192 641 13698 14979) (.stop 5888 19649 29122 504580)) (.stop 1920 257 2371 60741)),
(.split 5 (.split 37 (.stop 896 2433 136130 9667) (.stop 14720 7553 151618 2217925)) (.stop 576 129 8451 9668)),
(.split 7 (.stop 0 1281 258 259) (.stop 128 577 18179 9668)),
(.split 12 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 6 (.stop 0 577 130 516) (.stop 7040 3457 226115 206660)),
(.split 6 (.stop 0 1537 450 196) (.stop 832 129 19395 3588))⟩
set_option maxHeartbeats 1200000 in
theorem ban247 : Removed atlas 182 2 1 := removed (C:=cv247) (by decide +kernel)
def rules : List (ℕ × ℕ × ℕ) := [(2,0,3),(2,2,3),(3,1,3),(3,2,3),(4,2,3),(5,0,3),(7,0,3),(7,1,3),(8,0,3),(9,2,3),(11,0,3),(11,1,3),(11,2,3),(14,1,3),(15,0,3),(15,2,3),(16,2,3),(19,0,3),(20,0,3),(20,2,3),(21,0,3),(21,1,3),(21,2,3),(23,1,3),(24,0,3),(24,1,3),(25,0,3),(25,1,3),(29,1,3),(29,2,3),(30,1,3),(32,2,3),(34,0,3),(36,1,3),(37,3,3),(38,3,3),(39,0,3),(39,1,3),(40,0,3),(43,3,3),(44,3,3),(45,1,3),(45,2,3),(46,0,3),(46,1,3),(47,3,3),(48,0,3),(48,1,3),(49,0,3),(49,1,3),(49,2,3),(50,0,3),(50,1,3),(51,3,3),(52,3,3),(53,0,3),(54,0,3),(54,1,3),(54,2,3),(55,3,3),(56,1,3),(56,2,3),(57,2,3),(58,3,3),(60,0,3),(60,2,3),(61,3,3),(62,3,3),(63,0,3),(63,1,3),(63,2,3),(64,0,3),(64,2,3),(65,0,3),(65,2,3),(66,3,3),(67,0,3),(67,1,3),(68,0,3),(68,1,3),(68,2,3),(69,3,3),(70,1,3),(71,3,3),(72,3,3),(73,3,3),(74,0,3),(74,2,3),(75,0,3),(75,1,3),(77,3,3),(78,0,3),(78,2,3),(79,0,3),(79,2,3),(80,0,3),(80,2,3),(81,3,3),(82,3,3),(83,0,3),(83,2,3),(84,0,3),(84,2,3),(85,3,3),(86,3,3),(87,0,3),(87,1,3),(87,2,3),(88,3,3),(91,0,3),(91,1,3),(92,3,3),(93,2,3),(95,3,3),(96,3,3),(97,1,3),(98,2,3),(100,0,3),(100,2,3),(101,3,3),(102,0,3),(103,0,3),(103,1,3),(104,3,3),(105,3,3),(106,0,3),(106,1,3),(106,2,3),(107,0,3),(107,1,3),(107,2,3),(108,0,3),(109,3,3),(110,3,3),(111,3,3),(112,3,3),(113,0,3),(113,2,3),(114,0,3),(115,1,3),(115,2,3),(116,3,3),(117,3,3),(119,1,3),(120,3,3),(121,0,3),(122,3,3),(123,3,3),(124,3,3),(125,3,3),(126,0,3),(126,1,3),(126,2,3),(127,0,3),(127,1,3),(127,2,3),(128,3,3),(129,0,3),(129,1,3),(130,0,3),(130,1,3),(131,1,3),(132,1,3),(132,2,3),(133,3,3),(134,0,3),(134,1,3),(135,0,3),(136,3,3),(137,3,3),(138,0,3),(138,2,3),(139,0,3),(139,2,3),(140,0,3),(140,1,3),(140,2,3),(142,0,3),(143,1,3),(143,2,3),(144,3,3),(146,0,3),(146,1,3),(147,1,3),(150,3,3),(151,3,3),(152,1,3),(153,3,3),(154,0,3),(154,1,3),(155,2,3),(156,1,3),(156,2,3),(157,2,3),(158,3,3),(159,3,3),(160,3,3),(161,2,3),(162,2,3),(163,0,3),(163,1,3),(164,0,3),(164,1,3),(165,3,3),(166,3,3),(168,0,3),(168,2,3),(169,1,3),(171,3,3),(172,3,3),(175,1,3),(175,2,3),(177,0,3),(177,1,3),(177,2,3),(178,1,3),(178,2,3),(180,2,3),(181,0,3),(181,1,3),(181,2,3),(182,1,3),(185,1,3),(185,2,3),(186,0,3),(187,0,3),(187,2,3),(188,0,3),(6,1,2),(10,2,0),(14,0,2),(18,0,1),(27,0,2),(32,0,1),(33,2,1),(35,1,0),(42,1,0),(59,2,0),(76,2,0),(84,1,1),(84,1,2),(146,2,1),(146,2,2),(148,0,2),(157,1,2),(167,1,0),(179,0,1),(182,2,1)]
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
  Banned.extend ban81 <|
  Banned.extend ban82 <|
  Banned.extend ban83 <|
  Banned.extend ban84 <|
  Banned.extend ban85 <|
  Banned.extend ban86 <|
  Banned.extend ban87 <|
  Banned.extend ban88 <|
  Banned.extend ban89 <|
  Banned.extend ban90 <|
  Banned.extend ban91 <|
  Banned.extend ban92 <|
  Banned.extend ban93 <|
  Banned.extend ban94 <|
  Banned.extend ban95 <|
  Banned.extend ban96 <|
  Banned.extend ban97 <|
  Banned.extend ban98 <|
  Banned.extend ban99 <|
  Banned.extend ban100 <|
  Banned.extend ban101 <|
  Banned.extend ban102 <|
  Banned.extend ban103 <|
  Banned.extend ban104 <|
  Banned.extend ban105 <|
  Banned.extend ban106 <|
  Banned.extend ban107 <|
  Banned.extend ban108 <|
  Banned.extend ban109 <|
  Banned.extend ban110 <|
  Banned.extend ban111 <|
  Banned.extend ban112 <|
  Banned.extend ban113 <|
  Banned.extend ban114 <|
  Banned.extend ban115 <|
  Banned.extend ban116 <|
  Banned.extend ban117 <|
  Banned.extend ban118 <|
  Banned.extend ban119 <|
  Banned.extend ban120 <|
  Banned.extend ban121 <|
  Banned.extend ban122 <|
  Banned.extend ban123 <|
  Banned.extend ban124 <|
  Banned.extend ban125 <|
  Banned.extend ban126 <|
  Banned.extend ban127 <|
  Banned.extend ban128 <|
  Banned.extend ban129 <|
  Banned.extend ban130 <|
  Banned.extend ban131 <|
  Banned.extend ban132 <|
  Banned.extend ban133 <|
  Banned.extend ban134 <|
  Banned.extend ban135 <|
  Banned.extend ban136 <|
  Banned.extend ban137 <|
  Banned.extend ban138 <|
  Banned.extend ban139 <|
  Banned.extend ban140 <|
  Banned.extend ban141 <|
  Banned.extend ban142 <|
  Banned.extend ban143 <|
  Banned.extend ban144 <|
  Banned.extend ban145 <|
  Banned.extend ban146 <|
  Banned.extend ban147 <|
  Banned.extend ban148 <|
  Banned.extend ban149 <|
  Banned.extend ban150 <|
  Banned.extend ban151 <|
  Banned.extend ban152 <|
  Banned.extend ban153 <|
  Banned.extend ban154 <|
  Banned.extend ban155 <|
  Banned.extend ban156 <|
  Banned.extend ban157 <|
  Banned.extend ban158 <|
  Banned.extend ban159 <|
  Banned.extend ban160 <|
  Banned.extend ban161 <|
  Banned.extend ban162 <|
  Banned.extend ban163 <|
  Banned.extend ban164 <|
  Banned.extend ban165 <|
  Banned.extend ban166 <|
  Banned.extend ban167 <|
  Banned.extend ban168 <|
  Banned.extend ban169 <|
  Banned.extend ban170 <|
  Banned.extend ban171 <|
  Banned.extend ban172 <|
  Banned.extend ban173 <|
  Banned.extend ban174 <|
  Banned.extend ban175 <|
  Banned.extend ban176 <|
  Banned.extend ban177 <|
  Banned.extend ban178 <|
  Banned.extend ban179 <|
  Banned.extend ban180 <|
  Banned.extend ban181 <|
  Banned.extend ban182 <|
  Banned.extend ban183 <|
  Banned.extend ban184 <|
  Banned.extend ban185 <|
  Banned.extend ban186 <|
  Banned.extend ban187 <|
  Banned.extend ban188 <|
  Banned.extend ban189 <|
  Banned.extend ban190 <|
  Banned.extend ban191 <|
  Banned.extend ban192 <|
  Banned.extend ban193 <|
  Banned.extend ban194 <|
  Banned.extend ban195 <|
  Banned.extend ban196 <|
  Banned.extend ban197 <|
  Banned.extend ban198 <|
  Banned.extend ban199 <|
  Banned.extend ban200 <|
  Banned.extend ban201 <|
  Banned.extend ban202 <|
  Banned.extend ban203 <|
  Banned.extend ban204 <|
  Banned.extend ban205 <|
  Banned.extend ban206 <|
  Banned.extend ban207 <|
  Banned.extend ban208 <|
  Banned.extend ban209 <|
  Banned.extend ban210 <|
  Banned.extend ban211 <|
  Banned.extend ban212 <|
  Banned.extend ban213 <|
  Banned.extend ban214 <|
  Banned.extend ban215 <|
  Banned.extend ban216 <|
  Banned.extend ban217 <|
  Banned.extend ban218 <|
  Banned.extend ban219 <|
  Banned.extend ban220 <|
  Banned.extend ban221 <|
  Banned.extend ban222 <|
  Banned.extend ban223 <|
  Banned.extend ban224 <|
  Banned.extend ban225 <|
  Banned.extend ban226 <|
  Banned.extend ban227 <|
  Banned.extend ban228 <|
  Banned.extend ban229 <|
  Banned.extend ban230 <|
  Banned.extend ban231 <|
  Banned.extend ban232 <|
  Banned.extend ban233 <|
  Banned.extend ban234 <|
  Banned.extend ban235 <|
  Banned.extend ban236 <|
  Banned.extend ban237 <|
  Banned.extend ban238 <|
  Banned.extend ban239 <|
  Banned.extend ban240 <|
  Banned.extend ban241 <|
  Banned.extend ban242 <|
  Banned.extend ban243 <|
  Banned.extend ban244 <|
  Banned.extend ban245 <|
  Banned.extend ban246 <|
  Banned.extend ban247 <|
  (fun _ h => False.elim (List.not_mem_nil h))

def mark (q : ℕ) (d : Fin 3) : Mark :=
  match 3*q+d.val with
  | 1 => ⟨2,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 2 => ⟨2,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 5 => ⟨2,⟨20,11,21⟩,⟨-3,-4,5⟩⟩
  | 12 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 17 => ⟨2,⟨-5,-11,-9⟩,⟨-6,1,2⟩⟩
  | 19 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 23 => ⟨2,⟨11,20,21⟩,⟨-4,-3,5⟩⟩
  | 27 => ⟨2,⟨7,13,-3⟩,⟨-6,4,3⟩⟩
  | 30 => ⟨2,⟨-16,-25,9⟩,⟨-6,2,-5⟩⟩
  | 32 => ⟨2,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 36 => ⟨3,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 39 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 41 => ⟨4,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 42 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 46 => ⟨2,⟨-11,-5,-9⟩,⟨-6,4,5⟩⟩
  | 49 => ⟨2,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 51 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 52 => ⟨2,⟨13,7,-3⟩,⟨-4,5,-6⟩⟩
  | 54 => ⟨2,⟨-25,-16,9⟩,⟨1,-5,-6⟩⟩
  | 56 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 61 => ⟨2,⟨20,11,-21⟩,⟨-3,-4,-5⟩⟩
  | 66 => ⟨3,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 71 => ⟨2,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 74 => ⟨2,⟨-5,-11,9⟩,⟨-6,1,-2⟩⟩
  | 79 => ⟨2,⟨11,20,-21⟩,⟨-4,-3,-5⟩⟩
  | 81 => ⟨2,⟨-16,-25,-9⟩,⟨-6,2,5⟩⟩
  | 82 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 84 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 86 => ⟨2,⟨7,13,3⟩,⟨-6,4,-3⟩⟩
  | 90 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 93 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 94 => ⟨4,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 96 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 101 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 103 => ⟨2,⟨-11,-5,9⟩,⟨-6,4,-5⟩⟩
  | 105 => ⟨2,⟨-25,-16,-9⟩,⟨1,-5,6⟩⟩
  | 106 => ⟨2,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 108 => ⟨2,⟨13,7,3⟩,⟨-4,5,6⟩⟩
  | 121 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 122 => ⟨3,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 123 => ⟨4,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 127 => ⟨1,⟨-1,-1,-12⟩,⟨-6,5,0⟩⟩
  | 128 => ⟨2,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 146 => ⟨4,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 152 => ⟨4,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 161 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 178 => ⟨2,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 179 => ⟨1,⟨-1,-1,12⟩,⟨-6,5,0⟩⟩
  | 181 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 212 => ⟨1,⟨5,11,0⟩,⟨-2,1,-6⟩⟩
  | 250 => ⟨2,⟨-28,-13,3⟩,⟨-3,5,-6⟩⟩
  | 267 => ⟨3,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 270 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 272 => ⟨3,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 279 => ⟨3,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 282 => ⟨3,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 283 => ⟨5,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 291 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 294 => ⟨2,⟨-28,-13,-3⟩,⟨-3,5,6⟩⟩
  | 299 => ⟨3,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 311 => ⟨3,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 326 => ⟨2,⟨1,1,15⟩,⟨-5,6,0⟩⟩
  | 340 => ⟨4,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 344 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 364 => ⟨2,⟨1,1,-15⟩,⟨-5,6,0⟩⟩
  | 404 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 406 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 418 => ⟨4,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 423 => ⟨4,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 427 => ⟨3,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 428 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 437 => ⟨2,⟨-1,-31,0⟩,⟨-1,0,-6⟩⟩
  | 441 => ⟨2,⟨-13,-28,3⟩,⟨-3,2,6⟩⟩
  | 444 => ⟨2,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 445 => ⟨1,⟨-7,-4,9⟩,⟨-6,-1,-5⟩⟩
  | 447 => ⟨2,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 464 => ⟨2,⟨-13,-28,-3⟩,⟨-3,2,-6⟩⟩
  | 465 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 472 => ⟨1,⟨-7,-4,-9⟩,⟨-6,-1,5⟩⟩
  | 487 => ⟨1,⟨11,5,0⟩,⟨1,-2,-6⟩⟩
  | 507 => ⟨3,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 510 => ⟨3,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 512 => ⟨5,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 519 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 520 => ⟨3,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 522 => ⟨3,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 525 => ⟨0,⟨1,1,0⟩,⟨-5,6,-6⟩⟩
  | 537 => ⟨2,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 539 => ⟨1,⟨-4,-7,-9⟩,⟨-6,2,1⟩⟩
  | 548 => ⟨1,⟨-4,-7,9⟩,⟨-6,2,-1⟩⟩
  | 549 => ⟨2,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 553 => ⟨3,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 559 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 562 => ⟨3,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 568 => ⟨2,⟨-31,-1,0⟩,⟨0,-1,-6⟩⟩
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
end Fan.Sieve.P19
end PowerEight
