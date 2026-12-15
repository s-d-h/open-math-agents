import Def11Core
namespace PowerEight

namespace Fan.Sieve.P23
def R1 : Mat := ⟨⟨18,14,3⟩,⟨-13,18,-6⟩,⟨6,-3,-22⟩⟩
def R2 : Mat := ⟨⟨18,14,-3⟩,⟨-13,18,6⟩,⟨-6,3,-22⟩⟩
def R3 : Mat := ⟨⟨18,-13,6⟩,⟨14,18,-3⟩,⟨3,-6,-22⟩⟩
def R4 : Mat := ⟨⟨18,-13,-6⟩,⟨14,18,3⟩,⟨-3,6,-22⟩⟩
def R5 : Mat := ⟨⟨14,3,18⟩,⟨-3,-22,6⟩,⟨-18,6,13⟩⟩
def R6 : Mat := ⟨⟨14,3,-18⟩,⟨-3,-22,-6⟩,⟨18,-6,13⟩⟩
def R7 : Mat := ⟨⟨14,-3,18⟩,⟨3,-22,-6⟩,⟨-18,-6,13⟩⟩
def R8 : Mat := ⟨⟨14,-3,-18⟩,⟨3,-22,6⟩,⟨18,6,13⟩⟩
def R9 : Mat := ⟨⟨14,-18,3⟩,⟨-18,-13,6⟩,⟨3,6,22⟩⟩
def R10 : Mat := ⟨⟨14,-18,-3⟩,⟨-18,-13,-6⟩,⟨-3,-6,22⟩⟩
def R11 : Mat := ⟨⟨6,-13,18⟩,⟨-22,-6,3⟩,⟨-3,18,14⟩⟩
def R12 : Mat := ⟨⟨6,-13,-18⟩,⟨-22,-6,-3⟩,⟨3,-18,14⟩⟩
def R13 : Mat := ⟨⟨6,-22,3⟩,⟨-13,-6,-18⟩,⟨-18,-3,14⟩⟩
def R14 : Mat := ⟨⟨6,-22,-3⟩,⟨-13,-6,18⟩,⟨18,3,14⟩⟩
def R15 : Mat := ⟨⟨3,14,18⟩,⟨-22,-3,6⟩,⟨-6,18,-13⟩⟩
def R16 : Mat := ⟨⟨3,14,-18⟩,⟨-22,-3,-6⟩,⟨6,-18,-13⟩⟩
def R17 : Mat := ⟨⟨-3,14,18⟩,⟨-22,3,-6⟩,⟨6,18,-13⟩⟩
def R18 : Mat := ⟨⟨-3,14,-18⟩,⟨-22,3,6⟩,⟨-6,-18,-13⟩⟩
def R19 : Mat := ⟨⟨-6,-13,18⟩,⟨-22,6,-3⟩,⟨3,18,14⟩⟩
def R20 : Mat := ⟨⟨-6,-13,-18⟩,⟨-22,6,3⟩,⟨-3,-18,14⟩⟩
def R21 : Mat := ⟨⟨-6,-22,3⟩,⟨-13,6,18⟩,⟨18,-3,14⟩⟩
def R22 : Mat := ⟨⟨-6,-22,-3⟩,⟨-13,6,-18⟩,⟨-18,3,14⟩⟩
def R23 : Mat := ⟨⟨-13,-18,6⟩,⟨-18,14,3⟩,⟨6,3,22⟩⟩
def R24 : Mat := ⟨⟨-13,-18,-6⟩,⟨-18,14,-3⟩,⟨-6,-3,22⟩⟩
def keys : List Entry := [
⟨⟨-7,9,0⟩,R1,R2,(fun i => if i.val=0 then 100 else if i.val=1 then 27 else 10),(fun i => if i.val=0 then 12 else if i.val=1 then 6 else 9)⟩,
⟨⟨41,-18,-162⟩,R1,R3,(fun i => if i.val=0 then 226 else if i.val=1 then 48 else 16),(fun i => if i.val=0 then 18 else if i.val=1 then 1 else 11)⟩,
⟨⟨-5,18,-54⟩,R1,R4,(fun i => if i.val=0 then 243 else if i.val=1 then 136 else 2),(fun i => if i.val=0 then 20 else if i.val=1 then 2 else 3)⟩,
⟨⟨243,-282,-142⟩,R1,R5,(fun i => if i.val=0 then 250 else if i.val=1 then 137 else 8),(fun i => if i.val=0 then 10 else if i.val=1 then 20 else 19)⟩,
⟨⟨-261,366,-142⟩,R1,R6,(fun i => if i.val=0 then 18 else if i.val=1 then 135 else 5),(fun i => if i.val=0 then 2 else if i.val=1 then 13 else 9)⟩,
⟨⟨261,-282,-250⟩,R1,R7,(fun i => if i.val=0 then 235 else if i.val=1 then 128 else 7),(fun i => if i.val=0 then 5 else if i.val=1 then 12 else 7)⟩,
⟨⟨-243,366,-250⟩,R1,R8,(fun i => if i.val=0 then 205 else if i.val=1 then 87 else 0),(fun i => if i.val=0 then 9 else if i.val=1 then 13 else 10)⟩,
⟨⟨24,-3,-130⟩,R1,R9,(fun i => if i.val=0 then 261 else if i.val=1 then 105 else 22),(fun i => if i.val=0 then 9 else if i.val=1 then 8 else 12)⟩,
⟨⟨3,24,-130⟩,R1,R10,(fun i => if i.val=0 then 193 else if i.val=1 then 123 else 21),(fun i => if i.val=0 then 4 else if i.val=1 then 9 else 3)⟩,
⟨⟨97,-102,-106⟩,R1,R11,(fun i => if i.val=0 then 135 else if i.val=1 then 5 else 18),(fun i => if i.val=0 then 1 else if i.val=1 then 6 else 9)⟩,
⟨⟨-71,114,-106⟩,R1,R12,(fun i => if i.val=0 then 166 else if i.val=1 then 130 else 11),(fun i => if i.val=0 then 9 else if i.val=1 then 5 else 19)⟩,
⟨⟨9,-3,-40⟩,R1,R13,(fun i => if i.val=0 then 81 else if i.val=1 then 131 else 19),(fun i => if i.val=0 then 17 else if i.val=1 then 21 else 20)⟩,
⟨⟨1,3,-20⟩,R1,R14,(fun i => if i.val=0 then 268 else if i.val=1 then 126 else 6),(fun i => if i.val=0 then 2 else if i.val=1 then 16 else 15)⟩,
⟨⟨2,-3,2⟩,R1,R15,(fun i => if i.val=0 then 61 else if i.val=1 then 133 else 12),(fun i => if i.val=0 then 10 else if i.val=1 then 3 else 18)⟩,
⟨⟨-98,111,70⟩,R1,R16,(fun i => if i.val=0 then 151 else if i.val=1 then 138 else 9),(fun i => if i.val=0 then 12 else if i.val=1 then 12 else 12)⟩,
⟨⟨70,-111,98⟩,R1,R17,(fun i => if i.val=0 then 266 else if i.val=1 then 68 else 14),(fun i => if i.val=0 then 7 else if i.val=1 then 2 else 3)⟩,
⟨⟨-14,15,14⟩,R1,R18,(fun i => if i.val=0 then 118 else if i.val=1 then 139 else 17),(fun i => if i.val=0 then 4 else if i.val=1 then 20 else 20)⟩,
⟨⟨97,-114,-50⟩,R1,R19,(fun i => if i.val=0 then 40 else if i.val=1 then 127 else 3),(fun i => if i.val=0 then 20 else if i.val=1 then 19 else 21)⟩,
⟨⟨-71,102,-50⟩,R1,R20,(fun i => if i.val=0 then 180 else if i.val=1 then 132 else 20),(fun i => if i.val=0 then 17 else if i.val=1 then 4 else 1)⟩,
⟨⟨9,-6,-26⟩,R1,R21,(fun i => if i.val=0 then 269 else if i.val=1 then 134 else 4),(fun i => if i.val=0 then 7 else if i.val=1 then 4 else 18)⟩,
⟨⟨2,3,-26⟩,R1,R22,(fun i => if i.val=0 then 256 else if i.val=1 then 129 else 1),(fun i => if i.val=0 then 9 else if i.val=1 then 21 else 14)⟩,
⟨⟨138,-147,-142⟩,R1,R23,(fun i => if i.val=0 then 267 else if i.val=1 then 125 else 15),(fun i => if i.val=0 then 14 else if i.val=1 then 17 else 17)⟩,
⟨⟨-30,69,-142⟩,R1,R24,(fun i => if i.val=0 then 216 else if i.val=1 then 124 else 13),(fun i => if i.val=0 then 4 else if i.val=1 then 11 else 11)⟩,
⟨⟨5,-18,-54⟩,R2,R3,(fun i => if i.val=0 then 94 else if i.val=1 then 23 else 203),(fun i => if i.val=0 then 21 else if i.val=1 then 3 else 3)⟩,
⟨⟨-41,18,-162⟩,R2,R4,(fun i => if i.val=0 then 96 else if i.val=1 then 41 else 73),(fun i => if i.val=0 then 4 else if i.val=1 then 22 else 21)⟩,
⟨⟨261,-366,-142⟩,R2,R5,(fun i => if i.val=0 then 97 else if i.val=1 then 42 else 172),(fun i => if i.val=0 then 15 else if i.val=1 then 12 else 4)⟩,
⟨⟨-243,282,-142⟩,R2,R6,(fun i => if i.val=0 then 3 else if i.val=1 then 40 else 127),(fun i => if i.val=0 then 20 else if i.val=1 then 7 else 17)⟩,
⟨⟨243,-366,-250⟩,R2,R7,(fun i => if i.val=0 then 95 else if i.val=1 then 33 else 158),(fun i => if i.val=0 then 16 else if i.val=1 then 19 else 16)⟩,
⟨⟨-261,282,-250⟩,R2,R8,(fun i => if i.val=0 then 92 else if i.val=1 then 25 else 32),(fun i => if i.val=0 then 10 else if i.val=1 then 1 else 13)⟩,
⟨⟨-3,-24,-130⟩,R2,R9,(fun i => if i.val=0 then 99 else if i.val=1 then 26 else 209),(fun i => if i.val=0 then 16 else if i.val=1 then 15 else 2)⟩,
⟨⟨-24,3,-130⟩,R2,R10,(fun i => if i.val=0 then 91 else if i.val=1 then 28 else 208),(fun i => if i.val=0 then 8 else if i.val=1 then 21 else 12)⟩,
⟨⟨71,-114,-106⟩,R2,R11,(fun i => if i.val=0 then 87 else if i.val=1 then 0 else 205),(fun i => if i.val=0 then 1 else if i.val=1 then 22 else 6)⟩,
⟨⟨-97,102,-106⟩,R2,R12,(fun i => if i.val=0 then 89 else if i.val=1 then 35 else 198),(fun i => if i.val=0 then 18 else if i.val=1 then 18 else 19)⟩,
⟨⟨-1,-3,-20⟩,R2,R13,(fun i => if i.val=0 then 66 else if i.val=1 then 36 else 206),(fun i => if i.val=0 then 16 else if i.val=1 then 12 else 4)⟩,
⟨⟨-9,3,-40⟩,R2,R14,(fun i => if i.val=0 then 103 else if i.val=1 then 31 else 143),(fun i => if i.val=0 then 15 else if i.val=1 then 15 else 3)⟩,
⟨⟨98,-111,70⟩,R2,R15,(fun i => if i.val=0 then 46 else if i.val=1 then 38 else 199),(fun i => if i.val=0 then 2 else if i.val=1 then 3 else 16)⟩,
⟨⟨-2,3,2⟩,R2,R16,(fun i => if i.val=0 then 88 else if i.val=1 then 43 else 185),(fun i => if i.val=0 then 12 else if i.val=1 then 5 else 21)⟩,
⟨⟨14,-15,14⟩,R2,R17,(fun i => if i.val=0 then 101 else if i.val=1 then 24 else 201),(fun i => if i.val=0 then 4 else if i.val=1 then 5 else 5)⟩,
⟨⟨-70,111,98⟩,R2,R18,(fun i => if i.val=0 then 86 else if i.val=1 then 44 else 204),(fun i => if i.val=0 then 7 else if i.val=1 then 10 else 2)⟩,
⟨⟨71,-102,-50⟩,R2,R19,(fun i => if i.val=0 then 25 else if i.val=1 then 32 else 92),(fun i => if i.val=0 then 16 else if i.val=1 then 1 else 22)⟩,
⟨⟨-97,114,-50⟩,R2,R20,(fun i => if i.val=0 then 90 else if i.val=1 then 37 else 207),(fun i => if i.val=0 then 20 else if i.val=1 then 20 else 7)⟩,
⟨⟨-2,-3,-26⟩,R2,R21,(fun i => if i.val=0 then 104 else if i.val=1 then 39 else 110),(fun i => if i.val=0 then 9 else if i.val=1 then 9 else 22)⟩,
⟨⟨-9,6,-26⟩,R2,R22,(fun i => if i.val=0 then 98 else if i.val=1 then 34 else 53),(fun i => if i.val=0 then 2 else if i.val=1 then 20 else 6)⟩,
⟨⟨30,-69,-142⟩,R2,R23,(fun i => if i.val=0 then 102 else if i.val=1 then 30 else 202),(fun i => if i.val=0 then 2 else if i.val=1 then 18 else 20)⟩,
⟨⟨-138,147,-142⟩,R2,R24,(fun i => if i.val=0 then 93 else if i.val=1 then 29 else 200),(fun i => if i.val=0 then 15 else if i.val=1 then 3 else 19)⟩,
⟨⟨13,18,0⟩,R3,R4,(fun i => if i.val=0 then 222 else if i.val=1 then 62 else 79),(fun i => if i.val=0 then 9 else if i.val=1 then 7 else 10)⟩,
⟨⟨-63,-60,59⟩,R3,R5,(fun i => if i.val=0 then 223 else if i.val=1 then 63 else 178),(fun i => if i.val=0 then 16 else if i.val=1 then 8 else 12)⟩,
⟨⟨54,102,59⟩,R3,R6,(fun i => if i.val=0 then 12 else if i.val=1 then 61 else 133),(fun i => if i.val=0 then 2 else if i.val=1 then 19 else 8)⟩,
⟨⟨-27,-30,16⟩,R3,R7,(fun i => if i.val=0 then 221 else if i.val=1 then 54 else 164),(fun i => if i.val=0 then 9 else if i.val=1 then 7 else 1)⟩,
⟨⟨63,102,32⟩,R3,R8,(fun i => if i.val=0 then 199 else if i.val=1 then 46 else 38),(fun i => if i.val=0 then 1 else if i.val=1 then 3 else 16)⟩,
⟨⟨69,30,-142⟩,R3,R9,(fun i => if i.val=0 then 225 else if i.val=1 then 47 else 260),(fun i => if i.val=0 then 4 else if i.val=1 then 7 else 16)⟩,
⟨⟨147,138,-142⟩,R3,R10,(fun i => if i.val=0 then 187 else if i.val=1 then 49 else 259),(fun i => if i.val=0 then 9 else if i.val=1 then 19 else 4)⟩,
⟨⟨-13,-24,-13⟩,R3,R11,(fun i => if i.val=0 then 129 else if i.val=1 then 1 else 256),(fun i => if i.val=0 then 22 else if i.val=1 then 7 else 16)⟩,
⟨⟨26,30,-13⟩,R3,R12,(fun i => if i.val=0 then 160 else if i.val=1 then 56 else 214),(fun i => if i.val=0 then 11 else if i.val=1 then 2 else 12)⟩,
⟨⟨31,-6,-106⟩,R3,R13,(fun i => if i.val=0 then 75 else if i.val=1 then 57 else 257),(fun i => if i.val=0 then 20 else if i.val=1 then 1 else 17)⟩,
⟨⟨57,30,-106⟩,R3,R14,(fun i => if i.val=0 then 229 else if i.val=1 then 52 else 149),(fun i => if i.val=0 then 8 else if i.val=1 then 7 else 14)⟩,
⟨⟨-106,-102,97⟩,R3,R15,(fun i => if i.val=0 then 55 else if i.val=1 then 59 else 224),(fun i => if i.val=0 then 19 else if i.val=1 then 9 else 15)⟩,
⟨⟨50,114,97⟩,R3,R16,(fun i => if i.val=0 then 145 else if i.val=1 then 64 else 191),(fun i => if i.val=0 then 21 else if i.val=1 then 19 else 20)⟩,
⟨⟨-106,-114,71⟩,R3,R17,(fun i => if i.val=0 then 227 else if i.val=1 then 45 else 241),(fun i => if i.val=0 then 16 else if i.val=1 then 6 else 22)⟩,
⟨⟨50,102,71⟩,R3,R18,(fun i => if i.val=0 then 112 else if i.val=1 then 65 else 255),(fun i => if i.val=0 then 15 else if i.val=1 then 7 else 4)⟩,
⟨⟨-13,-30,-26⟩,R3,R19,(fun i => if i.val=0 then 34 else if i.val=1 then 53 else 98),(fun i => if i.val=0 then 10 else if i.val=1 then 3 else 1)⟩,
⟨⟨13,12,-13⟩,R3,R20,(fun i => if i.val=0 then 174 else if i.val=1 then 58 else 258),(fun i => if i.val=0 then 2 else if i.val=1 then 6 else 13)⟩,
⟨⟨31,-30,-158⟩,R3,R21,(fun i => if i.val=0 then 230 else if i.val=1 then 60 else 116),(fun i => if i.val=0 then 14 else if i.val=1 then 18 else 17)⟩,
⟨⟨57,6,-158⟩,R3,R22,(fun i => if i.val=0 then 224 else if i.val=1 then 55 else 59),(fun i => if i.val=0 then 5 else if i.val=1 then 14 else 3)⟩,
⟨⟨30,-186,-493⟩,R3,R23,(fun i => if i.val=0 then 228 else if i.val=1 then 51 else 248),(fun i => if i.val=0 then 5 else if i.val=1 then 2 else 6)⟩,
⟨⟨186,30,-493⟩,R3,R24,(fun i => if i.val=0 then 210 else if i.val=1 then 50 else 233),(fun i => if i.val=0 then 20 else if i.val=1 then 8 else 10)⟩,
⟨⟨-54,-102,59⟩,R4,R5,(fun i => if i.val=0 then 240 else if i.val=1 then 270 else 71),(fun i => if i.val=0 then 14 else if i.val=1 then 5 else 21)⟩,
⟨⟨63,60,59⟩,R4,R6,(fun i => if i.val=0 then 14 else if i.val=1 then 266 else 68),(fun i => if i.val=0 then 16 else if i.val=1 then 22 else 3)⟩,
⟨⟨-63,-102,32⟩,R4,R7,(fun i => if i.val=0 then 231 else if i.val=1 then 217 else 70),(fun i => if i.val=0 then 22 else if i.val=1 then 20 else 15)⟩,
⟨⟨27,30,16⟩,R4,R8,(fun i => if i.val=0 then 201 else if i.val=1 then 101 else 24),(fun i => if i.val=0 then 9 else if i.val=1 then 21 else 9)⟩,
⟨⟨-147,-138,-142⟩,R4,R9,(fun i => if i.val=0 then 242 else if i.val=1 then 119 else 85),(fun i => if i.val=0 then 11 else if i.val=1 then 15 else 16)⟩,
⟨⟨-69,-30,-142⟩,R4,R10,(fun i => if i.val=0 then 189 else if i.val=1 then 152 else 84),(fun i => if i.val=0 then 1 else if i.val=1 then 21 else 4)⟩,
⟨⟨-26,-30,-13⟩,R4,R11,(fun i => if i.val=0 then 131 else if i.val=1 then 19 else 81),(fun i => if i.val=0 then 1 else if i.val=1 then 13 else 3)⟩,
⟨⟨13,24,-13⟩,R4,R12,(fun i => if i.val=0 then 162 else if i.val=1 then 236 else 74),(fun i => if i.val=0 then 3 else if i.val=1 then 4 else 21)⟩,
⟨⟨-57,-30,-106⟩,R4,R13,(fun i => if i.val=0 then 77 else if i.val=1 then 244 else 82),(fun i => if i.val=0 then 15 else if i.val=1 then 2 else 22)⟩,
⟨⟨-31,6,-106⟩,R4,R14,(fun i => if i.val=0 then 246 else if i.val=1 then 194 else 69),(fun i => if i.val=0 then 2 else if i.val=1 then 13 else 21)⟩,
⟨⟨-50,-114,97⟩,R4,R15,(fun i => if i.val=0 then 57 else if i.val=1 then 257 else 75),(fun i => if i.val=0 then 20 else if i.val=1 then 18 else 9)⟩,
⟨⟨106,102,97⟩,R4,R16,(fun i => if i.val=0 then 147 else if i.val=1 then 271 else 72),(fun i => if i.val=0 then 10 else if i.val=1 then 8 else 16)⟩,
⟨⟨-50,-102,71⟩,R4,R17,(fun i => if i.val=0 then 244 else if i.val=1 then 82 else 77),(fun i => if i.val=0 then 17 else if i.val=1 then 3 else 1)⟩,
⟨⟨106,114,71⟩,R4,R18,(fun i => if i.val=0 then 114 else if i.val=1 then 272 else 80),(fun i => if i.val=0 then 3 else if i.val=1 then 9 else 13)⟩,
⟨⟨-13,-12,-13⟩,R4,R19,(fun i => if i.val=0 then 36 else if i.val=1 then 206 else 66),(fun i => if i.val=0 then 17 else if i.val=1 then 21 else 15)⟩,
⟨⟨13,30,-26⟩,R4,R20,(fun i => if i.val=0 then 176 else if i.val=1 then 251 else 83),(fun i => if i.val=0 then 18 else if i.val=1 then 1 else 12)⟩,
⟨⟨-57,-6,-158⟩,R4,R21,(fun i => if i.val=0 then 247 else if i.val=1 then 262 else 67),(fun i => if i.val=0 then 19 else if i.val=1 then 9 else 4)⟩,
⟨⟨-31,30,-158⟩,R4,R22,(fun i => if i.val=0 then 241 else if i.val=1 then 227 else 45),(fun i => if i.val=0 then 15 else if i.val=1 then 13 else 2)⟩,
⟨⟨-186,-30,-493⟩,R4,R23,(fun i => if i.val=0 then 245 else if i.val=1 then 181 else 78),(fun i => if i.val=0 then 11 else if i.val=1 then 9 else 21)⟩,
⟨⟨-30,186,-493⟩,R4,R24,(fun i => if i.val=0 then 212 else if i.val=1 then 167 else 76),(fun i => if i.val=0 then 21 else if i.val=1 then 18 else 15)⟩,
⟨⟨-3,14,0⟩,R5,R6,(fun i => if i.val=0 then 15 else if i.val=1 then 267 else 125),(fun i => if i.val=0 then 2 else if i.val=1 then 3 else 2)⟩,
⟨⟨9,0,-7⟩,R5,R7,(fun i => if i.val=0 then 232 else if i.val=1 then 218 else 156),(fun i => if i.val=0 then 20 else if i.val=1 then 21 else 20)⟩,
⟨⟨0,6,-1⟩,R5,R8,(fun i => if i.val=0 then 202 else if i.val=1 then 102 else 30),(fun i => if i.val=0 then 7 else if i.val=1 then 3 else 4)⟩,
⟨⟨111,70,-98⟩,R5,R9,(fun i => if i.val=0 then 249 else if i.val=1 then 120 else 184),(fun i => if i.val=0 then 10 else if i.val=1 then 15 else 10)⟩,
⟨⟨15,14,-14⟩,R5,R10,(fun i => if i.val=0 then 190 else if i.val=1 then 153 else 183),(fun i => if i.val=0 then 17 else if i.val=1 then 19 else 6)⟩,
⟨⟨36,-18,-25⟩,R5,R11,(fun i => if i.val=0 then 132 else if i.val=1 then 20 else 180),(fun i => if i.val=0 then 10 else if i.val=1 then 14 else 8)⟩,
⟨⟨9,18,-10⟩,R5,R12,(fun i => if i.val=0 then 163 else if i.val=1 then 237 else 173),(fun i => if i.val=0 then 21 else if i.val=1 then 18 else 18)⟩,
⟨⟨405,66,-326⟩,R5,R13,(fun i => if i.val=0 then 78 else if i.val=1 then 245 else 181),(fun i => if i.val=0 then 19 else if i.val=1 then 22 else 18)⟩,
⟨⟨387,150,-326⟩,R5,R14,(fun i => if i.val=0 then 253 else if i.val=1 then 195 else 141),(fun i => if i.val=0 then 12 else if i.val=1 then 20 else 14)⟩,
⟨⟨-18,-18,17⟩,R5,R15,(fun i => if i.val=0 then 58 else if i.val=1 then 258 else 174),(fun i => if i.val=0 then 3 else if i.val=1 then 18 else 1)⟩,
⟨⟨-18,18,11⟩,R5,R16,(fun i => if i.val=0 then 148 else if i.val=1 then 273 else 171),(fun i => if i.val=0 then 10 else if i.val=1 then 16 else 13)⟩,
⟨⟨-198,-306,205⟩,R5,R17,(fun i => if i.val=0 then 251 else if i.val=1 then 83 else 176),(fun i => if i.val=0 then 20 else if i.val=1 then 10 else 15)⟩,
⟨⟨-306,198,205⟩,R5,R18,(fun i => if i.val=0 then 115 else if i.val=1 then 274 else 179),(fun i => if i.val=0 then 20 else if i.val=1 then 7 else 10)⟩,
⟨⟨72,-90,-41⟩,R5,R19,(fun i => if i.val=0 then 37 else if i.val=1 then 207 else 90),(fun i => if i.val=0 then 8 else if i.val=1 then 12 else 8)⟩,
⟨⟨45,36,-41⟩,R5,R20,(fun i => if i.val=0 then 177 else if i.val=1 then 252 else 182),(fun i => if i.val=0 then 9 else if i.val=1 then 11 else 7)⟩,
⟨⟨81,-30,-58⟩,R5,R21,(fun i => if i.val=0 then 254 else if i.val=1 then 263 else 108),(fun i => if i.val=0 then 18 else if i.val=1 then 6 else 19)⟩,
⟨⟨387,-66,-290⟩,R5,R22,(fun i => if i.val=0 then 248 else if i.val=1 then 228 else 51),(fun i => if i.val=0 then 11 else if i.val=1 then 13 else 19)⟩,
⟨⟨114,-106,-71⟩,R5,R23,(fun i => if i.val=0 then 252 else if i.val=1 then 182 else 177),(fun i => if i.val=0 then 7 else if i.val=1 then 17 else 12)⟩,
⟨⟨102,-50,-71⟩,R5,R24,(fun i => if i.val=0 then 213 else if i.val=1 then 168 else 175),(fun i => if i.val=0 then 5 else if i.val=1 then 21 else 2)⟩,
⟨⟨0,-6,-1⟩,R6,R7,(fun i => if i.val=0 then 13 else if i.val=1 then 216 else 124),(fun i => if i.val=0 then 18 else if i.val=1 then 17 else 18)⟩,
⟨⟨-9,0,-7⟩,R6,R8,(fun i => if i.val=0 then 10 else if i.val=1 then 100 else 27),(fun i => if i.val=0 then 9 else if i.val=1 then 12 else 6)⟩,
⟨⟨-15,-14,-14⟩,R6,R9,(fun i => if i.val=0 then 17 else if i.val=1 then 118 else 139),(fun i => if i.val=0 then 20 else if i.val=1 then 4 else 20)⟩,
⟨⟨-111,-70,-98⟩,R6,R10,(fun i => if i.val=0 then 9 else if i.val=1 then 151 else 138),(fun i => if i.val=0 then 12 else if i.val=1 then 12 else 12)⟩,
⟨⟨-9,-18,-10⟩,R6,R11,(fun i => if i.val=0 then 5 else if i.val=1 then 18 else 135),(fun i => if i.val=0 then 17 else if i.val=1 then 14 else 22)⟩,
⟨⟨-36,18,-25⟩,R6,R12,(fun i => if i.val=0 then 7 else if i.val=1 then 235 else 128),(fun i => if i.val=0 then 4 else if i.val=1 then 16 else 20)⟩,
⟨⟨-387,-150,-326⟩,R6,R13,(fun i => if i.val=0 then 2 else if i.val=1 then 243 else 136),(fun i => if i.val=0 then 7 else if i.val=1 then 16 else 20)⟩,
⟨⟨-405,-66,-326⟩,R6,R14,(fun i => if i.val=0 then 21 else if i.val=1 then 193 else 123),(fun i => if i.val=0 then 19 else if i.val=1 then 10 else 11)⟩,
⟨⟨18,-18,11⟩,R6,R15,(fun i => if i.val=0 then 1 else if i.val=1 then 256 else 129),(fun i => if i.val=0 then 8 else if i.val=1 then 15 else 12)⟩,
⟨⟨18,18,17⟩,R6,R16,(fun i => if i.val=0 then 6 else if i.val=1 then 268 else 126),(fun i => if i.val=0 then 2 else if i.val=1 then 11 else 19)⟩,
⟨⟨306,-198,205⟩,R6,R17,(fun i => if i.val=0 then 19 else if i.val=1 then 81 else 131),(fun i => if i.val=0 then 16 else if i.val=1 then 9 else 3)⟩,
⟨⟨198,306,205⟩,R6,R18,(fun i => if i.val=0 then 4 else if i.val=1 then 269 else 134),(fun i => if i.val=0 then 19 else if i.val=1 then 1 else 17)⟩,
⟨⟨-45,-36,-41⟩,R6,R19,(fun i => if i.val=0 then 0 else if i.val=1 then 205 else 87),(fun i => if i.val=0 then 5 else if i.val=1 then 16 else 18)⟩,
⟨⟨-72,90,-41⟩,R6,R20,(fun i => if i.val=0 then 8 else if i.val=1 then 250 else 137),(fun i => if i.val=0 then 2 else if i.val=1 then 18 else 13)⟩,
⟨⟨-387,66,-290⟩,R6,R21,(fun i => if i.val=0 then 22 else if i.val=1 then 261 else 105),(fun i => if i.val=0 then 16 else if i.val=1 then 12 else 3)⟩,
⟨⟨-81,30,-58⟩,R6,R22,(fun i => if i.val=0 then 16 else if i.val=1 then 226 else 48),(fun i => if i.val=0 then 8 else if i.val=1 then 11 else 7)⟩,
⟨⟨-102,50,-71⟩,R6,R23,(fun i => if i.val=0 then 20 else if i.val=1 then 180 else 132),(fun i => if i.val=0 then 1 else if i.val=1 then 17 else 4)⟩,
⟨⟨-114,106,-71⟩,R6,R24,(fun i => if i.val=0 then 11 else if i.val=1 then 166 else 130),(fun i => if i.val=0 then 19 else if i.val=1 then 9 else 5)⟩,
⟨⟨3,14,0⟩,R7,R8,(fun i => if i.val=0 then 200 else if i.val=1 then 93 else 29),(fun i => if i.val=0 then 9 else if i.val=1 then 18 else 22)⟩,
⟨⟨3,2,-2⟩,R7,R9,(fun i => if i.val=0 then 234 else if i.val=1 then 111 else 170),(fun i => if i.val=0 then 10 else if i.val=1 then 22 else 10)⟩,
⟨⟨111,98,-70⟩,R7,R10,(fun i => if i.val=0 then 188 else if i.val=1 then 144 else 169),(fun i => if i.val=0 then 13 else if i.val=1 then 8 else 10)⟩,
⟨⟨45,-36,-41⟩,R7,R11,(fun i => if i.val=0 then 130 else if i.val=1 then 11 else 166),(fun i => if i.val=0 then 2 else if i.val=1 then 3 else 22)⟩,
⟨⟨72,90,-41⟩,R7,R12,(fun i => if i.val=0 then 161 else if i.val=1 then 211 else 159),(fun i => if i.val=0 then 6 else if i.val=1 then 15 else 3)⟩,
⟨⟨387,66,-290⟩,R7,R13,(fun i => if i.val=0 then 76 else if i.val=1 then 212 else 167),(fun i => if i.val=0 then 7 else if i.val=1 then 19 else 13)⟩,
⟨⟨81,30,-58⟩,R7,R14,(fun i => if i.val=0 then 238 else if i.val=1 then 186 else 140),(fun i => if i.val=0 then 5 else if i.val=1 then 6 else 4)⟩,
⟨⟨-306,-198,205⟩,R7,R15,(fun i => if i.val=0 then 56 else if i.val=1 then 214 else 160),(fun i => if i.val=0 then 17 else if i.val=1 then 10 else 13)⟩,
⟨⟨-198,306,205⟩,R7,R16,(fun i => if i.val=0 then 146 else if i.val=1 then 219 else 157),(fun i => if i.val=0 then 20 else if i.val=1 then 16 else 10)⟩,
⟨⟨-18,-18,11⟩,R7,R17,(fun i => if i.val=0 then 236 else if i.val=1 then 74 else 162),(fun i => if i.val=0 then 2 else if i.val=1 then 22 else 13)⟩,
⟨⟨-18,18,17⟩,R7,R18,(fun i => if i.val=0 then 113 else if i.val=1 then 220 else 165),(fun i => if i.val=0 then 17 else if i.val=1 then 10 else 14)⟩,
⟨⟨9,-18,-10⟩,R7,R19,(fun i => if i.val=0 then 35 else if i.val=1 then 198 else 89),(fun i => if i.val=0 then 18 else if i.val=1 then 19 else 18)⟩,
⟨⟨36,18,-25⟩,R7,R20,(fun i => if i.val=0 then 175 else if i.val=1 then 213 else 168),(fun i => if i.val=0 then 18 else if i.val=1 then 22 else 5)⟩,
⟨⟨387,-150,-326⟩,R7,R21,(fun i => if i.val=0 then 239 else if i.val=1 then 215 else 107),(fun i => if i.val=0 then 7 else if i.val=1 then 12 else 15)⟩,
⟨⟨405,-66,-326⟩,R7,R22,(fun i => if i.val=0 then 233 else if i.val=1 then 210 else 50),(fun i => if i.val=0 then 3 else if i.val=1 then 6 else 7)⟩,
⟨⟨102,-106,-97⟩,R7,R23,(fun i => if i.val=0 then 237 else if i.val=1 then 173 else 163),(fun i => if i.val=0 then 5 else if i.val=1 then 5 else 2)⟩,
⟨⟨114,-50,-97⟩,R7,R24,(fun i => if i.val=0 then 211 else if i.val=1 then 159 else 161),(fun i => if i.val=0 then 20 else if i.val=1 then 4 else 8)⟩,
⟨⟨-111,-98,-70⟩,R8,R9,(fun i => if i.val=0 then 204 else if i.val=1 then 86 else 44),(fun i => if i.val=0 then 2 else if i.val=1 then 7 else 10)⟩,
⟨⟨-3,-2,-2⟩,R8,R10,(fun i => if i.val=0 then 185 else if i.val=1 then 88 else 43),(fun i => if i.val=0 then 21 else if i.val=1 then 12 else 5)⟩,
⟨⟨-72,-90,-41⟩,R8,R11,(fun i => if i.val=0 then 127 else if i.val=1 then 3 else 40),(fun i => if i.val=0 then 20 else if i.val=1 then 10 else 15)⟩,
⟨⟨-45,36,-41⟩,R8,R12,(fun i => if i.val=0 then 158 else if i.val=1 then 95 else 33),(fun i => if i.val=0 then 15 else if i.val=1 then 15 else 2)⟩,
⟨⟨-81,-30,-58⟩,R8,R13,(fun i => if i.val=0 then 73 else if i.val=1 then 96 else 41),(fun i => if i.val=0 then 14 else if i.val=1 then 18 else 7)⟩,
⟨⟨-387,-66,-290⟩,R8,R14,(fun i => if i.val=0 then 208 else if i.val=1 then 91 else 28),(fun i => if i.val=0 then 7 else if i.val=1 then 20 else 18)⟩,
⟨⟨198,-306,205⟩,R8,R15,(fun i => if i.val=0 then 53 else if i.val=1 then 98 else 34),(fun i => if i.val=0 then 9 else if i.val=1 then 3 else 7)⟩,
⟨⟨306,198,205⟩,R8,R16,(fun i => if i.val=0 then 143 else if i.val=1 then 103 else 31),(fun i => if i.val=0 then 16 else if i.val=1 then 11 else 11)⟩,
⟨⟨18,-18,17⟩,R8,R17,(fun i => if i.val=0 then 206 else if i.val=1 then 66 else 36),(fun i => if i.val=0 then 1 else if i.val=1 then 4 else 3)⟩,
⟨⟨18,18,11⟩,R8,R18,(fun i => if i.val=0 then 110 else if i.val=1 then 104 else 39),(fun i => if i.val=0 then 17 else if i.val=1 then 8 else 8)⟩,
⟨⟨-36,-18,-25⟩,R8,R19,(fun i => if i.val=0 then 32 else if i.val=1 then 92 else 25),(fun i => if i.val=0 then 9 else if i.val=1 then 14 else 6)⟩,
⟨⟨-9,18,-10⟩,R8,R20,(fun i => if i.val=0 then 172 else if i.val=1 then 97 else 42),(fun i => if i.val=0 then 18 else if i.val=1 then 10 else 8)⟩,
⟨⟨-405,66,-326⟩,R8,R21,(fun i => if i.val=0 then 209 else if i.val=1 then 99 else 26),(fun i => if i.val=0 then 18 else if i.val=1 then 6 else 20)⟩,
⟨⟨-387,150,-326⟩,R8,R22,(fun i => if i.val=0 then 203 else if i.val=1 then 94 else 23),(fun i => if i.val=0 then 16 else if i.val=1 then 20 else 16)⟩,
⟨⟨-114,50,-97⟩,R8,R23,(fun i => if i.val=0 then 207 else if i.val=1 then 90 else 37),(fun i => if i.val=0 then 7 else if i.val=1 then 20 else 20)⟩,
⟨⟨-102,106,-97⟩,R8,R24,(fun i => if i.val=0 then 198 else if i.val=1 then 89 else 35),(fun i => if i.val=0 then 19 else if i.val=1 then 18 else 18)⟩,
⟨⟨9,7,0⟩,R9,R10,(fun i => if i.val=0 then 192 else if i.val=1 then 106 else 275),(fun i => if i.val=0 then 5 else if i.val=1 then 3 else 5)⟩,
⟨⟨-285,-234,-74⟩,R9,R11,(fun i => if i.val=0 then 134 else if i.val=1 then 4 else 269),(fun i => if i.val=0 then 12 else if i.val=1 then 8 else 21)⟩,
⟨⟨363,270,-74⟩,R9,R12,(fun i => if i.val=0 then 165 else if i.val=1 then 113 else 220),(fun i => if i.val=0 then 9 else if i.val=1 then 6 else 13)⟩,
⟨⟨3,-6,-50⟩,R9,R13,(fun i => if i.val=0 then 80 else if i.val=1 then 114 else 272),(fun i => if i.val=0 then 16 else if i.val=1 then 9 else 4)⟩,
⟨⟨6,3,-10⟩,R9,R14,(fun i => if i.val=0 then 264 else if i.val=1 then 109 else 155),(fun i => if i.val=0 then 2 else if i.val=1 then 12 else 11)⟩,
⟨⟨-366,-243,250⟩,R9,R15,(fun i => if i.val=0 then 60 else if i.val=1 then 116 else 230),(fun i => if i.val=0 then 12 else if i.val=1 then 19 else 17)⟩,
⟨⟨282,261,250⟩,R9,R16,(fun i => if i.val=0 then 150 else if i.val=1 then 121 else 197),(fun i => if i.val=0 then 12 else if i.val=1 then 16 else 5)⟩,
⟨⟨-366,-261,142⟩,R9,R17,(fun i => if i.val=0 then 262 else if i.val=1 then 67 else 247),(fun i => if i.val=0 then 6 else if i.val=1 then 18 else 5)⟩,
⟨⟨282,243,142⟩,R9,R18,(fun i => if i.val=0 then 117 else if i.val=1 then 122 else 265),(fun i => if i.val=0 then 1 else if i.val=1 then 18 else 20)⟩,
⟨⟨-57,-54,-58⟩,R9,R19,(fun i => if i.val=0 then 39 else if i.val=1 then 110 else 104),(fun i => if i.val=0 then 10 else if i.val=1 then 4 else 10)⟩,
⟨⟨363,234,-290⟩,R9,R20,(fun i => if i.val=0 then 179 else if i.val=1 then 115 else 274),(fun i => if i.val=0 then 20 else if i.val=1 then 17 else 14)⟩,
⟨⟨3,-15,-104⟩,R9,R21,(fun i => if i.val=0 then 265 else if i.val=1 then 117 else 122),(fun i => if i.val=0 then 6 else if i.val=1 then 21 else 10)⟩,
⟨⟨15,3,-52⟩,R9,R22,(fun i => if i.val=0 then 255 else if i.val=1 then 112 else 65),(fun i => if i.val=0 then 17 else if i.val=1 then 12 else 1)⟩,
⟨⟨-18,-41,-162⟩,R9,R23,(fun i => if i.val=0 then 263 else if i.val=1 then 108 else 254),(fun i => if i.val=0 then 9 else if i.val=1 then 17 else 4)⟩,
⟨⟨18,5,-54⟩,R9,R24,(fun i => if i.val=0 then 215 else if i.val=1 then 107 else 239),(fun i => if i.val=0 then 15 else if i.val=1 then 13 else 3)⟩,
⟨⟨-363,-270,-74⟩,R10,R11,(fun i => if i.val=0 then 126 else if i.val=1 then 6 else 268),(fun i => if i.val=0 then 19 else if i.val=1 then 2 else 11)⟩,
⟨⟨285,234,-74⟩,R10,R12,(fun i => if i.val=0 then 157 else if i.val=1 then 146 else 219),(fun i => if i.val=0 then 20 else if i.val=1 then 17 else 9)⟩,
⟨⟨-6,-3,-10⟩,R10,R13,(fun i => if i.val=0 then 72 else if i.val=1 then 147 else 271),(fun i => if i.val=0 then 5 else if i.val=1 then 6 else 14)⟩,
⟨⟨-3,6,-50⟩,R10,R14,(fun i => if i.val=0 then 196 else if i.val=1 then 142 else 154),(fun i => if i.val=0 then 14 else if i.val=1 then 3 else 8)⟩,
⟨⟨-282,-261,250⟩,R10,R15,(fun i => if i.val=0 then 52 else if i.val=1 then 149 else 229),(fun i => if i.val=0 then 3 else if i.val=1 then 6 else 10)⟩,
⟨⟨366,243,250⟩,R10,R16,(fun i => if i.val=0 then 142 else if i.val=1 then 154 else 196),(fun i => if i.val=0 then 13 else if i.val=1 then 4 else 7)⟩,
⟨⟨-282,-243,142⟩,R10,R17,(fun i => if i.val=0 then 194 else if i.val=1 then 69 else 246),(fun i => if i.val=0 then 22 else if i.val=1 then 9 else 14)⟩,
⟨⟨366,261,142⟩,R10,R18,(fun i => if i.val=0 then 109 else if i.val=1 then 155 else 264),(fun i => if i.val=0 then 7 else if i.val=1 then 16 else 5)⟩,
⟨⟨-363,-234,-290⟩,R10,R19,(fun i => if i.val=0 then 31 else if i.val=1 then 143 else 103),(fun i => if i.val=0 then 1 else if i.val=1 then 14 else 1)⟩,
⟨⟨57,54,-58⟩,R10,R20,(fun i => if i.val=0 then 171 else if i.val=1 then 148 else 273),(fun i => if i.val=0 then 1 else if i.val=1 then 22 else 3)⟩,
⟨⟨-15,-3,-52⟩,R10,R21,(fun i => if i.val=0 then 197 else if i.val=1 then 150 else 121),(fun i => if i.val=0 then 18 else if i.val=1 then 11 else 7)⟩,
⟨⟨-3,15,-104⟩,R10,R22,(fun i => if i.val=0 then 191 else if i.val=1 then 145 else 64),(fun i => if i.val=0 then 9 else if i.val=1 then 6 else 12)⟩,
⟨⟨-18,-5,-54⟩,R10,R23,(fun i => if i.val=0 then 195 else if i.val=1 then 141 else 253),(fun i => if i.val=0 then 21 else if i.val=1 then 17 else 8)⟩,
⟨⟨18,41,-162⟩,R10,R24,(fun i => if i.val=0 then 186 else if i.val=1 then 140 else 238),(fun i => if i.val=0 then 14 else if i.val=1 then 17 else 4)⟩,
⟨⟨13,6,0⟩,R11,R12,(fun i => if i.val=0 then 124 else if i.val=1 then 13 else 216),(fun i => if i.val=0 then 16 else if i.val=1 then 16 else 10)⟩,
⟨⟨119,30,-18⟩,R11,R13,(fun i => if i.val=0 then 68 else if i.val=1 then 14 else 266),(fun i => if i.val=0 then 9 else if i.val=1 then 2 else 20)⟩,
⟨⟨145,42,-18⟩,R11,R14,(fun i => if i.val=0 then 138 else if i.val=1 then 9 else 151),(fun i => if i.val=0 then 15 else if i.val=1 then 15 else 15)⟩,
⟨⟨-162,-18,41⟩,R11,R15,(fun i => if i.val=0 then 48 else if i.val=1 then 16 else 226),(fun i => if i.val=0 then 1 else if i.val=1 then 11 else 18)⟩,
⟨⟨-6,54,41⟩,R11,R16,(fun i => if i.val=0 then 123 else if i.val=1 then 21 else 193),(fun i => if i.val=0 then 22 else if i.val=1 then 15 else 20)⟩,
⟨⟨-54,-18,5⟩,R11,R17,(fun i => if i.val=0 then 136 else if i.val=1 then 2 else 243),(fun i => if i.val=0 then 2 else if i.val=1 then 3 else 20)⟩,
⟨⟨-2,6,5⟩,R11,R18,(fun i => if i.val=0 then 105 else if i.val=1 then 22 else 261),(fun i => if i.val=0 then 21 else if i.val=1 then 20 else 15)⟩,
⟨⟨0,-18,-13⟩,R11,R19,(fun i => if i.val=0 then 27 else if i.val=1 then 10 else 100),(fun i => if i.val=0 then 1 else if i.val=1 then 13 else 2)⟩,
⟨⟨3,0,-1⟩,R11,R20,(fun i => if i.val=0 then 125 else if i.val=1 then 15 else 267),(fun i => if i.val=0 then 16 else if i.val=1 then 16 else 1)⟩,
⟨⟨17,-6,-10⟩,R11,R21,(fun i => if i.val=0 then 139 else if i.val=1 then 17 else 118),(fun i => if i.val=0 then 21 else if i.val=1 then 21 else 18)⟩,
⟨⟨29,-6,-14⟩,R11,R22,(fun i => if i.val=0 then 133 else if i.val=1 then 12 else 61),(fun i => if i.val=0 then 9 else if i.val=1 then 8 else 7)⟩,
⟨⟨246,-270,-277⟩,R11,R23,(fun i => if i.val=0 then 137 else if i.val=1 then 8 else 250),(fun i => if i.val=0 then 12 else if i.val=1 then 16 else 6)⟩,
⟨⟨402,-198,-277⟩,R11,R24,(fun i => if i.val=0 then 128 else if i.val=1 then 7 else 235),(fun i => if i.val=0 then 21 else if i.val=1 then 18 else 3)⟩,
⟨⟨-145,-42,-18⟩,R12,R13,(fun i => if i.val=0 then 70 else if i.val=1 then 231 else 217),(fun i => if i.val=0 then 1 else if i.val=1 then 3 else 9)⟩,
⟨⟨-119,-30,-18⟩,R12,R14,(fun i => if i.val=0 then 169 else if i.val=1 then 188 else 144),(fun i => if i.val=0 then 22 else if i.val=1 then 1 else 13)⟩,
⟨⟨6,-54,41⟩,R12,R15,(fun i => if i.val=0 then 50 else if i.val=1 then 233 else 210),(fun i => if i.val=0 then 9 else if i.val=1 then 17 else 11)⟩,
⟨⟨162,18,41⟩,R12,R16,(fun i => if i.val=0 then 140 else if i.val=1 then 238 else 186),(fun i => if i.val=0 then 6 else if i.val=1 then 19 else 9)⟩,
⟨⟨2,-6,5⟩,R12,R17,(fun i => if i.val=0 then 167 else if i.val=1 then 76 else 212),(fun i => if i.val=0 then 1 else if i.val=1 then 20 else 5)⟩,
⟨⟨54,18,5⟩,R12,R18,(fun i => if i.val=0 then 107 else if i.val=1 then 239 else 215),(fun i => if i.val=0 then 10 else if i.val=1 then 20 else 8)⟩,
⟨⟨-3,0,-1⟩,R12,R19,(fun i => if i.val=0 then 29 else if i.val=1 then 200 else 93),(fun i => if i.val=0 then 8 else if i.val=1 then 20 else 17)⟩,
⟨⟨0,18,-13⟩,R12,R20,(fun i => if i.val=0 then 156 else if i.val=1 then 232 else 218),(fun i => if i.val=0 then 12 else if i.val=1 then 12 else 8)⟩,
⟨⟨-29,6,-14⟩,R12,R21,(fun i => if i.val=0 then 170 else if i.val=1 then 234 else 111),(fun i => if i.val=0 then 7 else if i.val=1 then 7 else 20)⟩,
⟨⟨-17,6,-10⟩,R12,R22,(fun i => if i.val=0 then 164 else if i.val=1 then 221 else 54),(fun i => if i.val=0 then 14 else if i.val=1 then 11 else 6)⟩,
⟨⟨-402,198,-277⟩,R12,R23,(fun i => if i.val=0 then 168 else if i.val=1 then 175 else 213),(fun i => if i.val=0 then 12 else if i.val=1 then 11 else 16)⟩,
⟨⟨-246,270,-277⟩,R12,R24,(fun i => if i.val=0 then 159 else if i.val=1 then 161 else 211),(fun i => if i.val=0 then 22 else if i.val=1 then 21 else 18)⟩,
⟨⟨11,3,0⟩,R13,R14,(fun i => if i.val=0 then 84 else if i.val=1 then 189 else 152),(fun i => if i.val=0 then 3 else if i.val=1 then 18 else 10)⟩,
⟨⟨-146,-33,50⟩,R13,R15,(fun i => if i.val=0 then 45 else if i.val=1 then 241 else 227),(fun i => if i.val=0 then 22 else if i.val=1 then 4 else 5)⟩,
⟨⟨118,39,50⟩,R13,R16,(fun i => if i.val=0 then 69 else if i.val=1 then 246 else 194),(fun i => if i.val=0 then 1 else if i.val=1 then 22 else 5)⟩,
⟨⟨-146,-39,6⟩,R13,R17,(fun i => if i.val=0 then 82 else if i.val=1 then 77 else 244),(fun i => if i.val=0 then 11 else if i.val=1 then 19 else 1)⟩,
⟨⟨118,33,6⟩,R13,R18,(fun i => if i.val=0 then 67 else if i.val=1 then 247 else 262),(fun i => if i.val=0 then 2 else if i.val=1 then 21 else 16)⟩,
⟨⟨-17,-6,-10⟩,R13,R19,(fun i => if i.val=0 then 24 else if i.val=1 then 201 else 101),(fun i => if i.val=0 then 12 else if i.val=1 then 12 else 5)⟩,
⟨⟨29,6,-14⟩,R13,R20,(fun i => if i.val=0 then 71 else if i.val=1 then 240 else 270),(fun i => if i.val=0 then 8 else if i.val=1 then 13 else 3)⟩,
⟨⟨0,-3,-22⟩,R13,R21,(fun i => if i.val=0 then 85 else if i.val=1 then 242 else 119),(fun i => if i.val=0 then 11 else if i.val=1 then 9 else 6)⟩,
⟨⟨1,0,-2⟩,R13,R22,(fun i => if i.val=0 then 79 else if i.val=1 then 222 else 62),(fun i => if i.val=0 then 2 else if i.val=1 then 11 else 6)⟩,
⟨⟨-78,-75,-394⟩,R13,R23,(fun i => if i.val=0 then 83 else if i.val=1 then 176 else 251),(fun i => if i.val=0 then 22 else if i.val=1 then 10 else 21)⟩,
⟨⟨186,-3,-394⟩,R13,R24,(fun i => if i.val=0 then 74 else if i.val=1 then 162 else 236),(fun i => if i.val=0 then 4 else if i.val=1 then 17 else 15)⟩,
⟨⟨-118,-39,50⟩,R14,R15,(fun i => if i.val=0 then 64 else if i.val=1 then 191 else 145),(fun i => if i.val=0 then 7 else if i.val=1 then 11 else 15)⟩,
⟨⟨146,33,50⟩,R14,R16,(fun i => if i.val=0 then 154 else if i.val=1 then 196 else 142),(fun i => if i.val=0 then 20 else if i.val=1 then 12 else 19)⟩,
⟨⟨-118,-33,6⟩,R14,R17,(fun i => if i.val=0 then 271 else if i.val=1 then 72 else 147),(fun i => if i.val=0 then 9 else if i.val=1 then 18 else 17)⟩,
⟨⟨146,39,6⟩,R14,R18,(fun i => if i.val=0 then 121 else if i.val=1 then 197 else 150),(fun i => if i.val=0 then 11 else if i.val=1 then 2 else 14)⟩,
⟨⟨-29,-6,-14⟩,R14,R19,(fun i => if i.val=0 then 43 else if i.val=1 then 185 else 88),(fun i => if i.val=0 then 8 else if i.val=1 then 6 else 10)⟩,
⟨⟨17,6,-10⟩,R14,R20,(fun i => if i.val=0 then 183 else if i.val=1 then 190 else 153),(fun i => if i.val=0 then 19 else if i.val=1 then 4 else 18)⟩,
⟨⟨-1,0,-2⟩,R14,R21,(fun i => if i.val=0 then 275 else if i.val=1 then 192 else 106),(fun i => if i.val=0 then 4 else if i.val=1 then 4 else 7)⟩,
⟨⟨0,3,-22⟩,R14,R22,(fun i => if i.val=0 then 259 else if i.val=1 then 187 else 49),(fun i => if i.val=0 then 3 else if i.val=1 then 1 else 20)⟩,
⟨⟨-186,3,-394⟩,R14,R23,(fun i => if i.val=0 then 273 else if i.val=1 then 171 else 148),(fun i => if i.val=0 then 18 else if i.val=1 then 6 else 17)⟩,
⟨⟨78,75,-394⟩,R14,R24,(fun i => if i.val=0 then 219 else if i.val=1 then 157 else 146),(fun i => if i.val=0 then 20 else if i.val=1 then 1 else 2)⟩,
⟨⟨-14,3,0⟩,R15,R16,(fun i => if i.val=0 then 49 else if i.val=1 then 259 else 187),(fun i => if i.val=0 then 9 else if i.val=1 then 14 else 20)⟩,
⟨⟨0,-9,7⟩,R15,R17,(fun i => if i.val=0 then 62 else if i.val=1 then 79 else 222),(fun i => if i.val=0 then 19 else if i.val=1 then 14 else 8)⟩,
⟨⟨-6,0,1⟩,R15,R18,(fun i => if i.val=0 then 47 else if i.val=1 then 260 else 225),(fun i => if i.val=0 then 22 else if i.val=1 then 1 else 6)⟩,
⟨⟨54,-18,5⟩,R15,R19,(fun i => if i.val=0 then 23 else if i.val=1 then 203 else 94),(fun i => if i.val=0 then 20 else if i.val=1 then 20 else 2)⟩,
⟨⟨-2,-6,5⟩,R15,R20,(fun i => if i.val=0 then 51 else if i.val=1 then 248 else 228),(fun i => if i.val=0 then 5 else if i.val=1 then 15 else 1)⟩,
⟨⟨146,-39,6⟩,R15,R21,(fun i => if i.val=0 then 65 else if i.val=1 then 255 else 112),(fun i => if i.val=0 then 5 else if i.val=1 then 16 else 14)⟩,
⟨⟨118,-33,6⟩,R15,R22,(fun i => if i.val=0 then 59 else if i.val=1 then 224 else 55),(fun i => if i.val=0 then 10 else if i.val=1 then 9 else 16)⟩,
⟨⟨102,-63,32⟩,R15,R23,(fun i => if i.val=0 then 63 else if i.val=1 then 178 else 223),(fun i => if i.val=0 then 15 else if i.val=1 then 11 else 7)⟩,
⟨⟨30,-27,16⟩,R15,R24,(fun i => if i.val=0 then 54 else if i.val=1 then 164 else 221),(fun i => if i.val=0 then 16 else if i.val=1 then 22 else 14)⟩,
⟨⟨6,0,1⟩,R16,R17,(fun i => if i.val=0 then 152 else if i.val=1 then 84 else 189),(fun i => if i.val=0 then 3 else if i.val=1 then 17 else 10)⟩,
⟨⟨0,9,7⟩,R16,R18,(fun i => if i.val=0 then 106 else if i.val=1 then 275 else 192),(fun i => if i.val=0 then 20 else if i.val=1 then 18 else 18)⟩,
⟨⟨2,6,5⟩,R16,R19,(fun i => if i.val=0 then 28 else if i.val=1 then 208 else 91),(fun i => if i.val=0 then 11 else if i.val=1 then 3 else 2)⟩,
⟨⟨-54,18,5⟩,R16,R20,(fun i => if i.val=0 then 141 else if i.val=1 then 253 else 195),(fun i => if i.val=0 then 17 else if i.val=1 then 8 else 21)⟩,
⟨⟨-118,33,6⟩,R16,R21,(fun i => if i.val=0 then 155 else if i.val=1 then 264 else 109),(fun i => if i.val=0 then 11 else if i.val=1 then 2 else 12)⟩,
⟨⟨-146,39,6⟩,R16,R22,(fun i => if i.val=0 then 149 else if i.val=1 then 229 else 52),(fun i => if i.val=0 then 16 else if i.val=1 then 19 else 8)⟩,
⟨⟨-30,27,16⟩,R16,R23,(fun i => if i.val=0 then 153 else if i.val=1 then 183 else 190),(fun i => if i.val=0 then 21 else if i.val=1 then 3 else 20)⟩,
⟨⟨-102,63,32⟩,R16,R24,(fun i => if i.val=0 then 144 else if i.val=1 then 169 else 188),(fun i => if i.val=0 then 11 else if i.val=1 then 8 else 15)⟩,
⟨⟨-14,-3,0⟩,R17,R18,(fun i => if i.val=0 then 119 else if i.val=1 then 85 else 242),(fun i => if i.val=0 then 18 else if i.val=1 then 10 else 4)⟩,
⟨⟨162,-18,41⟩,R17,R19,(fun i => if i.val=0 then 41 else if i.val=1 then 73 else 96),(fun i => if i.val=0 then 1 else if i.val=1 then 2 else 19)⟩,
⟨⟨-6,-54,41⟩,R17,R20,(fun i => if i.val=0 then 181 else if i.val=1 then 78 else 245),(fun i => if i.val=0 then 10 else if i.val=1 then 8 else 2)⟩,
⟨⟨146,-33,50⟩,R17,R21,(fun i => if i.val=0 then 272 else if i.val=1 then 80 else 114),(fun i => if i.val=0 then 13 else if i.val=1 then 6 else 12)⟩,
⟨⟨118,-39,50⟩,R17,R22,(fun i => if i.val=0 then 257 else if i.val=1 then 75 else 57),(fun i => if i.val=0 then 20 else if i.val=1 then 10 else 12)⟩,
⟨⟨102,-54,59⟩,R17,R23,(fun i => if i.val=0 then 270 else if i.val=1 then 71 else 240),(fun i => if i.val=0 then 18 else if i.val=1 then 2 else 9)⟩,
⟨⟨60,-63,59⟩,R17,R24,(fun i => if i.val=0 then 217 else if i.val=1 then 70 else 231),(fun i => if i.val=0 then 3 else if i.val=1 then 8 else 1)⟩,
⟨⟨6,54,41⟩,R18,R19,(fun i => if i.val=0 then 26 else if i.val=1 then 209 else 99),(fun i => if i.val=0 then 17 else if i.val=1 then 13 else 12)⟩,
⟨⟨-162,18,41⟩,R18,R20,(fun i => if i.val=0 then 108 else if i.val=1 then 254 else 263),(fun i => if i.val=0 then 17 else if i.val=1 then 4 else 9)⟩,
⟨⟨-118,39,50⟩,R18,R21,(fun i => if i.val=0 then 122 else if i.val=1 then 265 else 117),(fun i => if i.val=0 then 21 else if i.val=1 then 8 else 5)⟩,
⟨⟨-146,33,50⟩,R18,R22,(fun i => if i.val=0 then 116 else if i.val=1 then 230 else 60),(fun i => if i.val=0 then 20 else if i.val=1 then 7 else 9)⟩,
⟨⟨-60,63,59⟩,R18,R23,(fun i => if i.val=0 then 120 else if i.val=1 then 184 else 249),(fun i => if i.val=0 then 12 else if i.val=1 then 8 else 8)⟩,
⟨⟨-102,54,59⟩,R18,R24,(fun i => if i.val=0 then 111 else if i.val=1 then 170 else 234),(fun i => if i.val=0 then 18 else if i.val=1 then 4 else 4)⟩,
⟨⟨13,-6,0⟩,R19,R20,(fun i => if i.val=0 then 30 else if i.val=1 then 202 else 102),(fun i => if i.val=0 then 22 else if i.val=1 then 4 else 5)⟩,
⟨⟨119,-30,18⟩,R19,R21,(fun i => if i.val=0 then 44 else if i.val=1 then 204 else 86),(fun i => if i.val=0 then 22 else if i.val=1 then 9 else 20)⟩,
⟨⟨145,-42,18⟩,R19,R22,(fun i => if i.val=0 then 38 else if i.val=1 then 199 else 46),(fun i => if i.val=0 then 21 else if i.val=1 then 20 else 14)⟩,
⟨⟨246,-198,-61⟩,R19,R23,(fun i => if i.val=0 then 42 else if i.val=1 then 172 else 97),(fun i => if i.val=0 then 21 else if i.val=1 then 7 else 9)⟩,
⟨⟨402,-270,-61⟩,R19,R24,(fun i => if i.val=0 then 33 else if i.val=1 then 158 else 95),(fun i => if i.val=0 then 16 else if i.val=1 then 5 else 5)⟩,
⟨⟨-145,42,18⟩,R20,R21,(fun i => if i.val=0 then 184 else if i.val=1 then 249 else 120),(fun i => if i.val=0 then 1 else if i.val=1 then 1 else 13)⟩,
⟨⟨-119,30,18⟩,R20,R22,(fun i => if i.val=0 then 178 else if i.val=1 then 223 else 63),(fun i => if i.val=0 then 13 else if i.val=1 then 2 else 1)⟩,
⟨⟨-402,270,-61⟩,R20,R23,(fun i => if i.val=0 then 182 else if i.val=1 then 177 else 252),(fun i => if i.val=0 then 13 else if i.val=1 then 20 else 4)⟩,
⟨⟨-246,198,-61⟩,R20,R24,(fun i => if i.val=0 then 173 else if i.val=1 then 163 else 237),(fun i => if i.val=0 then 16 else if i.val=1 then 11 else 16)⟩,
⟨⟨11,-3,0⟩,R21,R22,(fun i => if i.val=0 then 260 else if i.val=1 then 225 else 47),(fun i => if i.val=0 then 11 else if i.val=1 then 20 else 12)⟩,
⟨⟨-78,-3,-178⟩,R21,R23,(fun i => if i.val=0 then 274 else if i.val=1 then 179 else 115),(fun i => if i.val=0 then 20 else if i.val=1 then 22 else 21)⟩,
⟨⟨186,-75,-178⟩,R21,R24,(fun i => if i.val=0 then 220 else if i.val=1 then 165 else 113),(fun i => if i.val=0 then 12 else if i.val=1 then 3 else 2)⟩,
⟨⟨-186,75,-178⟩,R22,R23,(fun i => if i.val=0 then 258 else if i.val=1 then 174 else 58),(fun i => if i.val=0 then 6 else if i.val=1 then 8 else 1)⟩,
⟨⟨78,3,-178⟩,R22,R24,(fun i => if i.val=0 then 214 else if i.val=1 then 160 else 56),(fun i => if i.val=0 then 1 else if i.val=1 then 22 else 4)⟩,
⟨⟨18,-13,0⟩,R23,R24,(fun i => if i.val=0 then 218 else if i.val=1 then 156 else 232),(fun i => if i.val=0 then 15 else if i.val=1 then 11 else 11)⟩]
def atlas : Atlas := ⟨23,276,fun q => keys.getD q ⟨⟨-7,9,0⟩,R1,R2,(fun i => if i.val=0 then 100 else if i.val=1 then 27 else 10),(fun i => if i.val=0 then 12 else if i.val=1 then 6 else 9)⟩⟩


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem verified : Sound atlas := by
  refine ⟨by decide,by decide,?_⟩
  decide +kernel
def word : ℕ := 0x2e90000000019f312ae0be915291c24000000001b13170e0e4e1089184400000000004e00000000000000000000126d0b851aa300000000000007d4000021ad210a00000a630000000000001c140db2104a00000000000a11061585019600000000000000000aaa1d6c00000000000000001e4b080d0000000000000000042113b213310ac8000009b200000d74116101f621660000000000000000000000000000000020d104c113560b430000070500001727000018a2000006d42001000000000ef100b4142b00000000160c03830cc6000000001f36096300001a15000000001eca00000000176d0000000016240000000006240334008308930000000014930000000018ca000000001ded21c21682000000002065000011c808430552000000001a631bd400000000026505f40fef00001fd20000000014b500000a1000000bb2000003a8000021f217c3000000000000000000000000197422450000010f00000e05000007a71ce50f0203671ff3000006e20000000000000000188a145315e41a2d0000000000000000095500001f4400d00cb5000001ab0000000000000eb60fa6000000001f8f1b8b06af09081cac20280000000011910c81000000000000048c000000001acf0000000000000a55212200000dd010650000000012520b670000219507e20000000000001be80000138500001daf0000000000001413014c000012d00c25000000000e9210e7000003eb15a40000000000001e88000005a7208700000000000011f605d3000000001a8f028b166914ce052c1ba80000000008640fc10000000000001fb0000012020ce11913000016b40000000000000000050e09c60771022900000000000000001503000017a40f561035000013ce0000113200000a8c000004521e630000000000000000000000001d5401650000082b00001305000015691f05069000000000047300000ec80f8f1b720000000020431f74000000001cc511a80c6f000001c4000000000927000004b200000000214a000000000731000000000d91115013670b260000000009860000000020ed0000000002051a420000024c000016c817810000000012310d1009f20000000007450f27100600000000193614ef000004eb000000000000146b000008b100671ee717510000000000000000000000000000000018e61dd0035006060000164c000020a70bc60790220b000000000000000000f617ec0000000000000000194b03c10000000000000000222c0a270df10f6f000000000e6d10c51ea300000000000015c800000129040e000013ef0000000000001d9412f20c4a00000000226e0000000016e9000000001af30e2e10a9030919c4000000001873002e128e0c091c4400000000154e00000000000000001c6108d21e130000056d00001988000000000d520ae500000000182f000002ca00001d2406651b5600000000000000000e8d1da710ee00000000000003f6000015a8140f0000014100000000000012c91e900c2a0000000005ae000000001b0f0000170502f20e45000010920000184819ef000012a500000bf20045153200001c2800000000000014c5208e052100001bb0000000000000000011f5086805cf0fc200000000000000001a87000002961fa91672000021140000000000000a66126300000b8a00001aa6000000001c1100000dad0000105407d100000000000021a30014076b120402320ce20000190f00000000000016b100000000150600000000000017a800000f550505103309cc00000000110c0000158a1e5601950803000000000000000000000000000000000ab404221d6113ad0000132b00000ad0000013c5000000000000112d1d510000016a0a81000000000836044d00001e66130a000000000000157200001f0a00000000000009ad0000000000000d7120cb116204c201f51355216c0b46000000000000070a000000000000172e1f71068900000000000000001cca046f11b000000c670ed000000f8701c81b6d0000000000000000092e2046000000000000160118a4038600000ccc06d100002002000000001f35000009660eeb000000b11a131436000000000000136e04ad0b2c00000000000000002154098c0000000000000000072b20e300000000000000000d8b020a11491a4400861ed4088f00000000000000001763148f0000000000000000162818d4000000000000000006281de3033121c400000000074a02410f2e0000100c16d000001782000000001935000014e7122b00000d0904f609ed0000000000001bd116840000000000000000026a206a05f100000fe711d0000008461fcd054d000000000000000014b31a660000000000000000147600000000000008ab18ec006e1dc91eee0349174b060c000000000000164100000000000020ae00000a090000000000000bad19710000224a03b000000000010721ed000017c60e0a00000000000007ae00001cea00000bcc000007891956221603c20000000000000000000000000000000000f5222117e10a2e00000deb00000f6715e80f041a23036e00001fef00000000000006e40000000009530000000000001f48000000c918940cb3144f0000040500000000000013e70e63000010ca00001ea6000000001d91000012ed00000c5415d000000000000001322265091001b61ca10000203000000000000000000eb5118b0fac0c8200000000000000001f8700001b96048106a7000000000000186f0000002516f2128500000c1200001c481aef00000e25000010b215450312000019c800000000000000000000124d1ac70b6e0000000000002193000007e40a53000021240000000000000dc91bf0106a00000000138a0aea000000001c62000008cd18271e0f0000000002d40563000000001d281990066a00001b55000000000d4d000017c9224f0a02000000000000000001160ba800000000000000000e0f03a1000000000000000007b521e8196e1cef1b6811a1068200000c760000000000000000204901cc046b1f6e00000000000000000ec1000009350f961ccf00000be4108400001524184c00001c2c000002e40000000000000000005300001b0b000019eb1713000012b30e530000000000000f06000000000375188709511feb144b0000000015ec1f4c06e61a3000c2000000000cb10000000000000000099204a80000000000000d8500000000114220f021471375000000000b32000000000000020f072500001a4600000000000007ce0000000000001c0e127021b00da80b8f210710471aa90000000000000a6900000000000000070000000001aa1f96118500001b8a0c83000006b600000000090100000eb41cad00000fb22021048d0000000000001225000000000d020000024d09e819340000000014f616c1000000001783074f04ea00000f3500000000101200000aa7000011121d6d0000158f000000000194000000000000000004230000000013a800001e4a1325000008100ac10000219100000dc207e61ad6106f0000000000000000000000000000000012481be10a510b75000021260000138f000018f2000000001dc2146a0000034200000000061208a50000000000750000164d1ef5000000001745000020b5000020c50000000004c309a800001354000000000b490d6e0000000011630000070f01f400000000217200001735000003ea000012c215ac1db60c2f000000000000000000000000000000000e881e81140b10f50000014d000005b500f400000bd217ed0000078200000000220a0000000000000000222d000000000a350000194a0de5000003c30f760ee50000000000ae000018a6142a1f3400000000096906ce000000002003160d1a1100000389000000000cd200000000000020951a96086c0000028a0fc3000016640000000014d3000011f4052d000005cb1ba11fa200000000000000000000000015c10000000000001d8e0e70012412e810cf04130c471ea900000000000013f600000000000022730000148b1ec7000000000000062c00000000032e18c71770008900000000088b0000000000001df0162c000021c6000000001206000000000ce305131509190b09d200000000076517ac16ae02240f5400000000103100000000000010a40c04000003041c4c000019cc000016e4000000000000000015530000186b00001aeb003300000e3312930000054805ee168600000ff600000000000000001a691fc8206f1bce000000000000000011c1000014b10849026f00001e69016f13d30000000000000000082a11280000000000000000130f0a8d0000000000000000156404481d4e1f0f198100000000000002c71c630000000008c80d481d2c1e0b0aef066f000000001b540570000000000000183600000000008c00001ed11630088718d1000000000000000000000000000000001766063014871de60000032b000021c8140700000000000001420e8300001dae000010e50000000012d200001e8900000c3403f500000000000015b005a500000000193300000000075414ee024212360f25000000000d12100104f516c909e300000000178400000000000019e700000000000012aa1b07000000000bed170a004a02ed152d0e4a000000001c30108d0000000000001850000011c91bcb00001688084c00001fc3000005430000000000000000027400002074000005eb14af00001a6c0fee000005c714ca0fc42085000005220000000000001ba9000000001a8e000000000000029500001fb211f3166d087000001ee50000035200001756000006011475000000000000000000000000164208b6000018e10000006500001dd220a5000021111c0b0000000000000da3000000000a6c1051126607cb000000000b940000000000001aac21a60000001100000000010e0a1221e300000000000017cc00000e140ba30000196b000000000000225407a503a9000000001cf400000776150c12080000022d00000ce40000000017b01907000000000f530000050a0000102f16ab09c1000000000000000000000bc1000000000000079200f319552222221517e203c40a250000000000000df60000000000000f6e000000000000110100000000000015940ab11e55042401931d62080613a300000000000013360000000000000ac9000015f0094f0f0800001a2600000365000000001f501fe70000000000d20000189100000caf06e814470000000000000000083513ca04430000000000001e6c00001314112300001d4b0000000000000174156d0a82000000001f140000040a1d8b00000000000012e30000000013ee0c510e6615c90000000010d40000000000001eac012d0000226a01f3000013530000216100000b4c09a300000000000000000000000007140d6b000020d600001164000004c417250fa109090c8401b500001ca20000000000002029000000001f8e0000000000001b95000004820eb306ae119600000ec91f6b000006920f8e000001d000001b6300000000000000001cd400000467000011a909250000204c0c6e00001ae70000000000000e2a18670000000010ad002a154a16ed030d128a0000000019d00c0d0000000000001c500000000000001f33000000001602096c18a80ef6038c0000000000ab0cc11a0f06cb14350000000020040000000000000a4f0000000000002128124300001ace00000b65000000000dd200001be900001074218f00000000000007e8139400001365000004a307360b2120e60000000000000000000000000000000021510d96098102140000115200001a4805660af400000000000000001d301c6419890000067408c30000182e1b531e0700000000000000000d4302d10000000016a800000501120a0000000017b409c70ce5000000000f520770190300000000102d02360000150f00000000038f2005096f142900000cc700000000000018aa000000001a0d0000000000000ef00000160e06c81f3200a800000000006c06070000000000001eec00000000146918e71750164e000000001dcb00000000000008b0034b000020ac20310eb200001b8901a900000fa7000006a600000000000000000911000011900000048e1cae00000c851f8600001701000000001c3400000e4119e3004100000000109612a10000000002f618540bf600001b03000000001536000000000a8e0000000013c11d4800001302000000000162045500000000113500001e6f157600000000082900001f020000000018c406341ec400000000000003280000148316340000008f0000000000001df3088317730000000021ca19490000000000000bc703c50000222e0000078b000000000a2c00002209000000f20df000000000000017ee0f660b6c000000001062000000000a4d000000001ac6218d212a1bf10000000007ea000000001255000000000dcb13820a6f1aaf0db50000000000000000104421b300000000000000002104127300000000000000000b821c0807c800040000000001d40000068b1cc20ed10000204f000011b10f8600001f6800000c661b75092c00000463000000000000000000001fd50000168a026211d100001a6f000005e8084f00001bc800000fe6055514ad0000206200000000000013e61eaf12f500000000000000000c440136000000000000000004010e73000000000000000010c21d8815d1226110ec000000000c22000000001403000000001da603e9014e1e910000000015b4000000000e950000000012cb05ac1e490000000000001107081300000425000015820000000013b50000019200000aa413300000000000001d6e0ad10000000020f30d9004b5000000000000114b0000098707300000136c00000000000002020b272144000000001a4a000003b1000000000a0b196800000e0200000000224221f5000000000bb5000017cf07ac00000000010600001ce200210000000019d4000012811ae31541000000000c160e210000000016f61c5410b60000186300000000031600001bb111f200000289208c000005c300001676000000000000000014c10000087400001fab052e00000fc51a860000000011650b4f00000000000001f20000000009b520d0216707020000000004c50000000000000d6813520000172c0f2c178514e609f500001007000000000000024e0000000004e900000000000012300000074216d119320d0b0000000006ea000018840f0a000000001f541443036c0000000000cb15f41fe3000000000cad1a330000094d00000000000000001d34000000001826057306620d551c65000000001b520ae208d502c41991000000001e030000000000000d650000000020ca0000000011660000000004c6070709b001f100000000135100000000216d000000000b521733000017d2000022470e070a0403a200000000000000000000000000000000011507b30bb021f00000196500001ce700000000000003f400000000000012c40e9015a11e821db514160c2710f3000000000000014300000000000005b304761b701f6511a2000006840000000000000c75000000000ec2000000000000093300000f9520521cc701c10000000000f10000000022230bcd000017e3000000000a33078400000000195400000dea22140000000003c600000f7500000be800001088004f0000000015281b1618410000000019f61c21170f0000000002e812af00000e4f0000000006c50eea0000000000000000200600a5160300001a0b18ac0000143403921f3100000000000000000ccd097200000000000015e100001f410f0c06ec00001a29000000c403730000188e0000094b0cab1ff6000014560000000000000000000014cf00000000209311f11a95052308610000000005d602941ba20fc61fa4000000001668000000000000214e00001373098d000004b0000000000b2d00000000000000000d8a0000000002070000072a1144000020e91a4c10c70000040f00000c4e00001eb215c200000000000000000000000013f51d8500000e6900000128000012f0226f0b870000210e0000104e00001ab207c50000000000000000000000000a721c0500001269000021a900000db0000e176900000092149600001ece00000000089600000000000000000621000000001de9000016210325000018ce21cc0000000009020000000001b40eb11f951ca3118a000000000fad1b9420220c8604830000000006b500000000000000000000076a000017a1120c16a50000022800000f510ce60000050f00001512102b1916000009cd00000000000016c2122a000000000000000017860d040747000004f40243000009f00f3319310000000000000000100d14f50000000010a800000c08154f00000000030818761c41000000001af619c1002f0000000016e80e2f0000128f0000000000000aae000000000426110d00001d630000000013b01587000000001e540000132a019100000000080900000ac2206705501bc505e50000168c0000000000000ff50000000011c200000000000014ab000008521a7202671fd00000000000000000218b0000000000000dc4125007ec1be21ad50a4b10670b73000000000000212c000000000000138700001e7200000167130713cf0a8300000000000000000000000000000000083415681130045000001d4500001f0708aa0000000018ed000000000073000000001dc4164314741ef300000000034400000000174a00000000060d20b31e1619820ae700000667000000000000000002ce1b511c660569000000000000000008d000000d5018351d2100001b880000000011840000202a01a806ad000000000c870eb000000000090a048f1f8d00000fb3000000001caf00000000222f00000000000019480bd300000a2300f00000000003c7079400000de417ef000000000000220800000f6d0000000008550fed206c0000168e1a750000054b00000000026c00001bc214a900001fcb11ca05e20000000000000d840000072400002141000004ab11540000000000000000000000001363020c000020f60000099300000b331a4e00000000217304c70d62000000000000070c000013501167000009ab0000000000000b5501f020c4000000001723050617a50000000000000000120e09d30f500000151516a200000ce70764102900000000000000001912023100001c25004612a61845000017060000000000000bf1000000000e460000000000001531000019f2109102f11b120000106c0000212e07ee00000b63000000001bea00000000000000001acd000000000dd400000a4921890000124b138c00000c410000000010cc13ed00000131000000001d821eb5000000000406000015ca12eb000000000e760000226600000e0c21eb0000000000000a140000000017d5010d03aa19620000000007a3000000000000224c0bab00001cec09eb00000000000016ca0f230000000004e81224193017871013024f000000000d1414ed000000000000074c0000142800000000000006c20395000000001a090ee41f3020070cd318ae0000000000a20975000000000000160f00000000130c044b00000000000013c6000000001e7508280a8f1d42000000001571000000000000016c112b00001f0c00001041000000000b8c0a75000021b6000000001c021ab5000000002101000007c20dab000000001276000000010c2c0000014f15a5000010e3000000001e8a00000000000000001dad0000000012d40000141203e800000e8b05a319c515460e261c450000002600000000000010b1000000001286000000000000031100001af20c1116f11872000018811f4500000000000000000f0e145200d40000094906ee0000036315e50ca900000000000000001ff21a3600000000000017441dd408a4000000000000164f0000035400630000146800000000000006131ee318f30000000020a30625000016250000177600001ec1032200000000000000000000000000951df6000018c1000014920000089221ce000000000f8d0c6d047200000694205500001b6b000000001ccc00001f620923000001c50eca11aa000000000000000004270000000000001e481113000013ab0aa1000000000816158c000013241d6f000000000000019000000aca028800000000086500001baa20831671000000000fc711f00000000014c61fb41a8d000005d200000000052f00000000066c000002c11e12000000000d4b1b50198a00000000182d1c670aec000000001d250576000008cb00000000018f00001d640000080c000013a611020000000000000000000000001335159100000aab00001e53000004280ad200000000000000810000000000001ecb176c16290629088e148e18cb1dec000000000000033600000000000021d01fee0000000015e90000094700cd0f1000000000188b1a2c000000000ca7036a06f00000144e000000001f4900000000140e12cd0000000000001e920000000001440c310e8603f3000000001da500000000000010ea15a9000005aa11260000000000001d560833000013d4000004460000000001710000156300000a841e6100000000000013111f11000000000d0d00001002192f04f3000016d2000009e60751000014e5000002441788123500000f2a0000000000000e6c000015d2041400001d960000000010d1000000000000000012e6000000001ea10000012313e500000c4b227402e319ee152300000e54000000000000000012b41c291b0e108300000000000000000be300001714184900540000000001ef000000000000134f071100000d7621620000000020d50b41000009a6116800000000000004c80000172a000011d200001bd60271000000001690207108410000000005f61fc614a70000000005461a6100000fe50000000000000fa21f85091200000c88000001b3000000001b931ca400000000048400000eaf000006a52032119500000000000005ce1a8514d400000fc80000208a0000000002930524000000001fad000011ef000016631bb208690000000000000ed200001f761cd100000000068d046e0f850000000011b201c9092a000000001b66204100000c650000000000001eea000000000000034d1644000008b517550000000018e2060200001473006a0000000000001dcd000020aa16e31aee03030000129400000000000000000e3419c9186e0c03000000000000000010a3000000341c4915540000126c000007d6210b00001c16000000000b9100000000000000000da6000000001aa1000021ac0a610000104b000b0000000000b600000cc21f2f1a07000006d600001433160400000961000018b020080ef5000003810000000000000ba60000000000001976010500000a0d000021e6000000002251000007aa000003b217c10000000000000e111cf100000a470dcd0000000000001bf2000000002130107112462187000000001ac50000000000000b6a07f000001391190e000000000775000015010f4f121000000000051402230000000010270ce816b6000009c20000000017a90000000000000000136a00000000000004a6214b07350d950b22098220ec0211000000000000114d0000000000001a502213000017e4000003c800000a2a0bc20000000000000000000000000df5078d000000ef00001953000022240f6508c6056c00000af1182500001b4f00001e0e00000000000000001d2900001c68000019920d46000002cb06710000192e0756122f000004e7000000000000000014f40f310d0616c3000000000000000002500000100809e1178900000fc905300000000000000000166c05ca209100001ba31a9400001fa6086d14cb0000000000000000028711ee00000114000017c40ba100002256000000000a06000000000000000007b10000000021e100000e161973000003a31cf6000000000ab5018e13a1000000000000110800001e471d700000132f000000000000159604290802000000000ac31d93000000000e6200000000012c0000000012e113f415c310d600000000040b000000000c55000000001ea4226b000000001b610000000011a320440ec3068601cd00000000046a09310c741f730f94000000001cd600000000000000001241000000001be3218500000a45000000000b710dc60000000007f2000021321ad4000000001076000013960000088a000000000000148a033300001ed518d50000000017621de200000084162d000000000000062d000021d200001b0a0bec02ec0000108c000019ea00000000170b152c00000000184d000012ab0000004b0e4b1c2d000000000346000000000000165018e800001ef1000006080000000008af00001dc60000174f1467000000000000007120b11504022c0000190a0f4e000009c800001212000000000000000010250000076f00000ce917ad0000050b16b3000009451a2200001fea00c60000144a00000f1200000000000000000ca5000015ed000003711f4d0000189506f20000134e000000000000071620cf000001ee00000b44000000000d73000004c90000216809a1000000000000116917310000186a10ac16ec00000c0c00001aea00000000002b030c000000001c4d00000e2b0000154b128b19cd0000000000000b2800000000000009881146000004a120e2000000002155021600001371072f0000000000000d8f00001a5200000e81000000001e8303e70000140a0000000010f112c60000000015ad000001501db4000000000c36000005b10000000005410000000005f31a6411c316921fc100000000207614a50ff41bd308440000000002760000000000001c130000000012620000000021a2000000000da10a6407d30b96000000002115000000001055000000001aa400150000000000ee22070a310000000000000bc80000194717f000000def0000000000000786223003c9000000000f74082700001e641121000001760000000013cb0000000000000000156c000000000441000013161d5300000a901f160c891cb0000000000000000006b40fa801a7000020231f9400000490118f090300000000000000001b870eae00001f2e16100eef00001a0500000000000000000964038400b306d3000000000000000018b200000cc814272009000000000000198308c11b4e00000d41056200001d2d000000001e0a000002d50af600001c690676183400000000000008470000000000001bd01fd3000000000fec16940553026414a311cb0000000020641a6700000000000005f00000000000000f4d16b00769000019060502000012140000000010230000023517b1000009ce15070cea000000000000000013ec00001ea7040212f30e6f000000000000000000000000000000000c4810c401351d90000015cb00002262000003871a03200a0000096700001432000000000ee90cce000000001605000006d000001f2d18b400b000000000014510e11e8b00000000000000000c2415b1000000000000000014060e9300000000000000001dac12d603f205a117490000164500610000060e000000001dd600000000000000001ee10000000008a9000003561472000018ee20a100001e5213b3000000000000018d00000000110e0aa8080f132900000000042a00000000000015841d6500000acb0000202b00000ead090b000000001b92118901b20000000004850fae1ca50000000006ac0c8a00001f8c000000000729000000000000136120ef00000d89000004b300000000020400000b2e000021481156000000000000098e1a5412a21702000000000000000002f51c31185100000bf50e42000019e61b060042000000000000000015351095000021f30000000003ab000000000bb3000000000a1617c7197007a1000000000e0400000000010c0000000022441ce40453000000000a850000000011330000000013c21e671d5015750000000013040000000008320000000001641f040e220022000000000000000016f519d11c51000010b5128200001ae618661542000000000000000003150c1500001631000000000000008718c80000063100001ec8000000001def000008860000176f0330000000000000148621d400001bab000011ed14c200000000029208712081000000001fb605c605250000000016750fca00001a8c00000000000019520a210000000000002212000000000bce00ed03ca0de9000000002225000000000000079617e500000f6c216e00000704116a00000b470000000004ca000000000000000001ed000000000d700000134d09b3000020c9172121340b611beb0000000000000000106407f400000000000000000a43125300000000000000001acc0dd62183138400000f2104f2178a000014ec000009f3000000001229100e000000000744000016cb0000192d02450d160000000000000a6700001aa721080db3126f0000000000000000000000000000000010480b8421af1c10000007d0000000080000000000d606f415f100001fe6188800000f14000000000ca300001a2f1f5100001446094303610000000000000f8c0000000000001f7001d1000000000c6c06961b731cc409210ecb000000000466204700000000000011ab0000000000001b4d00000ae41d3108d3000002c80000198b182c0000056f000006641e060d5300001c6a000000000000000012ee000000000000012715d300001eaa0e65000000000c521d8d000013e4041000000000000010c900002270165106141dcf0000000000000000174300680000000000000000034f18f400000000000000001ee808a3146620a8000020e5000000000b34114f000007230000000004ae0209000000000994000013680d8300000000215200001a560000000000001d4d000000000000044e0a91112e13d015671309082601690000000000001e6a0000000000001f090000000008750000053116671a84000011ec000020881faf00000fcb00001bb314d00286000005c20000000000001bf3000007f60000124e00000dcf213600000000000000000000000021810b680000106900000a4100001ac4138900cf0000000000001a2514420000000006f61fe20f160ca11f5509410000000015f518920000000000000368000000001fce0fe4026900001a6a0000084a00000000169614a10000000005ed00001bcd0000054e11d32069000000001a01096a00000cd41611000000ad0000200b00000000000000001f2c0000038a000014260ee3000006cd18b6000013ae000000000805000000001d7100000000018c11141323042b000000001e46000000000ab20000000015890ad30000000018550e501b020000152712b0000002e700000000005000001087171000001c350be719e2000000000000000000001c5512901862000003070e30000016e700000000155000000c070030000019d510a71ae20000000000000a280000000003cb0000000017f10000000022060bd40de322310000000019460000000000ec00000000078f0f6404e614e400001014074900000d0f0000178b0000000000000000192c00000f28000009ee1223000016d302510000000001d50c641cc90000204a00000f8400000000068f09280000000011b300001f6d00001b6e0ed30462000000000f4c000000000000022709d40000000016ad19021216102117b5150a00000000076305100000000000000ceb00001e93000015b500000e8e000012cf015100000000000000000000000003e610e800000c290000140200001da405a800000000118300001cb106a41f8400000eac000001a6049100000c8b0000203309131b8600000fb4000000000000000000000000196d00000000000021ee03b30bae0a0f07a80e090104224900000000000017ca0000000000001ce9000018d2000000000882032d00001635000000001ed21de50000000014820000008a0635000000001765000021d607090b4a04cb00000000000000002174116b0000000000000000134c20c3000000000000000001ec0d6d09ae172800000dae00000000000021a507cd00001aaa12650000000010521c0d00000a6a21120000000000000b89000000121b4c1d3502d2182400000d4e00000000000008ce0000000006690000000000000ae90000199305651e021c6b000000000b8e00000000000021050a6d00001c0a10450000000012721aad000007ca21b20000000000000da90000000509a90d6a01eb000000000000000020d4134b0000000000000000116c2163000000000000000004cc0b4d070e172f00001772000000000622008d00001495000000001df21ec50000000016220000032a08950000000018c5000021c100000000000017cd000000000000224e01130e0e07af0a080ba903a421e9000000000000196a0000000000001cee000000000fa300001b910904202400000c8c0000048601b100000eab00001f9306b31ca6000011940000000000001db30000141500000c2e000010ef03f1000000000000000000000000014612c800000e89000015a200001e8405af0cec0000000000000507077400000000150d17a210361201191516aa0000000009c302300000000000000f4b0000000004750ec41b6900001f6a000011a400000000092f0688000000000f930000204d00001cce0c7301c200000000024616c40000123409e900000f2f0000192b0000000000000000178c00000d080000074e1003000014f304f1000007880000000000eb0000000019510000000022260df40bc322110000000017e60000000003cc000000000a2f0f73000000001af510b019c2000000270c10000015470000000016f000000e2703100000187512871c420000000000000000000019f50bf01c22000017071090000000470000000002f0000012a7153000001b150e471842000000000000158e000000000aa5000000001e5100000000042c13341103018b000000001d660000000008120000000013a90ac418a106ca00000ef414310000038d00001f2b0000000000000000200c000000aa000016060cc30000096d1a1600000000206e11c4054900001bca000005ea0000000014b6168100000000084d00001a6d0000026e0ff31fc900000000036f000000000000188515e20000000009561f420cb60f011ff506e10000000014551a3200000000000000c800001ad300000a560000106e00000b6f219600000000000000000000000021210dc800001249000007e100001be4138e0000000005d50000029114c71ba400000fcc00001fa8208f000011eb00001a9316700526000008620000000000000000000000001e6d000000000000016e0831130e157013c711290a8604490000000000001d4a0000000000001f0e00002145000000000d94136f0000098300000000020e04a9000000000734000011480b230000000020f200001a41147108b41eef000000000000000018e303480000000000000000006f175400000000000000001dc80603164620af000010ce000000000000040713f300001d8a0c45000000000e721ead000015c4013000000000000012e9000022671c6c1e150572198400000aee000000000000066e0000000008c90000000000000d490000183302c51d221b4b000011ac00000000000020500471000000000ecc09361cd31b6406810c6b0000000001c61f670000000000000f8b00000000000003760954145100001f461a2800000cb4000000000f030000188f1ff1000015e606e300c1000000000000000007c700001c0721a80b93104f0000000000000000000000000000000012680da4210f1ab000000a700000000f00000d010252192a000016cc00000753000000001009122e0000000009e4000014eb0000178d04e50f360000000021940dc11acb000000000000000012440a54000000000000000007e3107300000000000000001bec0b762123139320ce000009a4134a00000d670000000001ea000000000000000004cd000000000b500000116d0713000021691736000017f207810000000000002232000000000dee03cd00ea0bc90000000022050000000000000a36194500000f6b00001a8b00000fcd166200000000053205d11fa1000000002096086602850000000014d511ea00001bac000000001491000000000000032717680000089100001de8000000001ecf00000626000018cf0090000000000000162621c30c0203020000000000000000155518711af10000129510a200001c4619c616e2000000000000000000350e35000001730000000008250000000013130000000015621d471e7013d5000000001124000000000a920000000004441f13225300000000010b000000000e130000000007b6196717d00a01000000000ba40000000003ac0000000021e41cf310821522000000000000000000551b1119f100000e550be2000018461c2602e20000000000000000171512b5000009890000000000001141214f00000b29000002130000000004a400000d8e000020e81376000000000000072e1a4300001f8b00000c8d06ab000000001cb20fa904920000000001a5118e1b8500000000090c0eaa0000202c0000000000001d721593000000000000042d00000000132e08080aaf110900000000018a00000000000013a41e4500000acc18e9000014650341000008ae000000001ef600000000000000001dc10000000006090000007616520000174e20b603e512c11dab00000000000000000e841411000000000000000015a60c3300000000000000001e8c10f6015205b6000000a718a31f2a000006c700001612000000000cc90eee000000001425000009700000200d1a14039000000000000015cc00001d87012210d30c4f000000000000000000000000000000000e6812e404151eb0000013eb00002275000000000ced151009c9000017a60222000010340000000012030000051519110000076e16a70f4a00000000000005e70000000000001a7020730000000011cc14b40273054416830feb000000001fc41bc700000000000008500000000000001c6d00000d441e110673000005680000182b198c000002cf000008c41d260af300001b4a000000000000200e14300ccf000018a5000000000000000006c400a40393097300000000000000001a1200000ee816071f2900000ea91b90000000000000000009141188048700001f832034000001b00faf06a300000000000000001ca70c8e00000a8700001d4413010000045600000000156b000000000000000013cc000000000161000011361e73000008301f010000000003ce222707910000000000000de8000017e7195000000bcf0000000000000a26221000e9000000000f631ab3000000001042000000002102000000000b8107c40a730db60000000021b5000000001275000000001c0400020000000002610000000008531bc40fe314b22061000000001fd6168511d41a7305e400000000055600000000000000000c21000000001da30147000015aa0000000012d110e600000000140d000003f01e94000000000e96000005a600000d88000000000000072813660000020121420000000020f504b600001151098f0000000000000b2f00001a45000019ca128c154c00000e2c00001c4a00000000030b002c000000001aed00000c0b000016eb10ab186d00000000116e00000000000009b6216f000004ce00000d64000000000b53000001e9000020c807010000000000001349172606e5188200001f4a0366000015ea00000cb200000000000000000f050000144d000000d11fed00001a350952000016a4050c000017aa0cee000007680000103200000000000000001205000009cf00000f49190d0000022b1513000000660000000000001470174800001dd1000008a800000000060f00001ee6000018ef1647000000000000035120a600001c2a0e4c004c000012ac0000184a00000000152b170c0000000019ed0000108b000002eb0beb1b0d000000000000062a000000000000162a009300001df517750000000018c21ec200000324148d000000000000088d000021c500001061000000001ac32125000007e5000000000dd10b66000000000a52000021921bf400000000125600001381000000001cc1000000000f831f640c630926046d0000000001ca06910ed4205311b4000000001b760000000000001eb3000000000c4200000000040c0000000010c115d413e312f600000000012b000000000e75000000001d84226c000000000815042e1581000000000000132800001d671e500000110f00000000000013b601890aa2000000000ad403b4000019640e01000021f60000000007a600000000000000000a1100000000224100000bb617d3000001031ce111e90290000000000000000014cc086a1fb100001a831bb40000208605cd166b000000000000000005270fce0000178e09f6100f00000247000000000000000016d40d110f2614e3000000000000000004f00000122807411929000000000000182306611c6e00000ae102c200001e0d000000001d2a000005750d5600001b4908d61994000000000000223300001944000000e80000078a0de20000000000000000000000000bd50a2d000003cf000017f3000022040f72000000000000114a000000000000020620eb09950b350d820722214c04b1000000000000136d0000000000001a4717ae0000000009d5000016a10cef103000000000023405030000000012070f481516000007620000000019090000000007e70b6d0000000000001ad2000000002190125110662127000000001be50000000000000dca0a50000013860e0600000000000017d603a5000007ad000022460000000021f100000a0a0000011219610000000000000bb11ce600000000039600000ee2200f18a700000976000016131424000006c100001a101f280cd5000000a1000000000000104c00000a7621ab00001ab6000000000db100000000000000000b86000000001c010000210c07c10000126b000c15431c4e0023000010b400000000000000000c14186919ce0e2300000000000000001283000003141ae916f4000000001dca000000000000006d14640000061518f500000000174208a200001653034a0000000000001eed000020ad00000c72000020561b7100000000092d01ce11a5000000000f920469068a000000001cc61f6100000ec5000000000000086e1ba51674000011e800001faa000000000533028400000000208d00000fcf000014c31a9205c90000000000001182202506b200000ea800000493000000001cb31b840000000001a400000c8f000009051f920fb50000000000000ff200001a7605510000000014b01fd105e1000000000856206616870000000002661bc1000011c500000000000004cf000000000000116f09b100000b5620c20000000021750d6100000706134800000000000001e80000172d0043184e170300000bf4000000000000000010941b091c2e12a300000000000000000e430000153419e902f400000c4c000013f2013400001eb60000000012f1000000000000000010c6000000001d810000040315c500000e6b2263000000000f2d00001222178f0253000014f20000074609f1000016c5000004e41928101500000d0a00000000000013060000000000001e760a930000157400000166000000000451000013c3000008241d4100000000000011311f06000015ae10ed0000000000001db20000000003e40e910c260153000000001e8500000000000012ca1409000005ad1f4e000000001449000006e7036d0cb0000000001a2b188c000000000f0700ca0950000015ee000000001fe9000000000000000003210000000000001deb18cc14890889062e162e176b1ecc000000000000009600000000000021c7042f00001e4400000aac000015861322000000000000000000000000111513b10000080b00001d73000001880ac5066602cc00000d51198500001c6f00001d2e00000000000000001e0900001b48000018320ae60000056b08d1000005280000000005c500001a8a1fa314d10000000011e70fd000000000166620941bad0000087200000000028f0000000001870000000000001d6813330000158b0801000000000ab613ac000011041e4f000000000000043000000acd0000000011ad0ecd01d2000009341f7500001ccb000000001b6c000020420683000004650c6a0f8a000000000000088500001485000018d600001de1008200000000000000000000000003351ed600001761000016320000063221c90000000018e41ef40604000000000000146f0000007403430000164800000000000008b31dc317530000000020b41a211fe500000000000000000cae15f20374000006e9094e000000c314450f0900000000000000001f5218960000186516e60c061ae50000030600000000000012910000000010a6000000000000003100001c520e31155119d200000e8c000003ef1405000012c3000000001daa00000000000000001e8d0000000010f4000015b2014800000c2b05b400001261000000000dac07d500002116000000001aa21c150000000021a100000a620b8b000000001056000000160000112c016b0000000000001566000000001d550a88082f1e620000000013d1000000000000044c130b00001f0b1608000000000000096200b50000000018a90cc420101f270ef31a0e00000000038206d5000000000000142f0000074b00000000000014ea0d03000000000248100417901927123304ef000000000f3416cd00000000000009ec000000000bac224b00000000000007b400000000197503ad010a17c2000000000a0300000000000021ec0e0b00001ceb00000e610000000012ec15cd00000411000000001ea21d95000000000126000013ea10cb000000000c5600002271124c0000218e0a4e00000dc3000000001aca00000000000000001bed000000000b74000007e921290000106b138b1b0502e6108619e5000015260000000000000e51000000000be600000000000017110000185212b100511c320000022619050000000000000000102e07730cf0000016b5150200000f4709c41209000000000000000017b2051100000000000020d301e70b4200000000000009ac0000117013470000070b0000000000000d7504d021640000000017340b2400000984000020e10000020b1374000000000000000000000000114304ac000021560000073300000d931a490000000005f511cd1fcc000014ae1bd50000026b00000000054c00001a6216890000206b0fea08420000000000000000220f00000000000017e80df30000078303d00000000000e70a3400000bc4194f000000000000222800000f6a1ca8000000000fa400001f8a0488090d000000000ea70c900000000006aa01af202d00001193000000001b8f0000000008cc000005611d32000000000aeb1c70182a00000000198d1b470d4c000000001e0502d60000066b00000000060a00000000174d000000000353000000001ee4146316541dd30000000000640000000018ea0000000008ad20a400001d52000004471127156f0823000000000000000000000000000000000a9413c81310017000001e6500001f10000000000000212b0000000000000b6410700a4c1ac21bf507eb12470dd3000000000000218c00000000000013901fc702701a650845000014ac00000000000011d5000000000fe2000000000000168b000005f21bd20547207000000000080e000000000186132d00001e4300000000159013a7000000001d740000110a0431000000000aa900000ad50000128800000e2816ef00000000002819d61ae1000000001c561861030f0000000015480c0f000010af0000000014e2100a000000000000000019260f2409e70000025404e3000007500d1317910000000000000000122d16d500000000000009ca00001901102c15050000050800000cf10f460000022f000016b2120b17b60000076d0000000000000000000006a20000000004940c9120351b830faa00000000118d1cb41f820ea601a300000000091500000000000018c900000332163600001dee00000000063600000000000000000881000000001ec90000148100850000176e21cb0da7000021ae0000126e00001c120a6500000000000000000000000007d21aa5000010490000210900000b90000912e70000012f00000e6e00001d9213e200000000000000000000000015d51ea500000c4900000408000010d0226820ee00001153072d00000210000000000d8d00000000000000000b2a0000000004a70000098a1364000021491a4b00000000166f000000001fb30fd11bb5028305c100000000087605341a8211e620840000000014c800000000000000000000144100001fe10cac094c000018890000036400d300001a2e000006eb0f0b1f56000015f600000000000009650cca00000000000000001f2603851423000018ab1a0c0000161400b2201100000000000000000eed06d2000000000e48000012a802ef0000000017081c3619e10000000018561b01152f000000000048108f00000bef00000000000003d10000000022030ded000019430000000007930a240000000017f400000bca22340000000000e600000f6201d61cd020450f82000009240000000000000ed5000000000c620000000000000693000011b51f721b6704610000000000000000015400000000000010e40c3014011da21e9515b60e8712d300000000000003e300000000000005a400001972000021e70ba707a401020000000000000000000000000000000003b50a130e102250000017c500001cf00b4500000000216a0000000013460000000001e609a7071004d10000000011710000000020cd000000000d7217241d3618220d47000008c70000000000000000056e1c711b4602c90000000000000000067000000af019951e0100000000094a00001a240caa000000001ff415e300cc00000000036b14541f43000000000f0d1893000006ed000000000d0c192516c607550000122700000000000004ee0000000002490000000000001010000009e214f117920f2b0000000013450d6f00000000000004d2000000000715217020c709a20000000001e50000000000000b4811720000172b1a910fd2000005291fac00000863000014d600000000000000001661000005d40000208b028e000011e51ba600000301000000001874000010a11c4316e1000000000e360c010000000015561af41296000019c30000000000360000000001110000000007ab17c800000ba20000000021e22255000000000e150000196f0a0c0000000003a600001cf50000000021530b300215000000000000136b0000072709900000114c00000000000004a20d8720e4000000001a4d1d6900000000000013270ab300000185000013a2000000001595000004320000080411100000000000001e4e0ac612cc000000000e820000000015a3000000001e86014903ee1db1000000001414000000000c350000000010eb05ab15c61d8f10d500000000000000000e640416000000000000000001210c53000000000000000012e21ea813f12276000000002075000014aa05420ff100001bcf0000084805ef00001a68000011c60275168d00001fc20000000000000000000004740000092b1b620c7100001f6f00000f9111a60000204800000ec61cd5068c000001c300000000000007cf1c0f0b95000000000000000012642113000000000000000021a4105300000000000000000da21aa80a6800130dcc0000000012420000000007ed000000001be6212d218a1ad1000000000a4a000000001075000000000b6b139517e90000000000000de700e50000220e00000a2b00000000078c00002229000003d20bd0000000000000194e0f7100000000176408941de400000000000000880000162314940000032f0000000000001ed3062318d30000000021cd0000082e0000000015611e6800001122000000000442017500000000131500001d4f13d6000000000a8900001f151521000000001b1400000be1184302e10000000012b6108100000000005619f40e5600001c2300000000171600001f910c9200001ca904890000118700000906000000000000000006b100000fb0000001ae1b8e00000ea5202600000000034c08a70000000000001dcc000000001649174718f0146e000000001eeb0000000000000610006b000020ab00af1f2506cf160900000ee70000000000001a0a0000000018ad0000000000000cd00000142e09682012038800000000150800000221102a00000000191407670f45000000000cf209d017a300000000120d0516000016af00000000000000001e1400000000198602d308c20af51b45000000001c720d42067505641831000000001d23000000000000000011450000020309960d8121460000000000000000000000000000000020f10b36072104b40000137200001a4f07ef0000000000002188106300001bee00000dc5000000000b7200001ac900001254212f0000000000000a48138300000000201300000000142206cc1a080cd600ac00000000038b0ee118af096b1615000000001f240000000000001c470000000000000c0a19c700000000128d030a16ea154d002d10aa0000000018700e2d0000000000001af000000c69204b0000093211ae0000047000001cc300000000000000001b74000001c700000f89068500001f6c0ece0000118106a90ea4049500001b820000000000001f8900000000202e0000000000001cb5000001a20c93090e0fb6000004d300001173000020c100000d6c070300000000000000000000000009b40b4b0000217600001344000001e417320000012a1eab00000000000010c30000000015ce0e710c4613e90000000012f40000000000001d8c040d0000226d000000000a95156a01630000000000001d4c00001134130300001e6b000000000000045413cd0822000000001f030000145006ef0ca800001886000000c5000000001ff01f4700000000037200001a3100000f0f094815e700000000000000000000132100000000000013b408111d75018404331e420aa6158300000000000011160000000000000ace0000000000000de10000000000000a3203d317f522022235194200e407850000000000000bd60000000000000f69000009d616ac10280000050d00000f4400000000191017a7000000000cf30000022a0000120f150b0761000000000000000003ae07b22243000000000000196c00000bb40e03000017cb00000000000021f40a050109000000001ce3000021b11aab0000000000000b830000000007cc127110460a6b000000000db40000000000001c0c2106000000061dc500000072000018f6000008a1165500000000000000000000000014620616000017410000034500001ef220b20867166a11e41fa5000002820000000000001a89000000001bae0000000000000535000020920fd314cd05d000000fe91a6b000014a805ec00002063000002630000000000000000055400001fd40000084b168f00001bcc11ce00001847000000000000108a1c27000000000e4d152a02ea004d170d0bea000000001b1012ad00000000000019f000000000000017930000000009f416ce04e210160d05000000000f321221025514e9074300000000192400000000000015a700000000000003e20c2300001e8e000012c50000000010f200001da900000e940155000000000000141005b20000032c00001df11490062717710000000000000000000000000000000018c6089016271ec60000008b000021cf02c60d5400000000000000001e101b441829000008d406630000198e1c731d2700000000000000000ae3057100001d49044f157300000000000000000a8a13080000000000000000112f082d000000000000000013c401681e6e1f080268084e14a6000011d600000000000000001bc920681fcf1a6e00000000000000000fe10000169105e9054f000012840e24000000241aec0000186c00001544000000000000000016f3000019cb00001c4b031300000c1310b30000000000001026000000000f43023316a917ab07720000000009c5190c150e05040cf40000000012110000000000000000162b1de7000000000000088c00000000008e176718d0032900000000062b0000000000001ed0148c000021d100000000000013e10000000000001eae0c50040410c812ef01330e671d8900000000000015d60000000000002264000000001fb51bb605cc0000052a11e3000014c400000000167300000fd4028d0000086b1a8120820000000000000cc500000000038e00001a06160a20140000000006c9096e000000001f23142d18b1000000a9000000000ef2000003d400000df2194d00000a2200000000222a0000000000000000220d000000000795000017ea0bc5000000e30f610000014a000010e2140c1e960e8f000000000000000000000000000000000c281da115ab12d5000003ed000005a2000021650000000001e3070800001174000000000d690b4e000000001343000009af04d40000000020d20000172200001752000000001ee2164a000000620000000008b206050000000003550000146d1dd50000000018e5000020a20000213100000b620a461bf6124f0000000000000000000000000000000010681ac107f10dd500002186000013880807000013321e4d000013af0000000004340000000000000000018300000000158800001d6a110500000ab00ad61005000000000f22000004ed074817940000000016d614e100000000192309ef024a00000d15000000001232000000000000048a20360fa500001caa0ea3000009160000000006a100000c941b8d000011921f8101ad0000000000000000000000000a6e0000000000001aae105021100b880daf21a712671c0900000000000007c900000000000000100000073202080000000000000b25000000001362215020e71155000000000d9200000000000004af098500001a51000000000ca60000000000d51a2706f11f4b15eb00000000144c1fec094618900362000000000f110000000000000e4412a40000170419ec00001b0c00000044000000000000000002f300001c2b0000184b1533000010930bf300001cc80f81092200000ed600000000000000001f69046c01cb204e00000000000000000c610000069511b61b6f0000196921ef07a2000000000000000003b60e0800000000000000000baf010100000000000000000a15224817ce1ce8182100000000000005671b430000000006680ae81e0c1d2b0d4f08cf000000001c7402d00000000000001996000000000000106d1be70dce000000000000213300000a4407f3000021840000000000000b691ad0124a00000000138d0000000019cf00000305155210a500000e3200001ae81c4f00000c050000129216e500320000186800000000000006b004961b8100001f9000000000000000000c950fab118c0ea20000000000000000202700001cb601a109070000012500000000000015c70c43000012ea00001d86000000001eb1000010cd00000e7413f00000000000000412227214480ca4188300ce00001f4f00000000000009440000000006f30000000000001fe8000003691a340f1315ef000000000dec00000a2917f6223600e20000000000000000000000000000000003d522011941078e00000bcb00000f70000007a90000000000000e0d17d1000021ea01100000000003a7224d000019660baa0000000000000a0e00001ced0000000000001656000000000000060b174c034e1ee91dce006918eb08ac000000000000146100000000000020a91a7114a40000000000000000054a1fca0851000011c70ff0000005e6206d026d000000000000000016931bc600000000000009ea04e10d0e0000122c14f000001922000000001795000016c7100b00000f290256074d00000000000003261df4062f000000000000000018c3162f000000000000000014881774000000000000000008881ec3009121d3114e020d0d8c000000000000000020f4072c0000000000000000098b214300000000000000000b2b04aa13691a530000000014211a0400a600000eec097100001f22000000002015000006c60ccb0000039118b316160000000000002051092900000000000000001b6a01cf0f9000000ec70c70000011a704681ccd0000000000000000068e1f660000000000000000070d0000000000000b51216b134201e204d5117520cc0d6600000000000009aa000000000000172900001565000000000000130d1e710000044a0821000000000a96016d00001d46112a00000000000013d200001f0d0000132c000013aa1d7604350aa300000000000000000000000000000000081401821e41158d0000110b00000ac709cb102405120f42000017af00000000000015110000000016a6000000000000190800000cf502251213076c000021b400000000000007c6104300000daa00001c06000000001ab100000b8d000012740a710000000000002103000316651fae028100001a9000000000000000000fd505c8086f11e200000000000000001ba700000536208914d20000000000001c2f0000152500520be5000012b2000019e8184f0000108500000e5202e5171200001b08000000000000000000000c2d1e8712ce00000000000001560000140815af000003e100000000000010e91db00e8a0000000005a90d4a000000001b420000066d19871d2f00000000057402c3000000001e08183008ca00001c75000000000aed0000000000001549000000001c530c0e1289002918640000000019d3030e10ae0e291ae40000000016ee000000000000000000000c4d12e51d8300000000000013e800000409012e000015cf0000000000001eb410d20e6a0000000022690de60a30222b000000000000000003d6194c000000000000000017eb00e10000000000000000220c07870bd10f680000164b0000061103471dc718f10000000000000000000000000000000017461ef0007008a60000146c000020b0000004ec000014e819210000000010110f3007520000000009e50d07122600000000179616cf0000024b0000000002120000000020ea000000000991000000000b31137011470d8600000000072600000000214d0000000004a51a5509300000000001d300000c6811af1cd2000000001f632054000000001b650f880ecf000004640000000006870000156e000013120000082c000001721d430000000000000000000000001e74044500000a8b00001125000013c91f1210220f4117b3000015140000000000000000022e076609d10509000000000000000016a3000019040cf6121500001fa70000000000000fd60873000000001baf052b14c9166e028c1a880000000005c411e10000000000002090000000001e8f00000000000015b303ec000010f00e85000000000c3212c70000014b14040000000000001da8000005b000001bef00000000000007f5218200000b7012450000000010720dc7000021350a420000000000001ac800001392048b0000000000000c96118600000000202f1cab090f06a81b8c1f88000000000fb10ea100000000000001ac00000ca200c71f530000094200000000000000001a2a15f31444188d000000000000000006f500001fe403700f15000007b000000e120000010800002252196300000000000000000000000017d421e5000003af00000ba500000a071cf214a2000000001fc500000fe805e30272000000001bc31a74000000000545085411cf0000207200000000169500001dea0000000018cd00000000148400000000088400940323063300000000163300000000176a000000001ecd21d500001a02000009741f21000000000cd10394160b00000000142c00a30ee600000000201606c3000018b5000000000000071200000b54134104d620c600000000000000000000000000000000217101e111760d63000009a500001730132613a504360000000000000000080a1e4c00000000000000001d6b0aad00000000000000000181159211110acf00000000104d0da51c030000000000000a740000210d21aa000007c30000000000001ab40b92126a00000000000d000000000049000000001853108e0e4917091b04000000001c33152e0bee12a919e40000000002ee00000000000000001b4106721d33000002cd00001828000000000af20d4500000000198f0000056a00001e0408c51c76000000000000180902b20d240000064d00001c8f000000001e251d12000000001b28000008ea00000b13058519ae000000001d0d000000001812000002ad1b300d280000000008f40643000000000b0f1c87058a000019a5000000001e2a00001c9600000000000008e718040000000002a81e2f0b0b0d2c1d08058f0000000019b306500000000000001b21000006461d0300000000000000000b07180d1c8e0000059402a300001b2919aa0d3000000000000000001e3408f10000000000000b03000000001b31065305821e2218160000000019a11d1502b508e41c86000000000d340000000000000d211c951d1000000587000000000000000008ee19af18080649000000000000000002b000001e271b220b1600000000058c000008e10d25000000001e2c19a61c8d000000001b2a18111d0b000000000b120656000002ab0000000002a6064c00001d061b32000019b400000d2900000000000000000b0e0000180300001c851e31000008eb05910000000000001c9402a119ab00001e36064200000b0a000000000d2d000008f51d010000180c05961b230000000000000000000019a200001d130b0602b3000008e800001c8c1b2b0000064f000005840d311e240000181500000000000019b00b0208f21b3300001e2900000000000002ae0000000005890000000000001d0e00001c8406450d351807000018100d2206521c9300001d09000000000000058e0000000002a90000000000001e2e00001b2408e50b1519a7000000000000180200001e330d2605930000064800001b2c1c8b000008ef000002a40b111d04000019b5000000000000000000001b340581180b00001d1608e200000d2a000000000b0d000006551e21000019ac02b61c83000000000000058608ec00001e261c920000181400000b0900000000000000000d2e000019a300001b251d110000064b02b10000000002ac000006410b05000000001d0c18061b2d000000001c8a19b11e2b000000000d3208f60000058b000000000b011b351e30000002a70000000000000000064e180f19a808e90000000000000000059000001d071c820d360000000000000d23000000001c9108f302a21d0219b60000000018011e35059506441b26000000000b1400000000000008e61e2300000000000000000d2719ad1b2e000002b4058300001c89180a0b1000000000000000001d14065100001b36000000000000064719a40000000005881d0f0d2b0b0c1e2802af00000000181308f00000000000001c8100001e2d0000000019b20000058d1c900b0800000000065408e3000000000d2f1b2702aa00001805000000001d0a0000000019a905920b04000008ed00001b2f000000001d051e32000000001c880000064a00000d3302a5180e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
end Fan.Sieve.P23


namespace Fan.Sieve.P23

def Split (m : ℤ) := m%23=5 ∨ m%23=7 ∨ m%23=10 ∨ m%23=11 ∨ m%23=14 ∨ m%23=15 ∨ m%23=17 ∨ m%23=19 ∨ m%23=20 ∨ m%23=21 ∨ m%23=22

instance (m : ℤ) : Decidable (Split m) := by unfold Split;infer_instance

def code (x y z : ℕ) := (word >>> (16*((x*23+y)*23+z))) % 65536

def tagged (x y z : ℕ) :=
  let i := code x y z
  let w : Vec := ⟨x,y,z⟩
  Split (N w) →
    i/32 < atlas.size ∧ Dvd 23 (sub w (sm (i%32:ℕ) (atlas.key (i/32)).dir))

instance (x y z : ℕ) : Decidable (tagged x y z) := by
  unfold tagged
  dsimp only
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem tag0 : ∀ y z : Fin 23, tagged 0 y.val z.val := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem tag1 : ∀ y z : Fin 23, tagged 1 y.val z.val := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem tag2 : ∀ y z : Fin 23, tagged 2 y.val z.val := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem tag3 : ∀ y z : Fin 23, tagged 3 y.val z.val := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem tag4 : ∀ y z : Fin 23, tagged 4 y.val z.val := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem tag5 : ∀ y z : Fin 23, tagged 5 y.val z.val := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem tag6 : ∀ y z : Fin 23, tagged 6 y.val z.val := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem tag7 : ∀ y z : Fin 23, tagged 7 y.val z.val := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem tag8 : ∀ y z : Fin 23, tagged 8 y.val z.val := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem tag9 : ∀ y z : Fin 23, tagged 9 y.val z.val := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem tag10 : ∀ y z : Fin 23, tagged 10 y.val z.val := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem tag11 : ∀ y z : Fin 23, tagged 11 y.val z.val := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem tag12 : ∀ y z : Fin 23, tagged 12 y.val z.val := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem tag13 : ∀ y z : Fin 23, tagged 13 y.val z.val := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem tag14 : ∀ y z : Fin 23, tagged 14 y.val z.val := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem tag15 : ∀ y z : Fin 23, tagged 15 y.val z.val := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem tag16 : ∀ y z : Fin 23, tagged 16 y.val z.val := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem tag17 : ∀ y z : Fin 23, tagged 17 y.val z.val := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem tag18 : ∀ y z : Fin 23, tagged 18 y.val z.val := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem tag19 : ∀ y z : Fin 23, tagged 19 y.val z.val := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem tag20 : ∀ y z : Fin 23, tagged 20 y.val z.val := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem tag21 : ∀ y z : Fin 23, tagged 21 y.val z.val := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem tag22 : ∀ y z : Fin 23, tagged 22 y.val z.val := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem tags : ∀ x y z : Fin 23, tagged x.val y.val z.val := by
  intro x
  fin_cases x
  · exact tag0
  · exact tag1
  · exact tag2
  · exact tag3
  · exact tag4
  · exact tag5
  · exact tag6
  · exact tag7
  · exact tag8
  · exact tag9
  · exact tag10
  · exact tag11
  · exact tag12
  · exact tag13
  · exact tag14
  · exact tag15
  · exact tag16
  · exact tag17
  · exact tag18
  · exact tag19
  · exact tag20
  · exact tag21
  · exact tag22

theorem initial {v : Vec} {m t : ℤ} (sp : Split m) (f : Fr m t v) :
    ∃ q : ℕ, At atlas q v := by
  let r (a : ℤ) : Fin 23 := ⟨(a%23).toNat,by omega⟩
  let w : Vec := ⟨(r v.x).val,(r v.y).val,(r v.z).val⟩
  have modr (a : ℤ) : ((r a).val:ℤ)=a%23 := by unfold r;dsimp;omega
  have hr : N w%23=m%23 := by
    have h : N v=m := by rw [← f.norm];simp only [N,dot];ring
    rw [← h]
    simp only [w,N,dot,modr]
    simp only [Int.add_emod,Int.mul_emod,Int.emod_emod]
  have hs : Split (N w) := by unfold Split;rw [hr];exact sp
  have H := tags (r v.x) (r v.y) (r v.z) hs
  refine ⟨_,H.1,?_⟩
  have g : Along 23 v w := by
    refine ⟨1,?_⟩
    simp only [Dvd,sub,sm,one_mul,w,modr]
    omega
  exact g.trans ⟨_,H.2⟩
end Fan.Sieve.P23

namespace Fan.Sieve.P23
def cv0 : Cover := ⟨(.split 4 (.stop 0 257 899 1028) (.split 11 (.split 12 (.stop 0 65 326 0) (.stop 384 129 578 3400)) (.stop 88256 447425 18180 44293))),
(.split 14 (.stop 192 321 1090 192) (.split 1 (.stop 192 1473 899 9095) (.stop 71936 17025 481282 169220))),
(.split 3 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 7 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 898 5251 135366)),
(.split 11 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 898 5251 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban0 : Removed atlas 0 1 3 := removed (C:=cv0) (by decide +kernel)
def cv1 : Cover := ⟨(.split 15 (.split 4 (.stop 960 257 7298 35269) (.split 12 (.stop 67648 2177 1987 3716) (.split 18 (.stop 3264 13185 42626 1351) (.stop 1600 6081 6024 914058)))) (.stop 17024 2689 1050946 1059780)),
(.split 14 (.stop 64 321 326 64) (.split 2 (.stop 448 1 3652 14598) (.stop 896 9089 44101 297290))),
(.split 3 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 7 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 18 (.stop 0 9153 6018 3459) (.stop 128 833 39682 83843)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 898 5251 135366)),
(.split 15 (.stop 0 13825 7618 451) (.stop 14144 257 1589699 1064196)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 898 5251 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban1 : Removed atlas 0 2 3 := removed (C:=cv1) (by decide +kernel)
def cv2 : Cover := ⟨(.split 18 (.split 9 (.stop 2560 1217 94146 22020) (.split 11 (.stop 67648 1473 4226 2179) (.split 2 (.stop 89792 34945 218498 25159) (.stop 512 129 2883 26443)))) (.stop 17024 2689 1059779 1050949)),
(.split 14 (.stop 192 321 1090 192) (.split 1 (.stop 192 1473 899 9095) (.stop 71936 17025 481282 169220))),
(.split 3 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 5 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 9 (.stop 0 2241 2434 259) (.stop 3968 2177 1218 135366)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 898 5251 135366)),
(.split 9 (.stop 0 3009 2818 259) (.stop 3968 2177 1218 135366)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 898 5251 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban2 : Removed atlas 1 1 3 := removed (C:=cv2) (by decide +kernel)
def cv3 : Cover := ⟨(.split 15 (.split 4 (.stop 960 257 7298 35269) (.split 12 (.stop 67648 2177 1987 3716) (.split 5 (.stop 3008 129 19074 49481) (.stop 7360 1217 1416 186889)))) (.stop 17024 2689 1050946 1059780)),
(.split 14 (.stop 64 321 326 64) (.split 2 (.stop 448 1 3652 14598) (.stop 896 9089 44101 297290))),
(.split 3 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 5 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 9 (.stop 0 2241 2434 259) (.stop 3968 2177 1218 135366)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 898 5251 135366)),
(.split 9 (.stop 0 3009 2818 259) (.stop 3968 2177 1218 135366)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 898 5251 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban3 : Removed atlas 1 2 3 := removed (C:=cv3) (by decide +kernel)
def cv4 : Cover := ⟨(.split 4 (.stop 0 257 899 1028) (.split 17 (.stop 576 321 22405 22790) (.split 2 (.split 18 (.stop 54464 10881 15618 131462) (.stop 231680 45377 516099 1218760)) (.stop 152576 43521 67650 262982)))),
(.split 15 (.split 1 (.stop 6464 1985 86658 133255) (.split 6 (.stop 452928 194177 65154 183107) (.stop 43648 204417 214850 3576904))) (.stop 6464 2689 35266 437126)),
(.split 3 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 9 (.stop 0 3009 2818 259) (.stop 896 5249 1218 135366)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 898 5251 135366)),
(.split 9 (.stop 0 2241 2434 259) (.stop 896 5249 1218 135366)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 898 5251 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban4 : Removed atlas 2 0 3 := removed (C:=cv4) (by decide +kernel)
def cv5 : Cover := ⟨(.split 4 (.stop 0 257 899 1028) (.split 11 (.split 9 (.stop 0 257 1542 1671) (.stop 1216 3713 2563 67652)) (.stop 88256 447425 18180 44293))),
(.split 14 (.stop 192 321 1090 192) (.split 1 (.stop 192 1473 899 9095) (.stop 71936 17025 481282 169220))),
(.split 3 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 18 (.stop 128 1537 6018 9347) (.stop 13952 1793 1103938 450372)),
(.split 9 (.stop 0 3009 2818 259) (.stop 896 5249 1218 135366)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 898 5251 135366)),
(.split 9 (.stop 0 2241 2434 259) (.stop 896 5249 1218 135366)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 898 5251 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban5 : Removed atlas 2 1 3 := removed (C:=cv5) (by decide +kernel)
def cv6 : Cover := ⟨(.split 15 (.split 4 (.stop 960 257 7298 35269) (.split 5 (.split 8 (.stop 209984 186305 2434 125444) (.split 7 (.stop 3008 385 898 67657) (.stop 128 66 452 128))) (.stop 77696 204033 126533 7345224))) (.stop 17024 2689 1050946 1059780)),
(.split 14 (.stop 64 321 326 64) (.split 2 (.stop 448 1 3652 14598) (.stop 896 9089 44101 297290))),
(.split 3 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 11 (.stop 128 385 258 707) (.split 23 (.stop 256 1153 14339 19524) (.split 15 (.stop 2944 1153 45316 128581) (.stop 3584 74753 79427 155973)))),
(.split 5 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 898 5251 135366)),
(.split 7 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 898 5251 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban6 : Removed atlas 3 2 3 := removed (C:=cv6) (by decide +kernel)
def cv7 : Cover := ⟨(.split 4 (.stop 0 257 899 1028) (.split 7 (.stop 67648 6401 19139 28164) (.split 8 (.stop 3008 385 898 67656) (.stop 1920 129 2242 67656)))),
(.split 9 (.split 1 (.stop 3392 1985 67714 48775) (.stop 896 65 1218 3588)) (.stop 192 8772 14661 192)),
(.split 3 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 5 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 8 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 898 5251 135366)),
(.split 6 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 898 5251 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban7 : Removed atlas 4 3 3 := removed (C:=cv7) (by decide +kernel)
def cv8 : Cover := ⟨(.split 15 (.split 4 (.stop 960 257 7298 35269) (.split 5 (.stop 541632 114945 90243 122437) (.stop 512 223617 91205 8493384))) (.stop 17024 2689 1050946 1059780)),
(.split 14 (.stop 64 321 326 64) (.split 2 (.stop 448 1 3652 14598) (.stop 896 9089 44101 297290))),
(.split 3 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 6 (.split 0 (.stop 896 3585 100290 60867) (.stop 7040 128897 238402 659395)) (.stop 0 3841 100036 61765)),
(.split 18 (.stop 0 9153 6018 3459) (.stop 128 833 39682 83843)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 898 5251 135366)),
(.split 8 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 898 5251 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban8 : Removed atlas 5 2 3 := removed (C:=cv8) (by decide +kernel)
def cv9 : Cover := ⟨(.split 4 (.stop 0 257 899 1028) (.split 6 (.split 7 (.stop 74048 58561 1282 43013) (.stop 1280 513 1218 67656)) (.stop 19328 229377 91204 6921286))),
(.split 9 (.split 1 (.stop 2624 1985 45826 48391) (.stop 114560 2753 160386 1232006)) (.stop 192 8772 14661 192)),
(.split 3 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 7 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 898 5251 135366)),
(.split 15 (.stop 0 14209 9346 259) (.stop 128 14401 1099523 1625028)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 898 5251 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban9 : Removed atlas 6 0 3 := removed (C:=cv9) (by decide +kernel)
def cv10 : Cover := ⟨(.split 15 (.split 4 (.stop 960 257 7298 35269) (.split 6 (.split 7 (.stop 74048 58561 1282 43013) (.stop 1280 513 1218 67657)) (.stop 27520 152577 78914 58694))) (.stop 17024 2689 1050946 1059780)),
(.split 14 (.stop 64 321 326 64) (.split 2 (.stop 448 1 3652 14598) (.stop 896 9089 44101 297290))),
(.split 3 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 5 (.stop 128 4865 2690 899) (.split 2 (.stop 192 3585 20100 123845) (.stop 4288 24449 57346 1290886))),
(.split 7 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 898 5251 135366)),
(.split 15 (.stop 0 13825 7618 451) (.stop 14144 257 1589699 1064196)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 898 5251 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban10 : Removed atlas 6 2 3 := removed (C:=cv10) (by decide +kernel)
def cv11 : Cover := ⟨(.split 4 (.stop 0 257 899 1028) (.split 15 (.stop 211904 10113 422788 4624966) (.split 20 (.stop 457216 89729 247043 20269384) (.stop 7616 46465 107395 8809864)))),
(.split 0 (.stop 192 385 5634 2755) (.split 1 (.stop 10048 897 2434 135365) (.split 18 (.split 2 (.stop 192 66 324 192) (.stop 139392 168385 101506 69891)) (.stop 148544 421633 688834 36374538)))),
(.split 3 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 15 (.stop 0 2241 4866 4995) (.stop 12032 36865 2234435 2358085)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 898 5251 135366)),
(.split 6 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 898 5251 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban11 : Removed atlas 9 0 3 := removed (C:=cv11) (by decide +kernel)
def cv12 : Cover := ⟨(.split 4 (.stop 0 257 899 1028) (.split 11 (.split 12 (.stop 0 65 326 0) (.stop 384 129 578 3400)) (.stop 88256 447425 18180 44293))),
(.split 14 (.stop 192 321 1090 192) (.split 1 (.stop 192 1473 899 9095) (.stop 71936 17025 481282 169220))),
(.split 3 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 23 (.stop 128 1537 6018 9347) (.stop 13952 1793 1103938 450372)),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 898 5251 135366)),
(.split 6 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 898 5251 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban12 : Removed atlas 9 1 3 := removed (C:=cv12) (by decide +kernel)
def cv13 : Cover := ⟨(.split 15 (.split 4 (.stop 960 257 7298 35269) (.split 12 (.stop 67648 2177 1987 3716) (.split 18 (.stop 3264 13185 42626 1351) (.stop 1600 6081 6024 914058)))) (.stop 17024 2689 1050946 1059780)),
(.split 14 (.stop 64 321 326 64) (.split 2 (.stop 448 1 3652 14598) (.stop 896 9089 44101 297290))),
(.split 3 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 23 (.stop 128 12929 5762 1475) (.stop 1664 14657 401795 1258500)),
(.split 18 (.stop 0 9153 6018 3459) (.stop 128 833 39682 83843)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 898 5251 135366)),
(.split 6 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 898 5251 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban13 : Removed atlas 9 2 3 := removed (C:=cv13) (by decide +kernel)
def cv14 : Cover := ⟨(.split 15 (.split 4 (.stop 960 257 7298 35269) (.split 5 (.stop 135360 29697 6530 83268) (.split 18 (.stop 171840 99201 334210 174919) (.stop 1600 6081 6024 914058)))) (.stop 17024 2689 1050946 1059780)),
(.split 14 (.stop 64 321 326 64) (.split 2 (.stop 448 1 3652 14598) (.stop 896 9089 44101 297290))),
(.split 3 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 8 (.split 2 (.stop 192 3585 23747 69124) (.stop 5440 29249 57346 310533)) (.stop 320 1409 45570 17603)),
(.split 5 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 898 5251 135366)),
(.split 15 (.stop 0 13825 7618 451) (.stop 14144 257 1589699 1064196)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 898 5251 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban14 : Removed atlas 10 2 3 := removed (C:=cv14) (by decide +kernel)
def cv15 : Cover := ⟨(.split 15 (.split 4 (.stop 960 257 7298 35269) (.split 20 (.stop 86784 20673 108165 7789767) (.stop 5504 100033 7812 292549))) (.stop 17024 2689 1050946 1059780)),
(.split 14 (.stop 64 321 326 64) (.split 2 (.stop 448 1 3652 14598) (.stop 896 9089 44101 297290))),
(.split 3 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 6 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 7 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 898 5251 135366)),
(.split 15 (.stop 0 13825 7618 451) (.stop 14144 257 1589699 1064196)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 898 5251 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban15 : Removed atlas 11 2 3 := removed (C:=cv15) (by decide +kernel)
def cv16 : Cover := ⟨(.split 4 (.stop 0 257 899 1028) (.split 11 (.split 12 (.stop 0 65 326 0) (.stop 384 129 578 3400)) (.stop 88256 447425 18180 44293))),
(.split 14 (.stop 192 321 1090 192) (.split 1 (.stop 192 1473 899 9095) (.stop 71936 17025 481282 169220))),
(.split 3 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 18 (.stop 128 1537 6018 9347) (.stop 13952 1793 1103938 450372)),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 898 5251 135366)),
(.split 8 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 898 5251 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban16 : Removed atlas 12 1 3 := removed (C:=cv16) (by decide +kernel)
def cv17 : Cover := ⟨(.split 15 (.split 20 (.stop 2560 65 139907 74437) (.stop 3072 12033 16706 200389)) (.stop 17024 2689 1050946 1059780)),
(.split 14 (.stop 64 321 326 64) (.split 2 (.stop 448 1 3652 14598) (.stop 896 9089 44101 297290))),
(.split 3 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 11 (.stop 128 385 258 707) (.split 9 (.stop 0 129 195 772) (.split 20 (.stop 12992 8577 312006 719751) (.stop 1856 577 5123 101512)))),
(.split 18 (.stop 0 9153 6018 3459) (.stop 128 833 39682 83843)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 898 5251 135366)),
(.split 8 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 898 5251 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban17 : Removed atlas 12 2 3 := removed (C:=cv17) (by decide +kernel)
def cv18 : Cover := ⟨(.split 4 (.stop 0 257 899 1028) (.split 7 (.split 6 (.split 9 (.stop 0 65 66 0) (.stop 1792 1 3523 135370)) (.stop 512 1281 1218 67656)) (.stop 146368 65729 73092 92037))),
(.split 9 (.split 0 (.stop 192 193 2690 8195) (.split 23 (.stop 14912 5505 72067 740360) (.stop 11072 43265 157570 101508))) (.stop 192 14662 8775 192)),
(.split 3 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 6 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 898 5251 135366)),
(.split 8 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 898 5251 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban18 : Removed atlas 13 0 3 := removed (C:=cv18) (by decide +kernel)
def cv19 : Cover := ⟨(.split 4 (.stop 0 257 899 1028) (.split 2 (.split 5 (.split 8 (.split 9 (.stop 0 65 66 0) (.stop 0 1793 3522 135372)) (.stop 102400 49281 2693 103815)) (.stop 3968 99265 67266 76419)) (.stop 2048 129 580 67654))),
(.split 9 (.split 2 (.stop 640 897 7426 5763) (.split 5 (.stop 8768 129 17666 426824) (.stop 88576 55041 79427 2840901))) (.stop 193 8774 14663 193)),
(.split 3 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 6 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 7 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 898 5251 135366)),
(.split 5 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 898 5251 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban19 : Removed atlas 14 3 3 := removed (C:=cv19) (by decide +kernel)
def cv20 : Cover := ⟨(.split 4 (.stop 0 257 899 1028) (.split 6 (.split 2 (.split 9 (.stop 22144 34049 39874 963) (.stop 576 1475 2693 101514)) (.stop 2048 129 581 67655)) (.stop 128 18561 11717 668231))),
(.split 9 (.split 7 (.split 0 (.stop 4352 58241 74818 1045060) (.stop 105344 14465 180034 139459)) (.stop 128 577 1666 33799)) (.stop 192 14662 8775 192)),
(.split 3 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 15 (.stop 0 5121 7682 2563) (.stop 2816 18305 927298 785988)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 898 5251 135366)),
(.split 9 (.stop 0 2049 1282 1027) (.stop 128 513 1155 33797)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 898 5251 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban20 : Removed atlas 15 0 3 := removed (C:=cv20) (by decide +kernel)
def cv21 : Cover := ⟨(.split 4 (.stop 0 257 899 1028) (.split 6 (.split 15 (.stop 20864 120449 5826 2490566) (.stop 31616 137345 5698 406213)) (.stop 128 18561 11717 668231))),
(.split 14 (.stop 192 321 1090 192) (.split 1 (.stop 192 1473 899 9095) (.stop 71936 17025 481282 169220))),
(.split 3 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 19 (.stop 0 3585 130 2243) (.stop 896 5249 1218 406213)),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 898 5251 135366)),
(.split 9 (.stop 0 2049 1282 1027) (.stop 128 513 1155 33797)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 898 5251 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban21 : Removed atlas 15 1 3 := removed (C:=cv21) (by decide +kernel)
def cv22 : Cover := ⟨(.split 4 (.stop 0 257 899 1028) (.split 5 (.split 8 (.split 9 (.stop 0 65 66 0) (.stop 576 450 5 33803)) (.stop 1280 513 1218 67658)) (.stop 2560 18945 11716 450374))),
(.split 9 (.split 2 (.stop 1024 897 3394 12867) (.split 8 (.stop 179520 26241 161794 3459140) (.stop 61184 309505 238402 2493513))) (.stop 193 8774 14663 193)),
(.split 3 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 9 (.stop 0 2049 1282 1027) (.stop 512 129 1154 33797)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 898 5251 135366)),
(.split 18 (.stop 0 4609 6466 1219) (.stop 1856 769 176578 30852)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 898 5251 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban22 : Removed atlas 16 0 3 := removed (C:=cv22) (by decide +kernel)
def cv23 : Cover := ⟨(.split 4 (.stop 0 257 899 1028) (.split 5 (.split 12 (.stop 235456 20545 2434 7684) (.stop 7808 1025 582 36168)) (.stop 2560 18945 11716 450374))),
(.split 14 (.stop 192 321 1090 192) (.split 1 (.stop 192 1473 899 9095) (.stop 71936 17025 481282 169220))),
(.split 3 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 18 (.stop 128 1537 6018 9347) (.stop 13952 1793 1103938 450372)),
(.split 9 (.stop 0 2049 1282 1027) (.stop 512 129 1154 33797)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 898 5251 135366)),
(.split 11 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 898 5251 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban23 : Removed atlas 16 1 3 := removed (C:=cv23) (by decide +kernel)
def cv24 : Cover := ⟨(.split 15 (.split 4 (.stop 960 257 7298 35269) (.split 5 (.split 18 (.stop 233152 473921 22658 362885) (.stop 1472 4673 18178 831113)) (.stop 26496 38529 7364 19526))) (.stop 17024 2689 1050946 1059780)),
(.split 14 (.stop 64 321 326 64) (.split 2 (.stop 448 1 3652 14598) (.stop 896 9089 44101 297290))),
(.split 3 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 5 (.stop 128 2497 834 5891) (.split 6 (.stop 704 129 16131 23492) (.stop 1856 577 1666 33796))),
(.split 9 (.stop 0 2049 1282 1027) (.stop 512 129 1154 33797)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 898 5251 135366)),
(.split 15 (.stop 0 13825 7618 451) (.stop 14144 257 1589699 1064196)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 898 5251 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban24 : Removed atlas 16 2 3 := removed (C:=cv24) (by decide +kernel)
def cv25 : Cover := ⟨(.split 4 (.stop 0 257 899 1028) (.split 18 (.split 7 (.stop 13824 961 5826 186886) (.stop 65600 282881 147650 33796)) (.stop 319040 29249 204036 806917))),
(.split 0 (.stop 192 385 5634 2755) (.split 1 (.stop 10048 897 2434 135365) (.split 9 (.stop 2880 129 1538 8773) (.split 2 (.stop 192 69 327 192) (.stop 22656 121345 38147 105221))))),
(.split 3 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 8 (.stop 128 449 2498 2051) (.stop 128 1409 41154 26436)),
(.split 18 (.stop 0 6145 5762 1156) (.stop 256 65 10243 29380)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 898 5251 135366)),
(.split 6 (.stop 0 2945 1538 260) (.stop 1344 129 42627 52932)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 898 5251 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban25 : Removed atlas 18 0 3 := removed (C:=cv25) (by decide +kernel)
def cv26 : Cover := ⟨(.split 20 (.stop 0 1601 66 3331) (.split 12 (.stop 100032 1 3842 185414) (.stop 512 1 1093 1863))),
(.split 14 (.stop 192 321 1090 192) (.split 1 (.stop 192 1473 899 9095) (.stop 71936 17025 481282 169220))),
(.split 3 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 8 (.stop 128 449 2498 2051) (.stop 128 1409 41154 26436)),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 898 5251 135366)),
(.split 6 (.stop 0 2945 1538 260) (.stop 1344 129 42627 52932)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 898 5251 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban26 : Removed atlas 18 1 3 := removed (C:=cv26) (by decide +kernel)
def cv27 : Cover := ⟨(.split 4 (.stop 0 257 899 1028) (.split 5 (.stop 135360 10561 68995 21508) (.split 12 (.stop 3937536 322753 36738 83843) (.stop 7808 1025 583 36169)))),
(.split 14 (.stop 192 321 1090 192) (.split 1 (.stop 192 1473 899 9095) (.stop 71936 17025 481282 169220))),
(.split 3 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 18 (.stop 128 1537 6018 9347) (.stop 13952 1793 1103938 450372)),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 898 5251 135366)),
(.split 5 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 898 5251 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban27 : Removed atlas 19 1 3 := removed (C:=cv27) (by decide +kernel)
def cv28 : Cover := ⟨(.split 4 (.stop 0 257 899 1028) (.split 7 (.split 5 (.stop 150720 24513 102274 2691) (.split 6 (.stop 512 1089 3075 33801) (.stop 0 322 452 0))) (.stop 1 68 73 1))),
(.split 0 (.stop 192 385 5634 2755) (.split 1 (.stop 10048 897 2434 135365) (.split 9 (.stop 135360 54657 80450 3971) (.split 2 (.stop 192 69 327 192) (.stop 256 3969 1413 77966))))),
(.split 3 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 6 (.split 9 (.stop 1024 1281 19074 1411) (.stop 128 2945 1475 135368)) (.stop 320 1409 17602 45571)),
(.split 6 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 898 5251 135366)),
(.split 7 (.stop 0 129 1026 516) (.split 4 (.stop 8768 15105 10626 403269) (.stop 2112 131842 4995 135365))),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 898 5251 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban28 : Removed atlas 20 3 3 := removed (C:=cv28) (by decide +kernel)
def cv29 : Cover := ⟨(.split 4 (.stop 0 257 899 1028) (.split 5 (.stop 47040 2433 19459 615237) (.split 6 (.stop 219200 4097 9730 135364) (.split 7 (.stop 192 65 323 192) (.stop 32896 61825 23618 67657))))),
(.split 0 (.stop 192 385 5634 2755) (.split 1 (.stop 10048 897 2434 135365) (.split 7 (.stop 67648 44545 6146 1475) (.stop 14656 321 13188 36743)))),
(.split 3 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 2 (.stop 0 1153 1026 1731) (.split 9 (.stop 2560 513 44611 25220) (.stop 5376 5505 134979 135365))),
(.split 6 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 898 5251 135366)),
(.split 8 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 898 5251 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban29 : Removed atlas 21 3 3 := removed (C:=cv29) (by decide +kernel)
def cv30 : Cover := ⟨(.split 4 (.stop 0 257 899 1028) (.split 2 (.split 5 (.stop 33792 14465 14978 3715) (.split 7 (.split 6 (.stop 1152 2433 1090 33802) (.stop 0 450 323 0)) (.stop 18816 72065 4419 67656))) (.stop 2048 129 580 67654))),
(.split 0 (.stop 192 385 5634 2755) (.split 1 (.stop 10048 897 2434 135365) (.split 9 (.stop 2880 129 1538 8777) (.split 2 (.stop 192 69 327 192) (.stop 13056 47489 8322 47621))))),
(.split 3 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 7 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 898 5251 135366)),
(.split 5 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 898 5251 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban30 : Removed atlas 22 0 3 := removed (C:=cv30) (by decide +kernel)
def cv31 : Cover := ⟨(.split 4 (.stop 0 257 899 1028) (.split 11 (.split 6 (.stop 8448 89217 1474 352135) (.stop 17024 2945 191298 638791)) (.stop 88256 447425 18180 44293))),
(.split 14 (.stop 192 321 1090 192) (.split 1 (.stop 192 1473 899 9095) (.stop 71936 17025 481282 169220))),
(.split 3 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 18 (.stop 128 1537 6018 9347) (.stop 13952 1793 1103938 450372)),
(.split 7 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 898 5251 135366)),
(.split 5 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 898 5251 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban31 : Removed atlas 22 1 3 := removed (C:=cv31) (by decide +kernel)
def cv32 : Cover := ⟨(.split 4 (.stop 0 257 707 1220) (.split 19 (.split 6 (.split 18 (.stop 75968 225153 7938 971463) (.stop 704 1 1926 67656)) (.stop 658304 16257 272706 270276)) (.stop 256 257 450 2247))),
(.split 15 (.split 7 (.stop 15552 3009 147970 350851) (.split 2 (.stop 452928 194177 65154 183107) (.stop 43648 204417 214850 3576901))) (.stop 4544 1793 26435 322311)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 2 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 9 (.stop 0 2241 2434 259) (.stop 3968 2177 1218 135366)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 3970 2179 135366)),
(.split 9 (.stop 0 3009 2818 259) (.stop 3968 2177 1218 135366)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 3970 2179 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban32 : Removed atlas 23 0 3 := removed (C:=cv32) (by decide +kernel)
def cv33 : Cover := ⟨(.split 4 (.stop 0 257 707 1220) (.split 12 (.stop 67648 1281 1218 4995) (.split 9 (.stop 64 65 1415 2056) (.stop 12032 6657 3778 135365)))),
(.split 14 (.stop 64 321 326 64) (.split 6 (.stop 1664 961 11524 39305) (.stop 4608 9345 136837 440071))),
(.split 23 (.stop 128 6017 1538 9348) (.stop 2560 513 164803 49988)),
(.split 2 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 9 (.stop 0 2241 2434 259) (.stop 3968 2177 1218 135366)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 3970 2179 135366)),
(.split 9 (.stop 0 3009 2818 259) (.stop 3968 2177 1218 135366)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 3970 2179 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban33 : Removed atlas 23 2 3 := removed (C:=cv33) (by decide +kernel)
def cv34 : Cover := ⟨(.split 4 (.stop 0 257 707 1220) (.split 8 (.stop 67648 6401 21699 25604) (.split 7 (.stop 3008 385 898 67655) (.stop 1920 129 2242 67657)))),
(.split 9 (.split 0 (.stop 704 257 5634 19077) (.stop 896 65 1218 3587)) (.stop 193 14660 8773 193)),
(.split 6 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 2 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 5 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 3970 2179 135366)),
(.split 7 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 3970 2179 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban34 : Removed atlas 25 3 3 := removed (C:=cv34) (by decide +kernel)
def cv35 : Cover := ⟨(.split 4 (.stop 0 257 707 1220) (.split 7 (.stop 67648 4481 4546 41987) (.split 8 (.stop 3008 385 898 67656) (.stop 1920 129 2242 67656)))),
(.split 9 (.split 20 (.stop 4800 15553 186498 11267) (.stop 27200 11777 11714 2006280)) (.stop 192 8772 14661 192)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 2 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 8 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 3970 2179 135366)),
(.split 6 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 3970 2179 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban35 : Removed atlas 26 0 3 := removed (C:=cv35) (by decide +kernel)
def cv36 : Cover := ⟨(.split 4 (.stop 0 257 707 1220) (.split 5 (.split 8 (.stop 21056 17345 514 12164) (.stop 1280 513 1218 67655)) (.stop 19328 229377 91205 6921287))),
(.split 9 (.split 0 (.stop 1472 257 12930 34053) (.stop 114560 2753 160386 1232005)) (.stop 193 14660 8773 193)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 2 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 15 (.stop 0 2241 2562 3843) (.stop 896 4801 1020034 869891)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 3970 2179 135366)),
(.split 8 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 3970 2179 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban36 : Removed atlas 27 0 3 := removed (C:=cv36) (by decide +kernel)
def cv37 : Cover := ⟨(.split 4 (.stop 0 257 707 1220) (.split 5 (.split 8 (.stop 21056 17345 514 12164) (.stop 1280 513 1218 67655)) (.stop 19328 229377 91205 6921287))),
(.split 14 (.stop 192 321 1090 192) (.split 1 (.stop 3392 1281 14851 80197) (.stop 14144 257 176578 354699))),
(.split 5 (.stop 0 897 130 1923) (.split 6 (.stop 704 129 23491 16132) (.stop 1856 577 1666 33797))),
(.split 2 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 3970 2179 135366)),
(.split 8 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 3970 2179 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban37 : Removed atlas 27 1 3 := removed (C:=cv37) (by decide +kernel)
def cv38 : Cover := ⟨(.split 4 (.stop 0 257 707 1220) (.split 6 (.split 7 (.stop 49728 73665 2690 41605) (.stop 1280 513 1218 67656)) (.stop 512 223617 91204 8493382))),
(.split 14 (.stop 64 321 326 64) (.split 9 (.stop 704 577 2051 1924) (.stop 192 2885 14665 192))),
(.split 19 (.stop 0 897 2818 2243) (.stop 1216 3970 2179 406212)),
(.split 2 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 7 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 3970 2179 135366)),
(.split 15 (.stop 0 8321 3010 196) (.stop 13376 4481 1271747 507780)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 3970 2179 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban38 : Removed atlas 28 2 3 := removed (C:=cv38) (by decide +kernel)
def cv39 : Cover := ⟨(.split 4 (.stop 0 257 707 1220) (.split 6 (.stop 67648 5121 1475 42500) (.split 15 (.stop 178112 55873 352258 44035) (.stop 1856 9665 869896 569609)))),
(.split 15 (.split 19 (.split 1 (.stop 1664 9665 7426 406211) (.stop 1664 129 962 323)) (.stop 5632 11649 6723 1218758)) (.stop 4544 1793 26435 322311)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 2 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 15 (.stop 0 2241 2562 3843) (.stop 896 4801 1020034 869891)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 3970 2179 135366)),
(.split 15 (.stop 0 3521 3202 3843) (.stop 896 4801 419458 569603)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 3970 2179 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban39 : Removed atlas 29 0 3 := removed (C:=cv39) (by decide +kernel)
def cv40 : Cover := ⟨(.split 4 (.stop 0 257 707 1220) (.split 6 (.stop 67648 5121 1475 42500) (.split 11 (.split 12 (.stop 0 65 328 0) (.stop 12096 129 4226 1667)) (.stop 21056 290881 8578 36998)))),
(.split 14 (.stop 192 321 1090 192) (.split 1 (.stop 3392 1281 14851 80197) (.stop 14144 257 176578 354699))),
(.split 7 (.stop 0 321 1667 4) (.split 1 (.stop 2944 1153 45315 42820) (.stop 3584 74753 79427 155972))),
(.split 2 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 3970 2179 135366)),
(.split 11 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 3970 2179 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban40 : Removed atlas 29 1 3 := removed (C:=cv40) (by decide +kernel)
def cv41 : Cover := ⟨(.split 4 (.stop 0 257 707 1220) (.split 19 (.split 8 (.stop 375296 51713 9538 6429639) (.split 15 (.split 6 (.stop 102848 8193 62978 34823) (.stop 55872 324993 159682 71302)) (.stop 1472 45697 189826 10532105))) (.stop 256 257 450 2247))),
(.split 15 (.split 19 (.split 1 (.stop 1664 9665 7426 406211) (.stop 1664 129 962 323)) (.stop 5632 11649 6723 1218758)) (.stop 4544 1793 26435 322311)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 2 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 15 (.stop 0 2241 2562 3843) (.stop 896 4801 1020034 869891)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 3970 2179 135366)),
(.split 15 (.stop 0 3521 3202 3843) (.stop 896 4801 419458 569603)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 3970 2179 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban41 : Removed atlas 30 0 3 := removed (C:=cv41) (by decide +kernel)
def cv42 : Cover := ⟨(.split 4 (.stop 0 257 707 1220) (.split 11 (.split 12 (.stop 0 65 326 0) (.stop 384 129 578 3400)) (.stop 17600 82369 9348 1669))),
(.split 23 (.stop 192 2561 8578 4804) (.stop 14528 1025 295810 741828)),
(.split 12 (.stop 0 129 2 195) (.split 9 (.stop 256 513 2563 5060) (.stop 27008 897 135365 353222))),
(.split 2 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 3970 2179 135366)),
(.split 11 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 3970 2179 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban42 : Removed atlas 30 1 3 := removed (C:=cv42) (by decide +kernel)
def cv43 : Cover := ⟨(.split 4 (.stop 0 257 707 1220) (.split 11 (.split 12 (.stop 0 65 326 0) (.stop 384 129 578 3400)) (.stop 17600 82369 9348 1669))),
(.split 14 (.stop 192 321 1090 192) (.split 1 (.stop 3392 1281 14851 80197) (.stop 14144 257 176578 354699))),
(.split 18 (.stop 128 5633 1922 10500) (.stop 128 833 13186 70595)),
(.split 2 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 3970 2179 135366)),
(.split 6 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 3970 2179 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban43 : Removed atlas 31 1 3 := removed (C:=cv43) (by decide +kernel)
def cv44 : Cover := ⟨(.split 4 (.stop 0 257 707 1220) (.split 19 (.split 5 (.stop 304640 53761 74818 120516) (.split 15 (.split 18 (.stop 0 65 68 0) (.stop 0 450 1096 0)) (.stop 1856 9665 869897 569610))) (.stop 256 257 450 2247))),
(.split 15 (.split 19 (.split 1 (.stop 1664 9665 7426 406211) (.stop 1664 129 962 323)) (.stop 5632 11649 6723 1218758)) (.stop 4544 1793 26435 322311)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 2 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 5 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 3970 2179 135366)),
(.split 15 (.stop 0 3521 3202 3843) (.stop 896 4801 419458 569603)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 3970 2179 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban44 : Removed atlas 32 0 3 := removed (C:=cv44) (by decide +kernel)
def cv45 : Cover := ⟨(.split 4 (.stop 0 257 707 1220) (.split 24 (.split 7 (.stop 256 1 7622 3527) (.split 23 (.split 20 (.stop 0 65 68 0) (.stop 1856 2945 50818 101508)) (.stop 704 1 1927 67657))) (.stop 256 257 450 2247))),
(.split 20 (.split 24 (.split 1 (.stop 1664 9665 7426 406211) (.stop 1664 129 962 323)) (.stop 5632 11649 6723 1218758)) (.stop 4544 1793 26435 322311)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 2 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 7 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 3970 2179 135366)),
(.split 19 (.stop 0 5313 8578 4739) (.stop 896 5249 1218 406215)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 3970 2179 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban45 : Removed atlas 33 0 3 := removed (C:=cv45) (by decide +kernel)
def cv46 : Cover := ⟨(.split 4 (.stop 0 257 707 1220) (.split 11 (.split 12 (.stop 0 65 326 0) (.stop 384 129 578 3400)) (.stop 17600 82369 9348 1669))),
(.split 14 (.stop 192 321 1090 192) (.split 1 (.stop 3392 1281 14851 80197) (.stop 14144 257 176578 354699))),
(.split 5 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 2 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 3970 2179 135366)),
(.split 8 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 3970 2179 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban46 : Removed atlas 34 1 3 := removed (C:=cv46) (by decide +kernel)
def cv47 : Cover := ⟨(.split 4 (.stop 0 257 707 1220) (.split 3 (.split 6 (.split 7 (.split 9 (.stop 0 65 66 0) (.stop 1792 1 3523 135371)) (.stop 102400 49281 2692 103814)) (.stop 3968 99265 67266 76420)) (.stop 2048 129 581 67655))),
(.split 9 (.split 3 (.stop 640 897 5762 7427) (.split 6 (.stop 8768 129 17666 426824) (.stop 88576 55041 79427 2840902))) (.stop 192 14662 8775 192)),
(.split 5 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 2 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 6 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 3970 2179 135366)),
(.split 8 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 3970 2179 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban47 : Removed atlas 35 3 3 := removed (C:=cv47) (by decide +kernel)
def cv48 : Cover := ⟨(.split 4 (.stop 0 257 707 1220) (.split 8 (.split 5 (.split 9 (.stop 0 65 66 0) (.stop 0 1793 3522 135371)) (.stop 512 1281 1218 67655)) (.stop 146368 65729 92036 73093))),
(.split 14 (.stop 64 321 326 64) (.split 9 (.stop 512 65 3332 13577) (.stop 193 8778 14667 193))),
(.split 17 (.stop 0 4737 1282 4547) (.split 23 (.stop 4352 193 331139 260484) (.stop 128 578 35269 128))),
(.split 2 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 7 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 3970 2179 135366)),
(.split 5 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 3970 2179 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban48 : Removed atlas 36 2 3 := removed (C:=cv48) (by decide +kernel)
def cv49 : Cover := ⟨(.split 4 (.stop 0 257 707 1220) (.split 6 (.split 18 (.stop 896 5761 194 97478) (.stop 704 1 1925 67655)) (.stop 2560 18945 11717 450375))),
(.split 9 (.split 19 (.stop 1024 2817 38722 10307) (.stop 5632 11649 6723 1218758)) (.stop 192 14662 8775 192)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 2 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 15 (.stop 0 2241 2562 3843) (.stop 896 4801 1020034 869891)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 3970 2179 135366)),
(.split 9 (.stop 0 2049 1282 1027) (.stop 128 513 1155 33797)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 3970 2179 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban49 : Removed atlas 37 0 3 := removed (C:=cv49) (by decide +kernel)
def cv50 : Cover := ⟨(.split 4 (.stop 0 257 707 1220) (.split 6 (.split 20 (.stop 896 5761 194 120518) (.stop 1 325 8391 1)) (.stop 2560 18945 11717 450375))),
(.split 14 (.stop 192 321 1090 192) (.split 1 (.stop 3392 1281 14851 80197) (.stop 14144 257 176578 354699))),
(.split 5 (.stop 0 961 1474 259) (.split 6 (.stop 2112 2817 514 135366) (.stop 1664 577 1858 33796))),
(.split 2 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 3970 2179 135366)),
(.split 9 (.stop 0 2049 1282 1027) (.stop 128 513 1155 33797)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 3970 2179 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban50 : Removed atlas 37 1 3 := removed (C:=cv50) (by decide +kernel)
def cv51 : Cover := ⟨(.split 4 (.stop 0 257 707 1220) (.split 6 (.split 7 (.split 9 (.stop 0 65 66 0) (.stop 576 1475 2693 101514)) (.stop 1280 513 1218 67657)) (.stop 2560 18945 11717 450375))),
(.split 14 (.stop 64 321 326 64) (.split 7 (.stop 64 1 1156 3654) (.stop 192 1537 14659 19079))),
(.split 5 (.stop 0 961 1474 259) (.split 6 (.stop 2112 2817 514 135366) (.stop 1664 577 1858 33796))),
(.split 2 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 6 (.stop 0 4993 3010 195) (.split 19 (.stop 1216 1665 46020 65797) (.stop 896 25026 89733 588743))),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 3970 2179 135366)),
(.split 9 (.stop 0 2049 1282 1027) (.stop 128 513 1155 33797)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 3970 2179 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban51 : Removed atlas 37 2 3 := removed (C:=cv51) (by decide +kernel)
def cv52 : Cover := ⟨(.split 4 (.stop 0 257 707 1220) (.split 11 (.split 8 (.stop 9600 28609 2754 271751) (.stop 1280 5633 76482 73543)) (.stop 17600 82369 9348 1669))),
(.split 14 (.stop 192 321 1090 192) (.split 1 (.stop 3392 1281 14851 80197) (.stop 14144 257 176578 354699))),
(.split 7 (.stop 128 449 2498 2051) (.stop 128 1409 41154 26436)),
(.split 2 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 5 (.stop 0 2945 1538 260) (.stop 1344 129 42627 52932)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 3970 2179 135366)),
(.split 11 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 3970 2179 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban52 : Removed atlas 39 1 3 := removed (C:=cv52) (by decide +kernel)
def cv53 : Cover := ⟨(.split 4 (.stop 0 257 707 1220) (.split 23 (.split 7 (.stop 136064 31681 41155 4370310) (.stop 56000 246017 134594 33796)) (.stop 390464 33089 942468 310405))),
(.split 15 (.split 9 (.stop 3840 385 85698 57539) (.split 3 (.stop 525504 11649 280706 83909) (.stop 6656 119937 89733 1396872))) (.stop 4544 1793 26435 322311)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 2 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 15 (.stop 0 2241 2562 3843) (.stop 896 4801 1020034 869891)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 3970 2179 135366)),
(.split 6 (.stop 0 2945 1538 260) (.stop 1344 129 42627 52932)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 3970 2179 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban53 : Removed atlas 40 0 3 := removed (C:=cv53) (by decide +kernel)
def cv54 : Cover := ⟨(.split 20 (.stop 0 1601 66 3331) (.split 12 (.stop 100032 1 3842 185414) (.stop 512 1 1093 1863))),
(.split 14 (.stop 192 321 1090 192) (.split 1 (.stop 3392 1281 14851 80197) (.stop 14144 257 176578 354699))),
(.split 12 (.stop 0 129 2 195) (.split 9 (.stop 0 129 771 196) (.split 20 (.stop 22592 8577 518086 763912) (.stop 1856 577 5124 101513)))),
(.split 2 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 3970 2179 135366)),
(.split 6 (.stop 0 2945 1538 260) (.stop 1344 129 42627 52932)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 3970 2179 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban54 : Removed atlas 40 1 3 := removed (C:=cv54) (by decide +kernel)
def cv55 : Cover := ⟨(.split 4 (.stop 0 257 707 1220) (.split 8 (.split 5 (.stop 54656 60673 26434 431238) (.split 6 (.stop 3136 2433 1154 135369) (.stop 128 66 452 128))) (.stop 1 69 72 1))),
(.split 0 (.stop 192 2049 898 4292) (.split 1 (.stop 1856 577 514 33795) (.split 9 (.stop 135360 3969 80450 54659) (.split 2 (.stop 192 69 327 192) (.stop 896 17665 4356 369422))))),
(.split 5 (.split 9 (.stop 1024 1281 19074 1411) (.stop 2944 129 1474 135368)) (.stop 320 1409 17602 45571)),
(.split 2 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 7 (.stop 0 2945 1282 132) (.split 4 (.stop 5568 3969 141828 67269) (.stop 2112 2818 134019 135365))),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 3970 2179 135366)),
(.split 5 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 3970 2179 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban55 : Removed atlas 41 3 3 := removed (C:=cv55) (by decide +kernel)
def cv56 : Cover := ⟨(.split 4 (.stop 0 257 707 1220) (.split 6 (.stop 135360 10561 10883 79620) (.split 11 (.split 5 (.stop 1408 27905 6850 306120) (.stop 6912 257 67650 3011)) (.stop 1409 322 17610 1409)))),
(.split 14 (.stop 192 321 1090 192) (.split 1 (.stop 3392 1281 14851 80197) (.stop 14144 257 176578 354699))),
(.split 20 (.stop 0 2049 4098 451) (.stop 1664 14657 401794 1258501)),
(.split 2 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 6 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 3970 2179 135366)),
(.split 11 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 3970 2179 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban56 : Removed atlas 42 1 3 := removed (C:=cv56) (by decide +kernel)
def cv57 : Cover := ⟨(.split 4 (.stop 0 257 707 1220) (.split 6 (.stop 5824 129 2436 85318) (.split 5 (.stop 219200 4097 9730 135363) (.split 7 (.stop 192 321 67 192) (.stop 80256 167041 108100 203080))))),
(.split 0 (.stop 192 2049 898 4292) (.split 9 (.stop 704 65 16387 10500) (.split 1 (.stop 135360 30465 49282 42820) (.split 2 (.stop 192 65 327 192) (.stop 21888 196225 26690 203078))))),
(.split 3 (.stop 0 1153 1026 1731) (.split 9 (.stop 2560 513 44611 25220) (.stop 5504 5377 134978 135365))),
(.split 2 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 7 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 3970 2179 135366)),
(.split 5 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 3970 2179 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban57 : Removed atlas 44 3 3 := removed (C:=cv57) (by decide +kernel)
def cv58 : Cover := ⟨(.split 18 (.split 4 (.stop 2560 1217 94146 22020) (.split 11 (.stop 67648 1473 4226 2179) (.split 15 (.stop 3264 13185 42626 1351) (.stop 1600 6081 6024 914059)))) (.stop 17024 2689 1059779 1050949)),
(.split 14 (.stop 192 321 1090 192) (.split 0 (.stop 704 2049 1922 579) (.stop 256 4865 14658 144203))),
(.split 6 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 0 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 4 (.stop 0 2241 2434 259) (.stop 3968 2177 1218 135366)),
(.split 18 (.stop 0 13825 7618 451) (.stop 14144 257 1589699 1064196)),
(.split 4 (.stop 0 3009 2818 259) (.stop 3968 2177 1218 135366)),
(.split 15 (.stop 0 9153 6018 3459) (.stop 128 833 39682 83843))⟩
set_option maxHeartbeats 1200000 in
theorem ban58 : Removed atlas 45 1 3 := removed (C:=cv58) (by decide +kernel)
def cv59 : Cover := ⟨(.split 4 (.stop 0 705 1218 259) (.split 12 (.split 11 (.stop 0 65 329 0) (.stop 384 129 578 3401)) (.stop 88256 447425 44290 18179))),
(.split 14 (.stop 64 321 326 64) (.split 1 (.stop 1664 961 11524 39305) (.stop 4608 9345 136837 440071))),
(.split 6 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 0 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 4 (.stop 0 2241 2434 259) (.stop 3968 2177 1218 135366)),
(.split 12 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 4 (.stop 0 3009 2818 259) (.stop 3968 2177 1218 135366)),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban59 : Removed atlas 45 2 3 := removed (C:=cv59) (by decide +kernel)
def cv60 : Cover := ⟨(.split 4 (.stop 0 705 1218 259) (.split 1 (.split 5 (.split 8 (.split 9 (.stop 0 65 66 0) (.stop 0 1793 3522 135373)) (.stop 102400 49281 103812 2694)) (.stop 3968 99265 67266 76422)) (.stop 2048 129 579 67657))),
(.split 9 (.split 1 (.stop 1152 385 12418 771) (.split 5 (.stop 8768 129 17666 426825) (.stop 182336 83585 11715 4261382))) (.stop 193 14660 8773 193)),
(.split 6 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 0 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 4 (.stop 0 2241 2434 259) (.stop 3968 2177 1218 135366)),
(.split 5 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 4 (.stop 0 3009 2818 259) (.stop 3968 2177 1218 135366)),
(.split 7 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853))⟩
set_option maxHeartbeats 1200000 in
theorem ban60 : Removed atlas 46 3 3 := removed (C:=cv60) (by decide +kernel)
def cv61 : Cover := ⟨(.split 4 (.stop 0 705 1218 259) (.split 7 (.split 6 (.split 9 (.stop 0 65 66 0) (.stop 1792 1 3523 135373)) (.stop 512 1281 1218 67657)) (.stop 146368 65729 92034 73091))),
(.split 9 (.split 0 (.stop 0 1 386 131) (.split 7 (.stop 77504 3201 49026 1603) (.stop 243968 297217 79426 7845706))) (.stop 192 8772 14661 192)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 0 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 4 (.stop 0 2241 2434 259) (.stop 3968 2177 1218 135366)),
(.split 8 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 4 (.stop 0 3009 2818 259) (.stop 3968 2177 1218 135366)),
(.split 6 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284))⟩
set_option maxHeartbeats 1200000 in
theorem ban61 : Removed atlas 47 0 3 := removed (C:=cv61) (by decide +kernel)
def cv62 : Cover := ⟨(.split 4 (.stop 0 705 1218 259) (.split 5 (.split 8 (.split 9 (.stop 0 65 66 0) (.stop 576 450 5 33804)) (.stop 1280 513 1218 67655)) (.stop 2560 18945 11715 450377))),
(.split 9 (.split 1 (.stop 384 129 3394 1604) (.split 8 (.stop 136832 2113 51202 1729541) (.stop 61184 309505 238402 2493514))) (.stop 193 14660 8773 193)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 0 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 4 (.stop 0 2241 2434 259) (.stop 3968 2177 1218 135366)),
(.split 23 (.stop 0 4609 6466 1219) (.stop 1856 769 176578 30852)),
(.split 4 (.stop 0 3009 2818 259) (.stop 3968 2177 1218 135366)),
(.split 9 (.stop 0 2049 1282 1027) (.stop 512 129 1154 33797))⟩
set_option maxHeartbeats 1200000 in
theorem ban62 : Removed atlas 48 0 3 := removed (C:=cv62) (by decide +kernel)
def cv63 : Cover := ⟨(.split 18 (.split 4 (.stop 2560 1217 94146 22020) (.split 5 (.split 15 (.stop 79552 135361 106882 22659) (.stop 1472 4673 18178 831114)) (.stop 27904 38209 5506 22854))) (.stop 17024 2689 1059779 1050949)),
(.split 14 (.stop 192 321 1090 192) (.split 0 (.stop 704 2049 1922 579) (.stop 256 4865 14658 144203))),
(.split 5 (.stop 0 897 130 1923) (.split 6 (.stop 704 129 23491 16132) (.stop 1856 577 1666 33797))),
(.split 0 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 4 (.stop 0 2241 2434 259) (.stop 3968 2177 1218 135366)),
(.split 18 (.stop 0 13825 7618 451) (.stop 14144 257 1589699 1064196)),
(.split 4 (.stop 0 3009 2818 259) (.stop 3968 2177 1218 135366)),
(.split 9 (.stop 0 2049 1282 1027) (.stop 512 129 1154 33797))⟩
set_option maxHeartbeats 1200000 in
theorem ban63 : Removed atlas 48 1 3 := removed (C:=cv63) (by decide +kernel)
def cv64 : Cover := ⟨(.split 4 (.stop 0 705 1218 259) (.split 5 (.split 11 (.stop 3532736 579905 56962 116996) (.stop 7808 1025 579 36169)) (.stop 2560 18945 11715 450377))),
(.split 14 (.stop 64 321 326 64) (.split 1 (.stop 1664 961 11524 39305) (.stop 4608 9345 136837 440071))),
(.split 23 (.stop 128 6017 1538 9348) (.stop 2560 513 164803 49988)),
(.split 0 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 4 (.stop 0 2241 2434 259) (.stop 3968 2177 1218 135366)),
(.split 12 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 4 (.stop 0 3009 2818 259) (.stop 3968 2177 1218 135366)),
(.split 9 (.stop 0 2049 1282 1027) (.stop 512 129 1154 33797))⟩
set_option maxHeartbeats 1200000 in
theorem ban64 : Removed atlas 48 2 3 := removed (C:=cv64) (by decide +kernel)
def cv65 : Cover := ⟨(.split 4 (.stop 0 705 1218 259) (.split 6 (.split 1 (.split 9 (.stop 7936 9345 11202 963) (.stop 576 1475 2693 101517)) (.stop 2048 129 580 67658)) (.stop 128 18561 11714 668232))),
(.split 9 (.split 7 (.split 0 (.stop 10240 36801 31362 456259) (.stop 17472 48897 128002 1261444)) (.stop 128 577 1666 33800)) (.stop 192 8772 14661 192)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 0 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 4 (.stop 0 2241 2434 259) (.stop 3968 2177 1218 135366)),
(.split 9 (.stop 0 2049 1282 1027) (.stop 128 513 1155 33797)),
(.split 4 (.stop 0 3009 2818 259) (.stop 3968 2177 1218 135366)),
(.split 20 (.stop 0 9857 4674 452) (.stop 0 11715 14660 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban65 : Removed atlas 49 0 3 := removed (C:=cv65) (by decide +kernel)
def cv66 : Cover := ⟨(.split 4 (.stop 0 705 1218 259) (.split 6 (.split 18 (.stop 24576 155905 5826 3538633) (.stop 31616 137345 5698 406212)) (.stop 128 18561 11714 668232))),
(.split 14 (.stop 64 321 326 64) (.split 1 (.stop 1664 961 11524 39305) (.stop 4608 9345 136837 440071))),
(.split 19 (.stop 0 897 2818 2243) (.stop 1216 3970 2179 406212)),
(.split 0 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 4 (.stop 0 2241 2434 259) (.stop 3968 2177 1218 135366)),
(.split 9 (.stop 0 2049 1282 1027) (.stop 128 513 1155 33797)),
(.split 4 (.stop 0 3009 2818 259) (.stop 3968 2177 1218 135366)),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban66 : Removed atlas 49 2 3 := removed (C:=cv66) (by decide +kernel)
def cv67 : Cover := ⟨(.split 4 (.stop 0 705 1218 259) (.split 1 (.split 6 (.split 8 (.stop 112640 15041 36994 65734) (.split 7 (.stop 1152 1089 2435 33803) (.stop 0 322 452 0))) (.stop 1408 5121 4995 133)) (.stop 2048 129 579 67657))),
(.split 2 (.stop 192 2049 2178 3012) (.split 3 (.stop 1856 577 514 33797) (.split 9 (.stop 129472 81537 137987 3774154) (.split 0 (.stop 192 69 327 192) (.stop 33984 92097 31618 68995))))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 0 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 4 (.stop 0 2241 2434 259) (.stop 3968 2177 1218 135366)),
(.split 8 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187)),
(.split 4 (.stop 0 3009 2818 259) (.stop 3968 2177 1218 135366)),
(.split 6 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612))⟩
set_option maxHeartbeats 1200000 in
theorem ban67 : Removed atlas 50 0 3 := removed (C:=cv67) (by decide +kernel)
def cv68 : Cover := ⟨(.split 4 (.stop 0 705 1218 259) (.split 12 (.split 7 (.stop 1536 3969 450 43656) (.stop 17024 2945 191298 638794)) (.stop 88256 447425 44290 18179))),
(.split 14 (.stop 64 321 326 64) (.split 1 (.stop 1664 961 11524 39305) (.stop 4608 9345 136837 440071))),
(.split 18 (.stop 128 6017 1538 9348) (.stop 2560 513 164803 49988)),
(.split 0 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 4 (.stop 0 2241 2434 259) (.stop 3968 2177 1218 135366)),
(.split 8 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187)),
(.split 4 (.stop 0 3009 2818 259) (.stop 3968 2177 1218 135366)),
(.split 6 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612))⟩
set_option maxHeartbeats 1200000 in
theorem ban68 : Removed atlas 50 2 3 := removed (C:=cv68) (by decide +kernel)
def cv69 : Cover := ⟨(.split 4 (.stop 0 705 1218 259) (.split 8 (.stop 29376 2433 10370 494536) (.split 6 (.split 7 (.stop 49856 9729 8322 33798) (.stop 0 450 323 0)) (.stop 9216 85505 23619 67652)))),
(.split 2 (.stop 192 2049 2178 3012) (.split 9 (.stop 7744 3777 108035 168968) (.split 0 (.split 3 (.stop 169024 24641 37506 100485) (.stop 0 450 327 0)) (.stop 10944 19905 9730 13315)))),
(.split 1 (.stop 128 4993 1794 5315) (.split 9 (.stop 2560 513 25219 44612) (.stop 129536 5377 10946 135365))),
(.split 0 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 4 (.stop 0 2241 2434 259) (.stop 3968 2177 1218 135366)),
(.split 5 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612)),
(.split 4 (.stop 0 3009 2818 259) (.stop 3968 2177 1218 135366)),
(.split 7 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187))⟩
set_option maxHeartbeats 1200000 in
theorem ban69 : Removed atlas 51 3 3 := removed (C:=cv69) (by decide +kernel)
def cv70 : Cover := ⟨(.split 4 (.stop 0 705 1218 259) (.split 6 (.split 7 (.stop 1280 193 194 21254) (.split 8 (.stop 3136 2433 1154 135371) (.stop 128 66 452 128))) (.stop 1 67 70 1))),
(.split 2 (.stop 192 2049 2178 3012) (.split 3 (.stop 1856 577 514 33797) (.split 9 (.stop 135360 3969 80450 54659) (.split 0 (.stop 192 69 327 192) (.stop 896 17665 4354 369423))))),
(.split 7 (.split 9 (.stop 1024 1281 1410 19075) (.stop 1280 129 3138 135367)) (.stop 320 1409 45570 17603)),
(.split 0 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 4 (.stop 0 2241 2434 259) (.stop 3968 2177 1218 135366)),
(.split 5 (.stop 0 2945 1282 132) (.split 4 (.stop 5568 3969 141828 67269) (.stop 2816 134017 2114 135365))),
(.split 4 (.stop 0 3009 2818 259) (.stop 3968 2177 1218 135366)),
(.split 7 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban70 : Removed atlas 52 3 3 := removed (C:=cv70) (by decide +kernel)
def cv71 : Cover := ⟨(.split 4 (.stop 0 705 1218 259) (.split 8 (.stop 135360 10881 79618 10563) (.split 11 (.stop 3937536 322753 36738 83846) (.stop 7808 1025 580 36170)))),
(.split 14 (.stop 64 321 326 64) (.split 1 (.stop 1664 961 11524 39305) (.stop 4608 9345 136837 440071))),
(.split 23 (.stop 128 6017 1538 9348) (.stop 2560 513 164803 49988)),
(.split 0 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 4 (.stop 0 2241 2434 259) (.stop 3968 2177 1218 135366)),
(.split 8 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0)),
(.split 4 (.stop 0 3009 2818 259) (.stop 3968 2177 1218 135366)),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban71 : Removed atlas 53 2 3 := removed (C:=cv71) (by decide +kernel)
def cv72 : Cover := ⟨(.split 4 (.stop 0 705 1218 259) (.split 20 (.split 6 (.stop 21632 4033 5828 713865) (.stop 65600 282881 147650 33797)) (.stop 319040 29249 806914 204035))),
(.split 2 (.stop 192 2049 2178 3012) (.split 3 (.stop 1856 577 514 33797) (.split 9 (.stop 2880 961 770 42632) (.split 0 (.stop 192 69 327 192) (.stop 31680 146113 131842 17667))))),
(.split 5 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 0 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 4 (.stop 0 2241 2434 259) (.stop 3968 2177 1218 135366)),
(.split 6 (.stop 0 897 1986 707) (.stop 512 1537 44098 11716)),
(.split 4 (.stop 0 3009 2818 259) (.stop 3968 2177 1218 135366)),
(.split 15 (.stop 0 9857 4674 452) (.stop 0 11715 14660 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban72 : Removed atlas 55 0 3 := removed (C:=cv72) (by decide +kernel)
def cv73 : Cover := ⟨(.split 15 (.stop 0 65 3202 1732) (.split 11 (.stop 100032 1 3842 185411) (.stop 512 1 1860 1094))),
(.split 14 (.stop 64 321 326 64) (.split 1 (.stop 1664 961 11524 39305) (.stop 4608 9345 136837 440071))),
(.split 5 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 0 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 4 (.stop 0 2241 2434 259) (.stop 3968 2177 1218 135366)),
(.split 6 (.stop 0 897 1986 707) (.stop 512 1537 44098 11716)),
(.split 4 (.stop 0 3009 2818 259) (.stop 3968 2177 1218 135366)),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban73 : Removed atlas 55 2 3 := removed (C:=cv73) (by decide +kernel)
def cv74 : Cover := ⟨(.split 4 (.stop 0 705 1218 259) (.split 7 (.stop 67648 21697 25602 6403) (.split 8 (.stop 3008 385 898 67657) (.stop 1920 129 2242 67659)))),
(.split 9 (.split 2 (.stop 2752 3009 17026 89091) (.stop 108416 19265 160386 251651)) (.stop 192 14662 8775 192)),
(.split 5 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 0 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 4 (.stop 0 2241 2434 259) (.stop 3968 2177 1218 135366)),
(.split 6 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 4 (.stop 0 3009 2818 259) (.stop 3968 2177 1218 135366)),
(.split 8 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155))⟩
set_option maxHeartbeats 1200000 in
theorem ban74 : Removed atlas 56 3 3 := removed (C:=cv74) (by decide +kernel)
def cv75 : Cover := ⟨(.split 18 (.split 4 (.stop 2560 1217 94146 22020) (.split 5 (.split 8 (.stop 202816 18113 125442 24837) (.split 7 (.stop 3008 385 898 67660) (.stop 128 66 452 128))) (.stop 77696 204033 126530 7345225))) (.stop 17024 2689 1059779 1050949)),
(.split 14 (.stop 192 321 1090 192) (.split 0 (.stop 704 2049 1922 579) (.stop 256 4865 14658 144203))),
(.split 12 (.stop 0 129 2 195) (.split 20 (.stop 256 1153 19523 14340) (.split 18 (.stop 2944 1153 45316 128582) (.stop 3584 74753 79427 155973)))),
(.split 0 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 4 (.stop 0 2241 2434 259) (.stop 3968 2177 1218 135366)),
(.split 7 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 4 (.stop 0 3009 2818 259) (.stop 3968 2177 1218 135366)),
(.split 5 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652))⟩
set_option maxHeartbeats 1200000 in
theorem ban75 : Removed atlas 57 1 3 := removed (C:=cv75) (by decide +kernel)
def cv76 : Cover := ⟨(.split 4 (.stop 0 705 1218 259) (.split 6 (.split 7 (.stop 74432 53953 39554 3971) (.stop 1280 513 1218 67657)) (.stop 19328 229377 91203 6921289))),
(.split 9 (.split 2 (.stop 4288 3009 38914 111747) (.stop 114560 2753 160386 1232003)) (.stop 192 14662 8775 192)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 0 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 4 (.stop 0 2241 2434 259) (.stop 3968 2177 1218 135366)),
(.split 23 (.stop 0 14209 9346 259) (.stop 128 14401 1099523 1625028)),
(.split 4 (.stop 0 3009 2818 259) (.stop 3968 2177 1218 135366)),
(.split 7 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259))⟩
set_option maxHeartbeats 1200000 in
theorem ban76 : Removed atlas 58 0 3 := removed (C:=cv76) (by decide +kernel)
def cv77 : Cover := ⟨(.split 18 (.split 4 (.stop 2560 1217 94146 22020) (.split 6 (.split 7 (.stop 74432 53953 39554 3971) (.stop 1280 513 1218 67658)) (.stop 19328 229377 91203 6921290))) (.stop 17024 2689 1059779 1050949)),
(.split 14 (.stop 192 321 1090 192) (.split 0 (.stop 704 2049 1922 579) (.stop 256 4865 14658 144203))),
(.split 5 (.stop 0 961 1474 259) (.split 1 (.stop 2240 1793 88451 123845) (.stop 25856 202881 208962 2581830))),
(.split 0 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 4 (.stop 0 2241 2434 259) (.stop 3968 2177 1218 135366)),
(.split 18 (.stop 0 13825 7618 451) (.stop 14144 257 1589699 1064196)),
(.split 4 (.stop 0 3009 2818 259) (.stop 3968 2177 1218 135366)),
(.split 7 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259))⟩
set_option maxHeartbeats 1200000 in
theorem ban77 : Removed atlas 58 1 3 := removed (C:=cv77) (by decide +kernel)
def cv78 : Cover := ⟨(.split 18 (.split 4 (.stop 2560 1217 94146 22020) (.split 5 (.stop 541632 38913 166275 225093) (.stop 512 223617 91202 8493385))) (.stop 17024 2689 1059779 1050949)),
(.split 14 (.stop 192 321 1090 192) (.split 0 (.stop 704 2049 1922 579) (.stop 256 4865 14658 144203))),
(.split 6 (.split 3 (.stop 896 3585 60866 100291) (.stop 7040 128897 238402 659396)) (.stop 0 3841 61764 100037)),
(.split 0 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 4 (.stop 0 2241 2434 259) (.stop 3968 2177 1218 135366)),
(.split 8 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 3009 2818 259) (.stop 3968 2177 1218 135366)),
(.split 15 (.stop 0 9153 6018 3459) (.stop 128 833 39682 83843))⟩
set_option maxHeartbeats 1200000 in
theorem ban78 : Removed atlas 59 1 3 := removed (C:=cv78) (by decide +kernel)
def cv79 : Cover := ⟨(.split 18 (.split 4 (.stop 2560 1217 94146 22020) (.split 23 (.stop 33792 6849 50565 3656392) (.stop 5504 100033 292546 7811))) (.stop 17024 2689 1059779 1050949)),
(.split 14 (.stop 192 321 1090 192) (.split 0 (.stop 704 2049 1922 579) (.stop 256 4865 14658 144203))),
(.split 7 (.stop 128 449 2498 2051) (.stop 128 1409 41154 26436)),
(.split 0 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 4 (.stop 0 2241 2434 259) (.stop 3968 2177 1218 135366)),
(.split 18 (.stop 0 13825 7618 451) (.stop 14144 257 1589699 1064196)),
(.split 4 (.stop 0 3009 2818 259) (.stop 3968 2177 1218 135366)),
(.split 6 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884))⟩
set_option maxHeartbeats 1200000 in
theorem ban79 : Removed atlas 60 1 3 := removed (C:=cv79) (by decide +kernel)
def cv80 : Cover := ⟨(.split 18 (.split 20 (.stop 2560 65 74434 139908) (.stop 7936 28673 49986 512195)) (.stop 17024 2689 1059779 1050949)),
(.split 14 (.stop 192 321 1090 192) (.split 0 (.stop 704 2049 1922 579) (.stop 256 4865 14658 144203))),
(.split 12 (.stop 0 129 2 195) (.split 9 (.stop 0 129 771 196) (.split 20 (.stop 22592 8577 518086 763912) (.stop 1856 577 5124 101513)))),
(.split 0 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 4 (.stop 0 2241 2434 259) (.stop 3968 2177 1218 135366)),
(.split 5 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 4 (.stop 0 3009 2818 259) (.stop 3968 2177 1218 135366)),
(.split 15 (.stop 0 9153 6018 3459) (.stop 128 833 39682 83843))⟩
set_option maxHeartbeats 1200000 in
theorem ban80 : Removed atlas 61 1 3 := removed (C:=cv80) (by decide +kernel)
def cv81 : Cover := ⟨(.split 4 (.stop 0 705 1218 259) (.split 12 (.split 11 (.stop 0 65 329 0) (.stop 384 129 578 3401)) (.stop 88256 447425 44290 18179))),
(.split 14 (.stop 64 321 326 64) (.split 1 (.stop 1664 961 11524 39305) (.stop 4608 9345 136837 440071))),
(.split 18 (.stop 128 6017 1538 9348) (.stop 2560 513 164803 49988)),
(.split 0 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 4 (.stop 0 2241 2434 259) (.stop 3968 2177 1218 135366)),
(.split 5 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 4 (.stop 0 3009 2818 259) (.stop 3968 2177 1218 135366)),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban81 : Removed atlas 61 2 3 := removed (C:=cv81) (by decide +kernel)
def cv82 : Cover := ⟨(.split 18 (.split 4 (.stop 2560 1217 94146 22020) (.split 8 (.stop 135360 53505 29698 36291) (.split 15 (.stop 171840 99201 334210 174919) (.stop 1600 6081 6024 914059)))) (.stop 17024 2689 1059779 1050949)),
(.split 14 (.stop 192 321 1090 192) (.split 0 (.stop 704 2049 1922 579) (.stop 256 4865 14658 144203))),
(.split 5 (.split 1 (.stop 1280 1793 55746 69124) (.stop 22400 134017 208962 621125)) (.stop 320 1409 17602 45571)),
(.split 0 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 4 (.stop 0 2241 2434 259) (.stop 3968 2177 1218 135366)),
(.split 18 (.stop 0 13825 7618 451) (.stop 14144 257 1589699 1064196)),
(.split 4 (.stop 0 3009 2818 259) (.stop 3968 2177 1218 135366)),
(.split 8 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581))⟩
set_option maxHeartbeats 1200000 in
theorem ban82 : Removed atlas 62 1 3 := removed (C:=cv82) (by decide +kernel)
def cv83 : Cover := ⟨(.split 4 (.stop 0 705 1218 259) (.split 20 (.stop 24960 30657 834 749189) (.split 18 (.stop 457216 89729 247046 20269385) (.stop 7616 46465 107395 8809867)))),
(.split 2 (.stop 192 2049 2178 3012) (.split 3 (.stop 1856 577 514 33797) (.split 23 (.split 0 (.stop 192 66 324 192) (.stop 30976 40641 33794 54147)) (.stop 148544 421633 688836 36374539)))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 0 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 4 (.stop 0 2241 2434 259) (.stop 3968 2177 1218 135366)),
(.split 7 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 4 (.stop 0 3009 2818 259) (.stop 3968 2177 1218 135366)),
(.split 15 (.stop 0 9857 4674 452) (.stop 0 11715 14660 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban83 : Removed atlas 63 0 3 := removed (C:=cv83) (by decide +kernel)
def cv84 : Cover := ⟨(.split 18 (.split 4 (.stop 2560 1217 94146 22020) (.split 11 (.stop 67648 1473 4226 2179) (.split 15 (.stop 3264 13185 42626 1351) (.stop 1600 6081 6024 914059)))) (.stop 17024 2689 1059779 1050949)),
(.split 14 (.stop 192 321 1090 192) (.split 0 (.stop 704 2049 1922 579) (.stop 256 4865 14658 144203))),
(.split 20 (.stop 0 2049 4098 451) (.stop 1664 14657 401794 1258501)),
(.split 0 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 4 (.stop 0 2241 2434 259) (.stop 3968 2177 1218 135366)),
(.split 7 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 4 (.stop 0 3009 2818 259) (.stop 3968 2177 1218 135366)),
(.split 15 (.stop 0 9153 6018 3459) (.stop 128 833 39682 83843))⟩
set_option maxHeartbeats 1200000 in
theorem ban84 : Removed atlas 63 1 3 := removed (C:=cv84) (by decide +kernel)
def cv85 : Cover := ⟨(.split 4 (.stop 0 705 1218 259) (.split 12 (.split 11 (.stop 0 65 329 0) (.stop 384 129 578 3401)) (.stop 88256 447425 44290 18179))),
(.split 14 (.stop 64 321 326 64) (.split 1 (.stop 1664 961 11524 39305) (.stop 4608 9345 136837 440071))),
(.split 23 (.stop 128 6017 1538 9348) (.stop 2560 513 164803 49988)),
(.split 0 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 4 (.stop 0 2241 2434 259) (.stop 3968 2177 1218 135366)),
(.split 7 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 4 (.stop 0 3009 2818 259) (.stop 3968 2177 1218 135366)),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban85 : Removed atlas 63 2 3 := removed (C:=cv85) (by decide +kernel)
def cv86 : Cover := ⟨(.split 4 (.stop 0 897 1026 259) (.split 8 (.split 5 (.split 9 (.stop 0 65 66 0) (.stop 0 1793 3522 135372)) (.stop 512 1281 1218 67658)) (.stop 146368 65729 73090 92035))),
(.split 14 (.stop 192 321 1090 192) (.split 9 (.stop 128 1089 2 4746) (.stop 193 14664 8777 193))),
(.split 1 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 15 (.stop 128 10753 14082 707) (.split 9 (.stop 1262912 103809 160386 22521541) (.stop 257 68 11718 257))),
(.split 4 (.stop 0 3009 2818 259) (.stop 896 5249 1218 135366)),
(.split 5 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 4 (.stop 0 2241 2434 259) (.stop 896 5249 1218 135366)),
(.split 7 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853))⟩
set_option maxHeartbeats 1200000 in
theorem ban86 : Removed atlas 66 1 3 := removed (C:=cv86) (by decide +kernel)
def cv87 : Cover := ⟨(.split 4 (.stop 0 897 1026 259) (.split 0 (.split 6 (.split 7 (.split 9 (.stop 0 65 66 0) (.stop 1792 1 3523 135374)) (.stop 78208 4993 47044 2257993)) (.stop 3968 99265 67266 76421)) (.stop 2048 129 578 67656))),
(.split 9 (.split 0 (.stop 1152 385 770 12419) (.split 6 (.stop 8768 129 17666 426825) (.stop 182336 83585 11715 4261381))) (.stop 192 8772 14661 192)),
(.split 1 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 5 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 4 (.stop 0 3009 2818 259) (.stop 896 5249 1218 135366)),
(.split 8 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 4 (.stop 0 2241 2434 259) (.stop 896 5249 1218 135366)),
(.split 6 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284))⟩
set_option maxHeartbeats 1200000 in
theorem ban87 : Removed atlas 67 3 3 := removed (C:=cv87) (by decide +kernel)
def cv88 : Cover := ⟨(.split 4 (.stop 0 897 1026 259) (.split 6 (.split 23 (.stop 1024 6401 194 123081) (.stop 704 1 1924 67658)) (.stop 2560 18945 11714 450376))),
(.split 9 (.split 24 (.stop 192 513 1666 8965) (.stop 5632 11649 6723 1218759)) (.stop 192 8772 14661 192)),
(.split 1 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 4 (.stop 0 3009 2818 259) (.stop 896 5249 1218 135366)),
(.split 9 (.stop 0 2049 1282 1027) (.stop 128 513 1155 33797)),
(.split 4 (.stop 0 2241 2434 259) (.stop 896 5249 1218 135366)),
(.split 20 (.stop 0 2241 2562 3843) (.stop 896 4801 1020034 869891))⟩
set_option maxHeartbeats 1200000 in
theorem ban88 : Removed atlas 69 0 3 := removed (C:=cv88) (by decide +kernel)
def cv89 : Cover := ⟨(.split 4 (.stop 0 897 1026 259) (.split 6 (.split 7 (.split 9 (.stop 0 65 66 0) (.stop 576 1475 2693 101517)) (.stop 1280 513 1218 67656)) (.stop 2560 18945 11714 450376))),
(.split 14 (.stop 192 321 1090 192) (.split 7 (.stop 64 897 66 3079) (.stop 8192 13633 119170 541643))),
(.split 1 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 5 (.stop 128 4865 2690 899) (.split 6 (.stop 2112 2817 514 135365) (.stop 1664 577 1858 33797))),
(.split 4 (.stop 0 3009 2818 259) (.stop 896 5249 1218 135366)),
(.split 9 (.stop 0 2049 1282 1027) (.stop 128 513 1155 33797)),
(.split 4 (.stop 0 2241 2434 259) (.stop 896 5249 1218 135366)),
(.split 6 (.stop 0 4993 3010 195) (.split 24 (.stop 1216 1665 46020 65797) (.stop 128 4097 14661 76487)))⟩
set_option maxHeartbeats 1200000 in
theorem ban89 : Removed atlas 69 1 3 := removed (C:=cv89) (by decide +kernel)
def cv90 : Cover := ⟨(.split 4 (.stop 0 897 1026 259) (.split 6 (.split 18 (.stop 1024 6401 194 149193) (.stop 1 324 8394 1)) (.stop 2560 18945 11714 450376))),
(.split 14 (.stop 64 321 326 64) (.split 2 (.stop 960 1665 2883 11398) (.stop 14144 257 176581 354698))),
(.split 1 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 5 (.stop 128 4865 2690 899) (.split 6 (.stop 2112 2817 514 135365) (.stop 1664 577 1858 33797))),
(.split 4 (.stop 0 3009 2818 259) (.stop 896 5249 1218 135366)),
(.split 9 (.stop 0 2049 1282 1027) (.stop 128 513 1155 33797)),
(.split 4 (.stop 0 2241 2434 259) (.stop 896 5249 1218 135366)),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban90 : Removed atlas 69 2 3 := removed (C:=cv90) (by decide +kernel)
def cv91 : Cover := ⟨(.split 4 (.stop 0 897 1026 259) (.split 7 (.stop 29376 10369 2434 494535) (.split 5 (.split 8 (.stop 49856 9729 8322 33799) (.stop 0 450 323 0)) (.stop 9216 85505 23619 67653)))),
(.split 2 (.stop 192 1665 4098 3014) (.split 3 (.stop 10048 897 2434 135363) (.split 5 (.stop 67648 44545 6146 1475) (.stop 14656 321 13188 36745)))),
(.split 1 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 0 (.stop 128 4993 1794 5315) (.split 9 (.stop 2560 513 25219 44612) (.stop 5376 129537 10947 135365))),
(.split 4 (.stop 0 3009 2818 259) (.stop 896 5249 1218 135366)),
(.split 8 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187)),
(.split 4 (.stop 0 2241 2434 259) (.stop 896 5249 1218 135366)),
(.split 6 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612))⟩
set_option maxHeartbeats 1200000 in
theorem ban91 : Removed atlas 70 3 3 := removed (C:=cv91) (by decide +kernel)
def cv92 : Cover := ⟨(.split 4 (.stop 0 897 1026 259) (.split 7 (.stop 135360 68993 21506 10563) (.split 12 (.split 8 (.stop 1408 27905 6850 306123) (.stop 6912 257 67650 3011)) (.stop 1409 322 17609 1409)))),
(.split 14 (.stop 64 321 326 64) (.split 2 (.stop 960 1665 2883 11398) (.stop 14144 257 176581 354698))),
(.split 1 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 23 (.stop 128 12929 5762 1475) (.stop 1664 14657 401795 1258500)),
(.split 4 (.stop 0 3009 2818 259) (.stop 896 5249 1218 135366)),
(.split 12 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 4 (.stop 0 2241 2434 259) (.stop 896 5249 1218 135366)),
(.split 7 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban92 : Removed atlas 72 2 3 := removed (C:=cv92) (by decide +kernel)
def cv93 : Cover := ⟨(.split 4 (.stop 0 897 1026 259) (.split 5 (.split 7 (.stop 100160 11329 2691 67716) (.split 8 (.stop 1536 193 963 33801) (.stop 0 322 452 0))) (.stop 1 66 71 1))),
(.split 2 (.stop 192 1665 4098 3014) (.split 3 (.stop 10048 897 2434 135363) (.split 9 (.stop 135360 54657 80450 3971) (.split 0 (.stop 192 69 327 192) (.stop 256 3969 1411 77967))))),
(.split 1 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 8 (.split 9 (.stop 1024 1281 1410 19075) (.stop 896 961 514 67656)) (.stop 320 1409 45570 17603)),
(.split 4 (.stop 0 3009 2818 259) (.stop 896 5249 1218 135366)),
(.split 8 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0)),
(.split 4 (.stop 0 2241 2434 259) (.stop 896 5249 1218 135366)),
(.split 5 (.stop 0 129 1026 516) (.split 4 (.stop 8768 15105 10626 403269) (.stop 131840 4993 2114 135365)))⟩
set_option maxHeartbeats 1200000 in
theorem ban93 : Removed atlas 73 3 3 := removed (C:=cv93) (by decide +kernel)
def cv94 : Cover := ⟨(.split 4 (.stop 0 897 1026 259) (.split 11 (.split 12 (.stop 0 65 329 0) (.stop 256 1345 258 132)) (.stop 8960 2433 578 30792))),
(.split 14 (.stop 64 321 326 64) (.split 2 (.stop 960 1665 2883 11398) (.stop 14144 257 176581 354698))),
(.split 1 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 6 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 4 (.stop 0 3009 2818 259) (.stop 896 5249 1218 135366)),
(.split 12 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 4 (.stop 0 2241 2434 259) (.stop 896 5249 1218 135366)),
(.split 5 (.stop 0 897 1986 707) (.stop 512 1537 44098 11716))⟩
set_option maxHeartbeats 1200000 in
theorem ban94 : Removed atlas 74 2 3 := removed (C:=cv94) (by decide +kernel)
def cv95 : Cover := ⟨(.split 4 (.stop 0 897 1026 259) (.split 20 (.split 6 (.stop 136064 31681 41156 4370313) (.stop 31488 157249 66754 33795)) (.stop 390464 33089 310402 942467))),
(.split 15 (.split 9 (.stop 2560 1665 15299 102343) (.split 0 (.stop 109248 288129 4226 168133) (.stop 6656 119937 89730 1396873))) (.stop 6464 2689 35266 437126)),
(.split 1 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 4 (.stop 0 3009 2818 259) (.stop 896 5249 1218 135366)),
(.split 6 (.stop 0 897 1986 707) (.stop 512 1537 44098 11716)),
(.split 4 (.stop 0 2241 2434 259) (.stop 896 5249 1218 135366)),
(.split 15 (.stop 0 2241 2562 3843) (.stop 896 4801 1020034 869891))⟩
set_option maxHeartbeats 1200000 in
theorem ban95 : Removed atlas 75 0 3 := removed (C:=cv95) (by decide +kernel)
def cv96 : Cover := ⟨(.split 20 (.stop 0 65 3202 1732) (.split 11 (.stop 100032 1 3842 185411) (.stop 512 1 1860 1094))),
(.split 14 (.stop 64 321 326 64) (.split 2 (.stop 960 1665 2883 11398) (.stop 14144 257 176581 354698))),
(.split 1 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 11 (.stop 128 385 258 707) (.split 9 (.stop 0 129 195 772) (.split 20 (.stop 12992 8577 312006 719751) (.stop 1856 577 5123 101512)))),
(.split 4 (.stop 0 3009 2818 259) (.stop 896 5249 1218 135366)),
(.split 6 (.stop 0 897 1986 707) (.stop 512 1537 44098 11716)),
(.split 4 (.stop 0 2241 2434 259) (.stop 896 5249 1218 135366)),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban96 : Removed atlas 75 2 3 := removed (C:=cv96) (by decide +kernel)
def cv97 : Cover := ⟨(.split 4 (.stop 0 897 1026 259) (.split 7 (.stop 67648 4545 37378 9092) (.split 8 (.stop 3008 385 898 67657) (.stop 1920 129 2242 67659)))),
(.split 9 (.split 20 (.stop 1728 5889 3714 70661) (.stop 27200 11777 11714 2006279)) (.stop 192 14662 8775 192)),
(.split 1 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 4 (.stop 0 3009 2818 259) (.stop 896 5249 1218 135366)),
(.split 6 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 4 (.stop 0 2241 2434 259) (.stop 896 5249 1218 135366)),
(.split 8 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155))⟩
set_option maxHeartbeats 1200000 in
theorem ban97 : Removed atlas 76 0 3 := removed (C:=cv97) (by decide +kernel)
def cv98 : Cover := ⟨(.split 4 (.stop 0 897 1026 259) (.split 8 (.stop 67648 19137 28162 6403) (.split 7 (.stop 3008 385 898 67658) (.stop 1920 129 2242 67658)))),
(.split 9 (.split 3 (.stop 2752 3009 89090 17027) (.stop 108416 19265 160386 251652)) (.stop 193 8774 14663 193)),
(.split 1 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 6 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 4 (.stop 0 3009 2818 259) (.stop 896 5249 1218 135366)),
(.split 7 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 4 (.stop 0 2241 2434 259) (.stop 896 5249 1218 135366)),
(.split 5 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652))⟩
set_option maxHeartbeats 1200000 in
theorem ban98 : Removed atlas 77 3 3 := removed (C:=cv98) (by decide +kernel)
def cv99 : Cover := ⟨(.split 4 (.stop 0 897 1026 259) (.split 6 (.split 7 (.stop 26816 24769 9986 8195) (.stop 1280 513 1218 67657)) (.stop 512 223617 91203 8493385))),
(.split 14 (.stop 192 321 1090 192) (.split 9 (.stop 704 1281 2690 579) (.stop 192 2886 14666 192))),
(.split 1 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 19 (.stop 0 3585 130 2243) (.stop 896 5249 1218 406213)),
(.split 4 (.stop 0 3009 2818 259) (.stop 896 5249 1218 135366)),
(.split 15 (.stop 0 1985 5506 4995) (.stop 12032 36353 1616195 2640709)),
(.split 4 (.stop 0 2241 2434 259) (.stop 896 5249 1218 135366)),
(.split 7 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259))⟩
set_option maxHeartbeats 1200000 in
theorem ban99 : Removed atlas 78 1 3 := removed (C:=cv99) (by decide +kernel)
def cv100 : Cover := ⟨(.split 4 (.stop 0 897 1026 259) (.split 5 (.split 8 (.stop 74432 53953 3970 39555) (.stop 1280 513 1218 67658)) (.stop 19328 229377 91202 6921288))),
(.split 9 (.split 3 (.stop 4288 3009 111746 38915) (.stop 114560 2753 160386 1232004)) (.stop 193 8774 14663 193)),
(.split 1 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 4 (.stop 0 3009 2818 259) (.stop 896 5249 1218 135366)),
(.split 8 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2241 2434 259) (.stop 896 5249 1218 135366)),
(.split 20 (.stop 0 2241 2562 3843) (.stop 896 4801 1020034 869891))⟩
set_option maxHeartbeats 1200000 in
theorem ban100 : Removed atlas 79 0 3 := removed (C:=cv100) (by decide +kernel)
def cv101 : Cover := ⟨(.split 4 (.stop 0 897 1026 259) (.split 5 (.split 8 (.stop 74432 53953 3970 39555) (.stop 1280 513 1218 67658)) (.stop 19328 229377 91202 6921288))),
(.split 14 (.stop 64 321 326 64) (.split 2 (.stop 960 1665 2883 11398) (.stop 14144 257 176581 354698))),
(.split 1 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 5 (.stop 128 2497 834 5891) (.split 6 (.stop 704 129 16131 23492) (.stop 1856 577 1666 33796))),
(.split 4 (.stop 0 3009 2818 259) (.stop 896 5249 1218 135366)),
(.split 8 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2241 2434 259) (.stop 896 5249 1218 135366)),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban101 : Removed atlas 79 2 3 := removed (C:=cv101) (by decide +kernel)
def cv102 : Cover := ⟨(.split 4 (.stop 0 897 1026 259) (.split 24 (.split 6 (.stop 256 1 3528 7625) (.split 23 (.split 20 (.stop 0 65 68 0) (.stop 1856 2945 50818 101508)) (.stop 704 1 1926 67660))) (.stop 256 257 450 2244))),
(.split 20 (.split 24 (.split 1 (.stop 29312 1153 7618 203075) (.stop 5120 14337 9282 406215)) (.stop 5632 11649 6723 1218759)) (.stop 6464 2689 35266 437126)),
(.split 1 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 4 (.stop 0 3009 2818 259) (.stop 896 5249 1218 135366)),
(.split 19 (.stop 0 5313 8578 4739) (.stop 1216 3970 2179 406215)),
(.split 4 (.stop 0 2241 2434 259) (.stop 896 5249 1218 135366)),
(.split 6 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884))⟩
set_option maxHeartbeats 1200000 in
theorem ban102 : Removed atlas 80 0 3 := removed (C:=cv102) (by decide +kernel)
def cv103 : Cover := ⟨(.split 4 (.stop 0 897 1026 259) (.split 11 (.split 12 (.stop 0 65 329 0) (.stop 256 1345 258 132)) (.stop 8960 2433 578 30792))),
(.split 14 (.stop 64 321 326 64) (.split 2 (.stop 960 1665 2883 11398) (.stop 14144 257 176581 354698))),
(.split 1 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 8 (.stop 128 449 2498 2051) (.stop 128 1409 41154 26436)),
(.split 4 (.stop 0 3009 2818 259) (.stop 896 5249 1218 135366)),
(.split 5 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 4 (.stop 0 2241 2434 259) (.stop 896 5249 1218 135366)),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban103 : Removed atlas 81 2 3 := removed (C:=cv103) (by decide +kernel)
def cv104 : Cover := ⟨(.split 4 (.stop 0 897 1026 259) (.split 19 (.split 8 (.stop 75008 6145 27202 1148103) (.split 15 (.split 18 (.stop 0 65 68 0) (.stop 0 450 1095 0)) (.stop 1856 9665 569611 869900))) (.stop 256 257 450 2244))),
(.split 15 (.split 19 (.split 1 (.stop 29312 1153 7618 203075) (.stop 5120 14337 9282 406215)) (.stop 5632 11649 6723 1218759)) (.stop 6464 2689 35266 437126)),
(.split 1 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 4 (.stop 0 3009 2818 259) (.stop 896 5249 1218 135366)),
(.split 15 (.stop 0 3521 3202 3843) (.stop 896 4801 419458 569603)),
(.split 4 (.stop 0 2241 2434 259) (.stop 896 5249 1218 135366)),
(.split 8 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581))⟩
set_option maxHeartbeats 1200000 in
theorem ban104 : Removed atlas 82 0 3 := removed (C:=cv104) (by decide +kernel)
def cv105 : Cover := ⟨(.split 4 (.stop 0 897 1026 259) (.split 11 (.split 12 (.stop 0 65 329 0) (.stop 256 1345 258 132)) (.stop 8960 2433 578 30792))),
(.split 14 (.stop 64 321 326 64) (.split 2 (.stop 960 1665 2883 11398) (.stop 14144 257 176581 354698))),
(.split 1 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 15 (.stop 128 1921 5634 10499) (.stop 128 833 70594 13187)),
(.split 4 (.stop 0 3009 2818 259) (.stop 896 5249 1218 135366)),
(.split 7 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 4 (.stop 0 2241 2434 259) (.stop 896 5249 1218 135366)),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban105 : Removed atlas 83 2 3 := removed (C:=cv105) (by decide +kernel)
def cv106 : Cover := ⟨(.split 4 (.stop 0 897 1026 259) (.split 19 (.split 5 (.stop 22016 1025 3138 417992) (.split 15 (.split 7 (.stop 102848 8193 62978 34822) (.stop 4352 16961 15554 14215)) (.stop 1472 45697 189826 10532108))) (.stop 256 257 450 2244))),
(.split 15 (.split 19 (.split 1 (.stop 29312 1153 7618 203075) (.stop 5120 14337 9282 406215)) (.stop 5632 11649 6723 1218759)) (.stop 6464 2689 35266 437126)),
(.split 1 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 4 (.stop 0 3009 2818 259) (.stop 896 5249 1218 135366)),
(.split 15 (.stop 0 3521 3202 3843) (.stop 896 4801 419458 569603)),
(.split 4 (.stop 0 2241 2434 259) (.stop 896 5249 1218 135366)),
(.split 15 (.stop 0 2241 2562 3843) (.stop 896 4801 1020034 869891))⟩
set_option maxHeartbeats 1200000 in
theorem ban106 : Removed atlas 84 0 3 := removed (C:=cv106) (by decide +kernel)
def cv107 : Cover := ⟨(.split 4 (.stop 0 897 1026 259) (.split 11 (.split 12 (.stop 0 65 329 0) (.stop 256 1345 258 132)) (.stop 8960 2433 578 30792))),
(.split 23 (.stop 192 2177 2562 11203) (.stop 14528 1025 741827 295813)),
(.split 1 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 11 (.stop 128 385 258 707) (.split 9 (.stop 256 513 5059 2564) (.stop 256 13315 67653 161863))),
(.split 4 (.stop 0 3009 2818 259) (.stop 896 5249 1218 135366)),
(.split 12 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 4 (.stop 0 2241 2434 259) (.stop 896 5249 1218 135366)),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban107 : Removed atlas 84 2 3 := removed (C:=cv107) (by decide +kernel)
def cv108 : Cover := ⟨(.split 4 (.stop 0 897 1026 259) (.split 7 (.stop 67648 37313 6658 5123) (.split 20 (.stop 79552 22017 112322 44036) (.stop 1856 9665 569610 869899)))),
(.split 20 (.split 24 (.split 1 (.stop 29312 1153 7618 203075) (.stop 5120 14337 9282 406215)) (.stop 5632 11649 6723 1218759)) (.stop 6464 2689 35266 437126)),
(.split 1 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 4 (.stop 0 3009 2818 259) (.stop 896 5249 1218 135366)),
(.split 15 (.stop 0 3329 6082 1731) (.stop 512 1537 132418 35269)),
(.split 4 (.stop 0 2241 2434 259) (.stop 896 5249 1218 135366)),
(.split 20 (.stop 0 2241 2562 3843) (.stop 896 4801 1020034 869891))⟩
set_option maxHeartbeats 1200000 in
theorem ban108 : Removed atlas 85 0 3 := removed (C:=cv108) (by decide +kernel)
def cv109 : Cover := ⟨(.split 4 (.stop 0 897 1026 259) (.split 7 (.stop 67648 37313 6658 5123) (.split 11 (.split 6 (.stop 4352 1409 1347 129483) (.stop 19072 2177 203074 2755)) (.stop 498944 7297 66178 12803)))),
(.split 14 (.stop 64 321 326 64) (.split 2 (.stop 960 1665 2883 11398) (.stop 14144 257 176581 354698))),
(.split 1 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 6 (.stop 0 321 1155 516) (.split 2 (.stop 2944 1153 42819 45316) (.stop 3584 74753 79427 155973))),
(.split 4 (.stop 0 3009 2818 259) (.stop 896 5249 1218 135366)),
(.split 12 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 4 (.stop 0 2241 2434 259) (.stop 896 5249 1218 135366)),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban109 : Removed atlas 85 2 3 := removed (C:=cv109) (by decide +kernel)
def cv110 : Cover := ⟨(.split 0 (.split 2 (.stop 64 1 2882 1412) (.split 3 (.split 4 (.stop 0 65 68 0) (.stop 0 1793 3522 135370)) (.stop 0 322 452 0))) (.stop 1792 5121 88259 126533)),
(.split 4 (.split 0 (.split 3 (.stop 0 65 66 0) (.stop 896 961 515 33801)) (.stop 4160 1793 450 101508)) (.stop 193 14660 8773 193)),
(.split 1 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 5 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 0 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 0 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 2 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 2 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853))⟩
set_option maxHeartbeats 1200000 in
theorem ban110 : Removed atlas 86 3 3 := removed (C:=cv110) (by decide +kernel)
def cv111 : Cover := ⟨(.split 0 (.split 5 (.split 2 (.stop 0 1 1539 1541) (.split 4 (.stop 118336 80769 16770 203075) (.stop 0 1793 3522 135370))) (.stop 25984 106625 91202 2172612)) (.stop 1792 5121 88259 126533)),
(.split 4 (.split 0 (.split 3 (.stop 0 65 66 0) (.stop 896 961 515 33801)) (.stop 4160 1793 450 101508)) (.stop 193 14660 8773 193)),
(.split 1 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 6 (.split 9 (.stop 256 705 16130 13187) (.stop 256 835 1284 33797)) (.stop 0 3841 100036 61765)),
(.split 0 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 0 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 2 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 2 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853))⟩
set_option maxHeartbeats 1200000 in
theorem ban111 : Removed atlas 87 3 3 := removed (C:=cv111) (by decide +kernel)
def cv112 : Cover := ⟨(.split 0 (.split 6 (.stop 0 1 194 195) (.split 2 (.stop 1792 321 26244 16582) (.stop 39296 19201 49987 485703))) (.stop 1792 5121 88259 126533)),
(.split 4 (.split 7 (.stop 4800 4033 27010 29955) (.stop 128 769 13188 16136)) (.stop 193 14660 8773 193)),
(.split 1 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 5 (.stop 128 4865 2690 899) (.split 3 (.stop 24960 71233 706 2424325) (.stop 2752 4033 1410 116229))),
(.split 0 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 0 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 2 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 2 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853))⟩
set_option maxHeartbeats 1200000 in
theorem ban112 : Removed atlas 88 3 3 := removed (C:=cv112) (by decide +kernel)
def cv113 : Cover := ⟨(.split 0 (.split 2 (.stop 64 1 2882 1412) (.split 3 (.split 4 (.stop 0 65 68 0) (.stop 0 1793 3522 135370)) (.stop 0 322 452 0))) (.stop 1792 5121 88259 126533)),
(.split 4 (.split 9 (.stop 1088 1217 20483 29959) (.stop 41088 10497 88260 568134)) (.stop 193 14660 8773 193)),
(.split 1 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 0 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 0 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 2 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 2 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853))⟩
set_option maxHeartbeats 1200000 in
theorem ban113 : Removed atlas 89 0 3 := removed (C:=cv113) (by decide +kernel)
def cv114 : Cover := ⟨(.split 0 (.split 18 (.split 4 (.split 3 (.stop 0 65 67 0) (.stop 6080 961 33795 97540)) (.stop 0 1793 3522 135368)) (.stop 3584 16385 1413059 556357)) (.stop 1792 5121 88259 126533)),
(.split 14 (.stop 192 321 1090 192) (.split 4 (.stop 128 1089 2 4746) (.stop 193 14664 8777 193))),
(.split 1 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 18 (.stop 128 12289 3330 17411) (.split 9 (.stop 5056 513 111811 169220) (.stop 257 68 11718 257))),
(.split 0 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 0 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 2 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 2 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853))⟩
set_option maxHeartbeats 1200000 in
theorem ban114 : Removed atlas 89 1 3 := removed (C:=cv114) (by decide +kernel)
def cv115 : Cover := ⟨(.split 0 (.split 2 (.stop 64 1 2882 1412) (.split 8 (.stop 67648 74625 1922 166723) (.stop 106304 385 95618 793351))) (.stop 1792 5121 88259 126533)),
(.split 4 (.split 0 (.split 3 (.stop 0 65 66 0) (.stop 896 961 515 33801)) (.stop 4160 1793 450 101508)) (.stop 193 14660 8773 193)),
(.split 1 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 0 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 0 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 2 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 2 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853))⟩
set_option maxHeartbeats 1200000 in
theorem ban115 : Removed atlas 90 0 3 := removed (C:=cv115) (by decide +kernel)
def cv116 : Cover := ⟨(.split 0 (.split 2 (.stop 64 1 2882 1412) (.split 15 (.split 4 (.stop 87744 33793 3778 118148) (.stop 0 1793 3522 135370)) (.stop 24704 200321 1539010 1779012))) (.stop 1792 5121 88259 126533)),
(.split 4 (.split 9 (.stop 704 257 8706 20613) (.stop 12800 2817 29380 164810)) (.stop 193 14660 8773 193)),
(.split 1 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 0 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 0 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 2 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 2 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853))⟩
set_option maxHeartbeats 1200000 in
theorem ban116 : Removed atlas 91 0 3 := removed (C:=cv116) (by decide +kernel)
def cv117 : Cover := ⟨(.split 0 (.split 2 (.stop 64 1 2882 1412) (.split 3 (.split 4 (.stop 0 65 68 0) (.stop 0 1793 3522 135370)) (.stop 0 322 452 0))) (.stop 1792 5121 88259 126533)),
(.split 14 (.stop 64 321 326 64) (.split 0 (.stop 320 193 1026 1156) (.stop 2624 897 2883 66183))),
(.split 1 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 23 (.stop 128 12929 5762 1475) (.stop 1664 14657 401795 1258500)),
(.split 0 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 0 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 2 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 2 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853))⟩
set_option maxHeartbeats 1200000 in
theorem ban117 : Removed atlas 91 2 3 := removed (C:=cv117) (by decide +kernel)
def cv118 : Cover := ⟨(.split 0 (.split 2 (.stop 64 1 2882 1412) (.split 3 (.split 4 (.stop 0 65 68 0) (.stop 0 1793 3522 135370)) (.stop 0 322 452 0))) (.stop 1792 5121 88259 126533)),
(.split 4 (.split 0 (.split 3 (.stop 0 65 66 0) (.stop 896 961 515 33801)) (.stop 4160 1793 450 101508)) (.stop 193 14660 8773 193)),
(.split 1 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 8 (.split 3 (.stop 448 1025 1218 22020) (.stop 26624 39425 26434 1206980)) (.stop 320 1409 45570 17603)),
(.split 0 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 0 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 2 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 2 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853))⟩
set_option maxHeartbeats 1200000 in
theorem ban118 : Removed atlas 92 3 3 := removed (C:=cv118) (by decide +kernel)
def cv119 : Cover := ⟨(.split 0 (.split 2 (.stop 64 1 2882 1412) (.split 3 (.split 4 (.stop 0 65 68 0) (.stop 0 1793 3522 135370)) (.stop 0 322 452 0))) (.stop 1792 5121 88259 126533)),
(.split 4 (.split 0 (.split 3 (.stop 0 65 66 0) (.stop 896 961 515 33801)) (.stop 4160 1793 450 101508)) (.stop 193 14660 8773 193)),
(.split 1 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 6 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 0 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 0 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 2 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 2 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853))⟩
set_option maxHeartbeats 1200000 in
theorem ban119 : Removed atlas 93 3 3 := removed (C:=cv119) (by decide +kernel)
def cv120 : Cover := ⟨(.split 0 (.split 2 (.stop 64 1 2882 1412) (.split 3 (.split 4 (.stop 0 65 68 0) (.stop 0 1793 3522 135370)) (.stop 0 322 452 0))) (.stop 1792 5121 88259 126533)),
(.split 4 (.split 7 (.stop 1280 1537 2242 13127) (.stop 0 5633 2882 147140)) (.stop 193 14660 8773 193)),
(.split 1 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 0 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 0 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 2 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 2 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853))⟩
set_option maxHeartbeats 1200000 in
theorem ban120 : Removed atlas 94 0 3 := removed (C:=cv120) (by decide +kernel)
def cv121 : Cover := ⟨(.split 15 (.stop 0 65 3202 1732) (.split 11 (.stop 100032 1 3842 185411) (.stop 512 1 1860 1094))),
(.split 14 (.stop 64 321 326 64) (.split 0 (.stop 320 193 1026 1156) (.stop 2624 897 2883 66183))),
(.split 1 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 11 (.stop 128 385 258 707) (.split 9 (.stop 0 129 195 772) (.split 15 (.stop 12992 8577 312006 719751) (.stop 1856 577 5123 101512)))),
(.split 0 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 0 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 2 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 2 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853))⟩
set_option maxHeartbeats 1200000 in
theorem ban121 : Removed atlas 94 2 3 := removed (C:=cv121) (by decide +kernel)
def cv122 : Cover := ⟨(.split 0 (.split 2 (.stop 64 1 2882 1412) (.split 3 (.split 4 (.stop 0 65 68 0) (.stop 0 1793 3522 135370)) (.stop 0 322 452 0))) (.stop 1792 5121 88259 126533)),
(.split 4 (.split 5 (.stop 3392 3905 38915 92935) (.stop 97856 4865 178050 1232004)) (.stop 193 14660 8773 193)),
(.split 1 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 0 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 0 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 2 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 2 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853))⟩
set_option maxHeartbeats 1200000 in
theorem ban122 : Removed atlas 95 0 3 := removed (C:=cv122) (by decide +kernel)
def cv123 : Cover := ⟨(.split 0 (.split 2 (.stop 64 1 2882 1412) (.split 3 (.split 4 (.stop 0 65 68 0) (.stop 0 1793 3522 135370)) (.stop 0 322 452 0))) (.stop 1792 5121 88259 126533)),
(.split 14 (.stop 64 321 326 64) (.split 0 (.stop 320 193 1026 1156) (.stop 2624 897 2883 66183))),
(.split 1 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 11 (.stop 128 385 258 707) (.split 18 (.stop 256 1153 14339 19524) (.split 7 (.stop 1828160 8193 317954 13454020) (.stop 22208 36481 4355 753606)))),
(.split 0 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 0 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 2 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 2 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853))⟩
set_option maxHeartbeats 1200000 in
theorem ban123 : Removed atlas 95 2 3 := removed (C:=cv123) (by decide +kernel)
def cv124 : Cover := ⟨(.split 0 (.split 2 (.stop 64 1 2882 1412) (.split 3 (.split 4 (.stop 0 65 68 0) (.stop 0 1793 3522 135370)) (.stop 0 322 452 0))) (.stop 1792 5121 88259 126533)),
(.split 4 (.split 9 (.stop 1152 641 10690 4547) (.stop 193 8775 14664 193)) (.stop 193 14660 8773 193)),
(.split 1 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 6 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 0 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 0 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 2 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 2 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853))⟩
set_option maxHeartbeats 1200000 in
theorem ban124 : Removed atlas 96 3 3 := removed (C:=cv124) (by decide +kernel)
def cv125 : Cover := ⟨(.split 0 (.split 6 (.split 4 (.split 2 (.stop 8832 11457 19074 485700) (.stop 34560 6401 25538 67651)) (.stop 0 1793 3522 135368)) (.stop 512 2817 5826 49987)) (.stop 1792 5121 88259 126533)),
(.split 4 (.split 0 (.split 3 (.stop 0 65 66 0) (.stop 896 961 515 33801)) (.stop 4160 1793 450 101508)) (.stop 193 14660 8773 193)),
(.split 1 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 5 (.split 9 (.stop 256 705 13186 16131) (.stop 896 834 4 33798)) (.stop 0 3841 61764 100037)),
(.split 0 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 0 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 2 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 2 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853))⟩
set_option maxHeartbeats 1200000 in
theorem ban125 : Removed atlas 97 3 3 := removed (C:=cv125) (by decide +kernel)
def cv126 : Cover := ⟨(.split 0 (.split 2 (.stop 64 1 2882 1412) (.split 3 (.split 4 (.stop 0 65 68 0) (.stop 0 1793 3522 135370)) (.stop 0 322 452 0))) (.stop 1792 5121 88259 126533)),
(.split 4 (.split 9 (.stop 1152 1025 6274 12035) (.stop 193 8775 14664 193)) (.stop 193 14660 8773 193)),
(.split 1 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 5 (.stop 128 2497 834 5891) (.split 6 (.stop 704 129 16131 23492) (.stop 1856 577 1666 33796))),
(.split 0 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 0 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 2 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 2 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853))⟩
set_option maxHeartbeats 1200000 in
theorem ban126 : Removed atlas 98 3 3 := removed (C:=cv126) (by decide +kernel)
def cv127 : Cover := ⟨(.split 0 (.split 2 (.stop 64 1 2882 1412) (.split 3 (.split 4 (.stop 0 65 68 0) (.stop 0 1793 3522 135370)) (.stop 0 322 452 0))) (.stop 1792 5121 88259 126533)),
(.split 4 (.split 0 (.split 3 (.stop 0 65 66 0) (.stop 896 961 515 33801)) (.stop 4160 1793 450 101508)) (.stop 193 14660 8773 193)),
(.split 1 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 0 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 0 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 2 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 2 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853))⟩
set_option maxHeartbeats 1200000 in
theorem ban127 : Removed atlas 99 0 3 := removed (C:=cv127) (by decide +kernel)
def cv128 : Cover := ⟨(.split 0 (.split 2 (.stop 64 1 2882 1412) (.split 3 (.split 4 (.stop 0 65 68 0) (.stop 0 1793 3522 135370)) (.stop 0 322 452 0))) (.stop 1792 5121 88259 126533)),
(.split 14 (.stop 192 321 1090 192) (.split 4 (.stop 128 1089 2 4746) (.stop 193 14664 8777 193))),
(.split 1 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 21 (.stop 0 2817 3202 4547) (.split 4 (.stop 320 65 66 320) (.split 7 (.split 9 (.stop 116736 28737 57348 672648) (.split 23 (.split 20 (.stop 577344 326209 730882 480132) (.stop 0 450 1097 0)) (.stop 157184 400897 1015621 741450))) (.stop 0 2888 5834 0)))),
(.split 0 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 0 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 2 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 2 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853))⟩
set_option maxHeartbeats 1200000 in
theorem ban128 : Removed atlas 99 1 3 := removed (C:=cv128) (by decide +kernel)
def cv129 : Cover := ⟨(.split 0 (.split 7 (.stop 512 257 15618 3972) (.split 3 (.split 4 (.stop 0 65 68 0) (.stop 0 1793 3522 135370)) (.stop 28032 9281 33795 17092))) (.stop 1792 5121 88259 126533)),
(.split 4 (.split 0 (.split 3 (.stop 0 65 66 0) (.stop 896 961 515 33801)) (.stop 4160 1793 450 101508)) (.stop 193 14660 8773 193)),
(.split 1 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 8 (.stop 128 449 2498 2051) (.stop 128 1409 41154 26436)),
(.split 0 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 0 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 2 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 2 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853))⟩
set_option maxHeartbeats 1200000 in
theorem ban129 : Removed atlas 100 3 3 := removed (C:=cv129) (by decide +kernel)
def cv130 : Cover := ⟨(.split 0 (.split 2 (.stop 64 1 2882 1412) (.split 3 (.split 4 (.stop 0 65 68 0) (.stop 0 1793 3522 135370)) (.stop 0 322 452 0))) (.stop 1792 5121 88259 126533)),
(.split 4 (.split 0 (.split 3 (.stop 0 65 66 0) (.stop 896 961 515 33801)) (.stop 4160 1793 450 101508)) (.stop 193 14660 8773 193)),
(.split 1 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 0 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 0 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 2 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 2 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853))⟩
set_option maxHeartbeats 1200000 in
theorem ban130 : Removed atlas 101 0 3 := removed (C:=cv130) (by decide +kernel)
def cv131 : Cover := ⟨(.split 0 (.split 2 (.stop 64 1 2882 1412) (.split 18 (.split 4 (.split 3 (.stop 0 65 69 0) (.stop 0 324 454 0)) (.stop 0 1793 3522 135370)) (.stop 50048 21377 123586 1845831))) (.stop 1792 5121 88259 126533)),
(.split 14 (.stop 192 321 1090 192) (.split 4 (.stop 128 1089 2 4746) (.stop 193 14664 8777 193))),
(.split 1 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 18 (.stop 128 11393 1538 15875) (.split 3 (.stop 320832 4225 46850 2222659) (.split 9 (.stop 26432 45825 31490 1159878) (.stop 512 12417 14661 76489)))),
(.split 0 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 0 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 2 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 2 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853))⟩
set_option maxHeartbeats 1200000 in
theorem ban131 : Removed atlas 101 1 3 := removed (C:=cv131) (by decide +kernel)
def cv132 : Cover := ⟨(.split 0 (.split 2 (.stop 64 1 2882 1412) (.split 15 (.stop 67648 297729 7682 576195) (.split 4 (.split 3 (.stop 0 65 70 0) (.stop 0 325 455 0)) (.stop 0 1793 3522 135371)))) (.stop 1792 5121 88259 126533)),
(.split 14 (.stop 64 321 326 64) (.split 0 (.stop 320 193 1026 1156) (.stop 2624 897 2883 66183))),
(.split 1 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 11 (.stop 128 385 258 707) (.split 15 (.stop 64 257 2434 2627) (.stop 4736 193 498948 264901))),
(.split 0 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 0 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 2 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 2 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853))⟩
set_option maxHeartbeats 1200000 in
theorem ban132 : Removed atlas 101 2 3 := removed (C:=cv132) (by decide +kernel)
def cv133 : Cover := ⟨(.split 0 (.split 2 (.stop 64 1 2882 1412) (.split 6 (.split 4 (.stop 26304 33793 2370 42372) (.stop 0 1793 3522 135370)) (.stop 31744 7297 31490 2179))) (.stop 1792 5121 88259 126533)),
(.split 4 (.split 0 (.split 3 (.stop 0 65 66 0) (.stop 896 961 515 33801)) (.stop 4160 1793 450 101508)) (.stop 193 14660 8773 193)),
(.split 1 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 6 (.split 9 (.stop 1024 1281 19074 1411) (.stop 128 2945 1475 135368)) (.stop 320 1409 17602 45571)),
(.split 0 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 0 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 2 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 2 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853))⟩
set_option maxHeartbeats 1200000 in
theorem ban133 : Removed atlas 102 3 3 := removed (C:=cv133) (by decide +kernel)
def cv134 : Cover := ⟨(.split 0 (.split 5 (.split 2 (.stop 0 129 2627 3845) (.stop 40320 8065 150082 2475846)) (.stop 15424 833 24962 39685)) (.stop 1792 5121 88259 126533)),
(.split 4 (.split 0 (.split 3 (.stop 0 65 66 0) (.stop 896 961 515 33801)) (.stop 4160 1793 450 101508)) (.stop 193 14660 8773 193)),
(.split 1 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 4 (.stop 0 897 1026 1475) (.split 9 (.stop 91200 17665 47236 1786949) (.stop 256 13315 8773 161865))),
(.split 0 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 0 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 2 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 2 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853))⟩
set_option maxHeartbeats 1200000 in
theorem ban134 : Removed atlas 103 3 3 := removed (C:=cv134) (by decide +kernel)
def cv135 : Cover := ⟨(.split 0 (.split 2 (.stop 64 1 2882 1412) (.split 3 (.split 4 (.stop 0 65 68 0) (.stop 0 1793 3522 135370)) (.stop 0 322 452 0))) (.stop 1792 5121 88259 126533)),
(.split 4 (.split 0 (.split 3 (.stop 0 65 66 0) (.stop 896 961 515 33801)) (.stop 4160 1793 450 101508)) (.stop 193 14660 8773 193)),
(.split 1 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 0 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 0 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 2 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 2 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853))⟩
set_option maxHeartbeats 1200000 in
theorem ban135 : Removed atlas 104 0 3 := removed (C:=cv135) (by decide +kernel)
def cv136 : Cover := ⟨(.split 0 (.split 20 (.split 19 (.split 4 (.stop 128 65 323 128) (.stop 0 1793 3522 135369)) (.stop 24704 56193 50114 135364)) (.stop 9536 449 763907 702084)) (.stop 1792 5121 88259 126533)),
(.split 14 (.stop 64 321 326 64) (.split 0 (.stop 320 193 1026 1156) (.stop 2624 897 2883 66183))),
(.split 1 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 6 (.stop 0 321 1155 516) (.split 18 (.stop 8960 3585 510595 602308) (.stop 37376 97345 441539 5338885))),
(.split 0 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 0 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 2 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 2 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853))⟩
set_option maxHeartbeats 1200000 in
theorem ban136 : Removed atlas 104 2 3 := removed (C:=cv136) (by decide +kernel)
def cv137 : Cover := ⟨(.split 1 (.split 5 (.stop 0 1 194 195) (.split 2 (.stop 141248 30977 125698 4913479) (.stop 25856 11009 47043 2252102))) (.stop 1792 5121 88258 126532)),
(.split 4 (.split 8 (.stop 4800 4033 29954 27011) (.stop 128 769 13187 16136)) (.stop 192 8772 14661 192)),
(.split 5 (.stop 0 897 130 1923) (.split 6 (.stop 704 129 23491 16132) (.stop 1856 577 1666 33797))),
(.split 0 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 3 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 3 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 1 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 1 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284))⟩
set_option maxHeartbeats 1200000 in
theorem ban137 : Removed atlas 105 3 3 := removed (C:=cv137) (by decide +kernel)
def cv138 : Cover := ⟨(.split 1 (.split 6 (.split 2 (.split 4 (.stop 0 65 67 0) (.stop 1792 1 3523 135370)) (.stop 32000 2817 47042 1733957)) (.stop 25984 106625 91202 2172611)) (.stop 1792 5121 88258 126532)),
(.split 4 (.split 1 (.split 2 (.stop 0 65 66 0) (.stop 896 961 515 33801)) (.stop 4160 1793 450 101507)) (.stop 192 8772 14661 192)),
(.split 5 (.split 9 (.stop 256 705 16130 13187) (.stop 896 834 4 33797)) (.stop 0 3841 100036 61765)),
(.split 0 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 3 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 3 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 1 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 1 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284))⟩
set_option maxHeartbeats 1200000 in
theorem ban138 : Removed atlas 106 3 3 := removed (C:=cv138) (by decide +kernel)
def cv139 : Cover := ⟨(.split 1 (.split 3 (.stop 64 1 2883 1413) (.split 7 (.stop 67648 74625 1922 166723) (.stop 106304 385 95618 793352))) (.stop 1792 5121 88258 126532)),
(.split 4 (.split 1 (.split 2 (.stop 0 65 66 0) (.stop 896 961 515 33801)) (.stop 4160 1793 450 101507)) (.stop 192 8772 14661 192)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 0 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 3 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 3 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 1 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 1 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284))⟩
set_option maxHeartbeats 1200000 in
theorem ban139 : Removed atlas 107 0 3 := removed (C:=cv139) (by decide +kernel)
def cv140 : Cover := ⟨(.split 1 (.split 3 (.stop 64 1 2883 1413) (.split 2 (.split 4 (.stop 0 65 68 0) (.stop 1792 1 3523 135371)) (.stop 0 322 452 0))) (.stop 1792 5121 88258 126532)),
(.split 4 (.split 9 (.stop 1088 1217 20482 29959) (.stop 10496 41089 88260 568133)) (.stop 192 8772 14661 192)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 0 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 3 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 3 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 1 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 1 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284))⟩
set_option maxHeartbeats 1200000 in
theorem ban140 : Removed atlas 108 0 3 := removed (C:=cv140) (by decide +kernel)
def cv141 : Cover := ⟨(.split 1 (.split 19 (.split 4 (.stop 54656 24961 84610 114755) (.stop 1792 1 3523 135369)) (.stop 192 5377 2 609350)) (.stop 1792 5121 88258 126532)),
(.split 18 (.stop 192 2561 8578 4804) (.stop 14528 1025 295810 741828)),
(.split 12 (.stop 0 129 2 195) (.split 9 (.stop 256 513 2563 5060) (.stop 27008 897 135365 353222))),
(.split 0 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 3 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 3 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 1 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 1 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284))⟩
set_option maxHeartbeats 1200000 in
theorem ban141 : Removed atlas 108 1 3 := removed (C:=cv141) (by decide +kernel)
def cv142 : Cover := ⟨(.split 1 (.split 3 (.stop 64 1 2883 1413) (.split 2 (.split 4 (.stop 0 65 68 0) (.stop 1792 1 3523 135371)) (.stop 0 322 452 0))) (.stop 1792 5121 88258 126532)),
(.split 4 (.split 1 (.split 2 (.stop 0 65 66 0) (.stop 896 961 515 33801)) (.stop 4160 1793 450 101507)) (.stop 192 8772 14661 192)),
(.split 7 (.split 2 (.stop 448 1025 1218 22020) (.stop 26624 39425 26434 1206980)) (.stop 320 1409 45570 17603)),
(.split 0 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 3 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 3 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 1 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 1 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284))⟩
set_option maxHeartbeats 1200000 in
theorem ban142 : Removed atlas 109 3 3 := removed (C:=cv142) (by decide +kernel)
def cv143 : Cover := ⟨(.split 1 (.split 3 (.stop 64 1 2883 1413) (.split 2 (.split 4 (.stop 0 65 68 0) (.stop 1792 1 3523 135371)) (.stop 0 322 452 0))) (.stop 1792 5121 88258 126532)),
(.split 4 (.split 9 (.stop 1088 1217 27394 23047) (.stop 2816 12801 29380 164810)) (.stop 192 8772 14661 192)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 0 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 3 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 3 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 1 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 1 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284))⟩
set_option maxHeartbeats 1200000 in
theorem ban143 : Removed atlas 110 0 3 := removed (C:=cv143) (by decide +kernel)
def cv144 : Cover := ⟨(.split 1 (.split 3 (.stop 64 1 2883 1413) (.split 2 (.split 4 (.stop 0 65 68 0) (.stop 1792 1 3523 135371)) (.stop 0 322 452 0))) (.stop 1792 5121 88258 126532)),
(.split 4 (.split 8 (.stop 512 769 706 6983) (.stop 0 5633 2882 147139)) (.stop 192 8772 14661 192)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 0 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 3 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 3 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 1 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 1 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284))⟩
set_option maxHeartbeats 1200000 in
theorem ban144 : Removed atlas 111 0 3 := removed (C:=cv144) (by decide +kernel)
def cv145 : Cover := ⟨(.split 1 (.split 15 (.stop 512 577 90051 512) (.split 2 (.stop 270272 371073 10626 1870403) (.stop 495488 6017 182466 23743301))) (.stop 1792 5121 88258 126532)),
(.split 14 (.stop 192 321 1090 192) (.split 1 (.stop 2240 17793 2178 58314) (.stop 21824 9857 11714 522502))),
(.split 12 (.stop 0 129 2 195) (.split 6 (.split 4 (.stop 80192 55233 222082 68995) (.split 18 (.split 0 (.split 5 (.stop 50432 4353 8386 323785) (.stop 704 1 515 33803)) (.stop 19328 120321 79426 1498441)) (.stop 14912 66817 152578 97092))) (.stop 0 2885 5831 0))),
(.split 0 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 3 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 3 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 1 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 1 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284))⟩
set_option maxHeartbeats 1200000 in
theorem ban145 : Removed atlas 111 1 3 := removed (C:=cv145) (by decide +kernel)
def cv146 : Cover := ⟨(.split 1 (.split 3 (.stop 64 1 2883 1413) (.split 11 (.split 4 (.split 2 (.stop 0 65 69 0) (.stop 0 324 454 0)) (.stop 1792 1 3523 135371)) (.stop 26432 19073 898 7428))) (.stop 1792 5121 88258 126532)),
(.split 14 (.stop 64 321 326 64) (.split 0 (.stop 1728 2945 7430 17353) (.stop 1792 193 27909 70599))),
(.split 19 (.split 9 (.stop 0 1 4738 2947) (.stop 22400 897 29380 1360069)) (.stop 320 258 1413 58822)),
(.split 0 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 3 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 3 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 1 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 1 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284))⟩
set_option maxHeartbeats 1200000 in
theorem ban146 : Removed atlas 111 2 3 := removed (C:=cv146) (by decide +kernel)
def cv147 : Cover := ⟨(.split 1 (.split 3 (.stop 64 1 2883 1413) (.split 2 (.split 4 (.stop 0 65 68 0) (.stop 1792 1 3523 135371)) (.stop 0 322 452 0))) (.stop 1792 5121 88258 126532)),
(.split 4 (.split 1 (.split 2 (.stop 0 65 66 0) (.stop 896 961 515 33801)) (.stop 4160 1793 450 101507)) (.stop 192 8772 14661 192)),
(.split 5 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 0 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 3 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 3 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 1 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 1 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284))⟩
set_option maxHeartbeats 1200000 in
theorem ban147 : Removed atlas 112 3 3 := removed (C:=cv147) (by decide +kernel)
def cv148 : Cover := ⟨(.split 1 (.split 3 (.stop 64 1 2883 1413) (.split 2 (.split 4 (.stop 0 65 68 0) (.stop 1792 1 3523 135371)) (.stop 0 322 452 0))) (.stop 1792 5121 88258 126532)),
(.split 4 (.split 9 (.stop 1152 641 4546 10691) (.stop 192 14663 8776 192)) (.stop 192 8772 14661 192)),
(.split 5 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 0 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 3 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 3 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 1 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 1 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284))⟩
set_option maxHeartbeats 1200000 in
theorem ban148 : Removed atlas 113 3 3 := removed (C:=cv148) (by decide +kernel)
def cv149 : Cover := ⟨(.split 1 (.split 3 (.stop 64 1 2883 1413) (.split 2 (.split 4 (.stop 0 65 68 0) (.stop 1792 1 3523 135371)) (.stop 0 322 452 0))) (.stop 1792 5121 88258 126532)),
(.split 4 (.split 5 (.stop 1728 1153 2690 15877) (.stop 768 129 16131 13192)) (.stop 192 8772 14661 192)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 0 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 3 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 3 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 1 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 1 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284))⟩
set_option maxHeartbeats 1200000 in
theorem ban149 : Removed atlas 114 0 3 := removed (C:=cv149) (by decide +kernel)
def cv150 : Cover := ⟨(.split 1 (.split 3 (.stop 64 1 2883 1413) (.split 2 (.split 4 (.stop 0 65 68 0) (.stop 1792 1 3523 135371)) (.stop 0 322 452 0))) (.stop 1792 5121 88258 126532)),
(.split 14 (.stop 192 321 1090 192) (.split 1 (.stop 2240 17793 2178 58314) (.stop 21824 9857 11714 522502))),
(.split 12 (.stop 0 129 2 195) (.split 20 (.stop 256 1153 19523 14340) (.split 2 (.stop 1828160 8193 317954 13454020) (.stop 22208 36481 4355 753607)))),
(.split 0 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 3 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 3 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 1 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 1 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284))⟩
set_option maxHeartbeats 1200000 in
theorem ban150 : Removed atlas 114 1 3 := removed (C:=cv150) (by decide +kernel)
def cv151 : Cover := ⟨(.split 1 (.split 3 (.stop 64 1 2883 1413) (.split 2 (.split 4 (.stop 0 65 68 0) (.stop 1792 1 3523 135371)) (.stop 0 322 452 0))) (.stop 1792 5121 88258 126532)),
(.split 4 (.split 9 (.stop 1152 1025 12034 6275) (.stop 192 14663 8776 192)) (.stop 192 8772 14661 192)),
(.split 5 (.stop 0 961 1474 259) (.split 6 (.stop 2112 2817 514 135366) (.stop 1664 577 1858 33796))),
(.split 0 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 3 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 3 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 1 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 1 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284))⟩
set_option maxHeartbeats 1200000 in
theorem ban151 : Removed atlas 115 3 3 := removed (C:=cv151) (by decide +kernel)
def cv152 : Cover := ⟨(.split 1 (.split 5 (.split 4 (.split 3 (.stop 8832 11457 19074 485701) (.stop 34560 6401 25538 67651)) (.stop 1792 1 3523 135369)) (.stop 40960 104961 141250 850755)) (.stop 1792 5121 88258 126532)),
(.split 4 (.split 1 (.split 2 (.stop 0 65 66 0) (.stop 896 961 515 33801)) (.stop 4160 1793 450 101507)) (.stop 192 8772 14661 192)),
(.split 6 (.split 9 (.stop 256 705 13186 16131) (.stop 256 835 1284 33798)) (.stop 0 3841 61764 100037)),
(.split 0 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 3 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 3 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 1 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 1 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284))⟩
set_option maxHeartbeats 1200000 in
theorem ban152 : Removed atlas 116 3 3 := removed (C:=cv152) (by decide +kernel)
def cv153 : Cover := ⟨(.split 1 (.split 8 (.stop 512 257 15619 3973) (.split 2 (.split 4 (.stop 0 65 68 0) (.stop 1792 1 3523 135371)) (.stop 28032 9281 33795 17092))) (.stop 1792 5121 88258 126532)),
(.split 4 (.split 1 (.split 2 (.stop 0 65 66 0) (.stop 896 961 515 33801)) (.stop 4160 1793 450 101507)) (.stop 192 8772 14661 192)),
(.split 7 (.stop 128 449 2498 2051) (.stop 128 1409 41154 26436)),
(.split 0 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 3 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 3 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 1 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 1 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284))⟩
set_option maxHeartbeats 1200000 in
theorem ban153 : Removed atlas 117 3 3 := removed (C:=cv153) (by decide +kernel)
def cv154 : Cover := ⟨(.split 1 (.split 3 (.stop 64 1 2883 1413) (.split 2 (.split 4 (.stop 0 65 68 0) (.stop 1792 1 3523 135371)) (.stop 0 322 452 0))) (.stop 1792 5121 88258 126532)),
(.split 4 (.split 1 (.split 2 (.stop 0 65 66 0) (.stop 896 961 515 33801)) (.stop 4160 1793 450 101507)) (.stop 192 8772 14661 192)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 0 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 3 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 3 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 1 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 1 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284))⟩
set_option maxHeartbeats 1200000 in
theorem ban154 : Removed atlas 118 0 3 := removed (C:=cv154) (by decide +kernel)
def cv155 : Cover := ⟨(.split 1 (.split 3 (.stop 64 1 2883 1413) (.split 5 (.split 4 (.stop 26304 33793 2370 42372) (.stop 1792 1 3523 135371)) (.stop 31744 7297 31490 2179))) (.stop 1792 5121 88258 126532)),
(.split 4 (.split 1 (.split 2 (.stop 0 65 66 0) (.stop 896 961 515 33801)) (.stop 4160 1793 450 101507)) (.stop 192 8772 14661 192)),
(.split 5 (.split 9 (.stop 1024 1281 19074 1411) (.stop 2944 129 1474 135368)) (.stop 320 1409 17602 45571)),
(.split 0 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 3 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 3 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 1 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 1 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284))⟩
set_option maxHeartbeats 1200000 in
theorem ban155 : Removed atlas 119 3 3 := removed (C:=cv155) (by decide +kernel)
def cv156 : Cover := ⟨(.split 1 (.split 23 (.split 2 (.split 4 (.stop 0 65 67 0) (.stop 1792 1 3523 135370)) (.stop 140608 53313 101506 133507)) (.stop 80000 20097 126530 10574788)) (.stop 1792 5121 88258 126532)),
(.split 4 (.split 24 (.stop 384 513 322 14917) (.stop 3840 14977 4418 1218759)) (.stop 192 8772 14661 192)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 0 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 3 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 3 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 1 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 1 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284))⟩
set_option maxHeartbeats 1200000 in
theorem ban156 : Removed atlas 120 0 3 := removed (C:=cv156) (by decide +kernel)
def cv157 : Cover := ⟨(.split 1 (.split 3 (.stop 64 1 2883 1413) (.split 2 (.split 4 (.stop 0 65 68 0) (.stop 1792 1 3523 135371)) (.stop 0 322 452 0))) (.stop 1792 5121 88258 126532)),
(.split 14 (.stop 192 321 1090 192) (.split 1 (.stop 2240 17793 2178 58314) (.stop 21824 9857 11714 522502))),
(.split 15 (.stop 0 2049 4098 451) (.stop 1664 14657 401794 1258501)),
(.split 0 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 3 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 3 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 1 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 1 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284))⟩
set_option maxHeartbeats 1200000 in
theorem ban157 : Removed atlas 120 1 3 := removed (C:=cv157) (by decide +kernel)
def cv158 : Cover := ⟨(.split 1 (.split 3 (.stop 64 1 2883 1413) (.split 11 (.split 4 (.split 2 (.stop 0 65 69 0) (.stop 0 324 454 0)) (.stop 1792 1 3523 135371)) (.stop 26432 19073 898 7428))) (.stop 1792 5121 88258 126532)),
(.split 14 (.stop 64 321 326 64) (.split 0 (.stop 1728 2945 7430 17353) (.stop 1792 193 27909 70599))),
(.split 24 (.split 20 (.stop 896 4993 269314 92675) (.split 9 (.stop 1216 129 21892 15301) (.stop 142208 4737 43973 16582))) (.stop 320 258 1413 58822)),
(.split 0 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 3 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 3 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 1 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 1 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284))⟩
set_option maxHeartbeats 1200000 in
theorem ban158 : Removed atlas 120 2 3 := removed (C:=cv158) (by decide +kernel)
def cv159 : Cover := ⟨(.split 1 (.split 6 (.split 2 (.stop 7232 14657 1538 410630) (.stop 29312 9345 47042 1610309)) (.stop 15424 833 24962 39686)) (.stop 1792 5121 88258 126532)),
(.split 4 (.split 1 (.split 2 (.stop 0 65 66 0) (.stop 896 961 515 33801)) (.stop 4160 1793 450 101507)) (.stop 192 8772 14661 192)),
(.split 4 (.stop 0 897 1026 1475) (.split 9 (.stop 126528 53121 83843 3688773) (.stop 256 3970 2884 44105))),
(.split 0 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 3 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 3 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 1 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 1 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284))⟩
set_option maxHeartbeats 1200000 in
theorem ban159 : Removed atlas 122 3 3 := removed (C:=cv159) (by decide +kernel)
def cv160 : Cover := ⟨(.split 3 (.split 4 (.split 0 (.stop 0 65 66 0) (.split 7 (.stop 141248 20993 146434 3888968) (.stop 5504 3457 5827 397383))) (.stop 704 578 39687 1416)) (.stop 2560 513 82370 44099)),
(.split 4 (.split 7 (.stop 6336 4033 50434 14211) (.stop 128 769 13188 16136)) (.stop 193 14660 8773 193)),
(.split 0 (.stop 0 897 130 1923) (.split 1 (.stop 704 129 23491 16132) (.stop 1856 577 1666 33797))),
(.split 1 (.split 4 (.stop 256 705 16130 13187) (.stop 256 835 1284 33797)) (.stop 0 3841 100036 61765)),
(.split 7 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 9 (.stop 0 2049 1282 1027) (.stop 128 513 1155 33797)),
(.split 3 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 512 129 1154 33797))⟩
set_option maxHeartbeats 1200000 in
theorem ban160 : Removed atlas 123 3 3 := removed (C:=cv160) (by decide +kernel)
def cv161 : Cover := ⟨(.split 3 (.split 19 (.split 0 (.stop 128 65 322 128) (.split 5 (.stop 67648 5761 25730 13635) (.stop 22016 64513 94147 5060679))) (.stop 2496 8194 3331 1218759)) (.stop 2560 513 82370 44099)),
(.split 4 (.split 9 (.stop 832 1217 11651 29831) (.stop 61568 30977 11586 135364)) (.stop 193 14660 8773 193)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 0 (.stop 0 5313 3330 515) (.split 18 (.stop 2944 3009 148612 169221) (.stop 0 579 11717 0))),
(.split 8 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187)),
(.split 3 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 512 129 1154 33797))⟩
set_option maxHeartbeats 1200000 in
theorem ban161 : Removed atlas 124 0 3 := removed (C:=cv161) (by decide +kernel)
def cv162 : Cover := ⟨(.split 3 (.split 11 (.stop 960 1 194 2435) (.split 15 (.stop 6720 22273 66818 8003) (.stop 9536 449 702087 763912))) (.stop 2560 513 82370 44099)),
(.split 14 (.stop 192 321 1090 192) (.split 3 (.stop 320 897 962 515) (.stop 704 4737 19076 132424))),
(.split 0 (.stop 0 897 130 1923) (.split 1 (.stop 704 129 23491 16132) (.stop 1856 577 1666 33797))),
(.split 1 (.split 4 (.stop 256 705 16130 13187) (.stop 256 835 1284 33797)) (.stop 0 3841 100036 61765)),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 8 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187)),
(.split 3 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 512 129 1154 33797))⟩
set_option maxHeartbeats 1200000 in
theorem ban162 : Removed atlas 124 1 3 := removed (C:=cv162) (by decide +kernel)
def cv163 : Cover := ⟨(.split 3 (.split 24 (.split 5 (.stop 1408 449 130 5827) (.split 0 (.stop 128 67 324 128) (.stop 896 7681 3907 344391))) (.stop 2496 8194 3331 1218759)) (.stop 2560 513 82370 44099)),
(.split 4 (.split 3 (.split 0 (.stop 0 65 66 0) (.stop 2496 2049 3266 101509)) (.stop 128 577 1666 33800)) (.stop 193 14660 8773 193)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 0 (.stop 0 5313 3330 515) (.split 18 (.stop 33792 40641 1794 858116) (.stop 272000 641 88259 26681412))),
(.split 5 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612)),
(.split 3 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 512 129 1154 33797))⟩
set_option maxHeartbeats 1200000 in
theorem ban163 : Removed atlas 125 0 3 := removed (C:=cv163) (by decide +kernel)
def cv164 : Cover := ⟨(.split 3 (.split 11 (.stop 960 1 194 2435) (.split 0 (.split 4 (.stop 0 65 68 0) (.stop 576 450 4 33802)) (.stop 128 897 5827 44104))) (.stop 2560 513 82370 44099)),
(.split 18 (.stop 192 2561 8578 4804) (.stop 14528 1025 295810 741828)),
(.split 0 (.stop 0 897 130 1923) (.split 1 (.stop 704 129 23491 16132) (.stop 1856 577 1666 33797))),
(.split 1 (.split 4 (.stop 256 705 16130 13187) (.stop 256 835 1284 33797)) (.stop 0 3841 100036 61765)),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 5 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612)),
(.split 3 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 512 129 1154 33797))⟩
set_option maxHeartbeats 1200000 in
theorem ban164 : Removed atlas 125 1 3 := removed (C:=cv164) (by decide +kernel)
def cv165 : Cover := ⟨(.split 3 (.split 7 (.stop 192 129 1474 771) (.split 0 (.stop 110336 36545 8770 1844358) (.split 12 (.stop 47040 2049 4610 191305) (.stop 1409 324 17608 1409)))) (.stop 2560 513 82370 44099)),
(.split 14 (.stop 64 321 326 64) (.split 4 (.stop 1472 1793 15428 41990) (.stop 705 14661 26441 705))),
(.split 0 (.stop 0 897 130 1923) (.split 1 (.stop 704 129 23491 16132) (.stop 1856 577 1666 33797))),
(.split 23 (.stop 128 12929 5762 1475) (.stop 1664 14657 401795 1258500)),
(.split 24 (.stop 0 8577 10690 4547) (.stop 576 3586 203076 163335)),
(.split 12 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 3 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 512 129 1154 33797))⟩
set_option maxHeartbeats 1200000 in
theorem ban165 : Removed atlas 126 2 3 := removed (C:=cv165) (by decide +kernel)
def cv166 : Cover := ⟨(.split 3 (.split 5 (.split 4 (.stop 2048 2881 386 45574) (.stop 704 578 39688 1417)) (.stop 4864 58625 91202 79429)) (.stop 2560 513 82370 44099)),
(.split 4 (.split 3 (.split 0 (.stop 0 65 66 0) (.stop 2496 2049 3266 101509)) (.stop 128 577 1666 33800)) (.stop 193 14660 8773 193)),
(.split 0 (.stop 0 897 130 1923) (.split 1 (.stop 704 129 23491 16132) (.stop 1856 577 1666 33797))),
(.split 1 (.split 4 (.stop 256 705 16130 13187) (.stop 256 835 1284 33797)) (.stop 0 3841 100036 61765)),
(.split 5 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 8 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0)),
(.split 3 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 512 129 1154 33797))⟩
set_option maxHeartbeats 1200000 in
theorem ban166 : Removed atlas 127 3 3 := removed (C:=cv166) (by decide +kernel)
def cv167 : Cover := ⟨(.split 3 (.split 4 (.split 0 (.stop 0 65 66 0) (.split 7 (.stop 91200 37377 28162 2299206) (.stop 25088 144257 214851 4177481))) (.stop 704 578 39687 1416)) (.stop 2560 513 82370 44099)),
(.split 4 (.split 3 (.split 0 (.stop 0 65 66 0) (.stop 2496 2049 3266 101509)) (.stop 128 577 1666 33800)) (.stop 193 14660 8773 193)),
(.split 0 (.stop 0 897 130 1923) (.split 1 (.stop 704 129 23491 16132) (.stop 1856 577 1666 33797))),
(.split 6 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 7 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 0 (.stop 0 4993 3010 195) (.split 7 (.stop 1216 513 16580 20613) (.stop 192 45697 58819 696197))),
(.split 3 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 512 129 1154 33797))⟩
set_option maxHeartbeats 1200000 in
theorem ban167 : Removed atlas 128 3 3 := removed (C:=cv167) (by decide +kernel)
def cv168 : Cover := ⟨(.split 3 (.split 19 (.split 0 (.stop 128 65 322 128) (.split 5 (.stop 23488 1281 24322 791880) (.stop 128 449 1155 47559))) (.stop 2496 8194 3331 1218759)) (.stop 2560 513 82370 44099)),
(.split 4 (.split 24 (.stop 832 3393 40835 80775) (.stop 576 8834 33796 195717)) (.stop 193 14660 8773 193)),
(.split 5 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 0 (.stop 0 5313 3330 515) (.split 18 (.stop 2944 3009 148612 169221) (.stop 0 579 11717 0))),
(.split 6 (.stop 0 897 1986 707) (.stop 512 1537 44098 11716)),
(.split 3 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 512 129 1154 33797))⟩
set_option maxHeartbeats 1200000 in
theorem ban168 : Removed atlas 129 0 3 := removed (C:=cv168) (by decide +kernel)
def cv169 : Cover := ⟨(.split 3 (.split 11 (.stop 960 1 194 2435) (.split 0 (.split 4 (.stop 0 65 68 0) (.stop 576 450 4 33802)) (.stop 128 897 5827 44104))) (.stop 2560 513 82370 44099)),
(.split 14 (.stop 192 321 1090 192) (.split 3 (.stop 320 897 962 515) (.stop 704 4737 19076 132424))),
(.split 5 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 1 (.split 4 (.stop 256 705 16130 13187) (.stop 256 835 1284 33797)) (.stop 0 3841 100036 61765)),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 6 (.stop 0 897 1986 707) (.stop 512 1537 44098 11716)),
(.split 3 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 512 129 1154 33797))⟩
set_option maxHeartbeats 1200000 in
theorem ban169 : Removed atlas 129 1 3 := removed (C:=cv169) (by decide +kernel)
def cv170 : Cover := ⟨(.split 15 (.stop 0 65 3202 1732) (.split 11 (.stop 100032 1 3842 185411) (.stop 512 1 1860 1094))),
(.split 14 (.stop 64 321 326 64) (.split 4 (.stop 1472 1793 15428 41990) (.stop 705 14661 26441 705))),
(.split 5 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 1 (.split 4 (.stop 256 705 16130 13187) (.stop 256 835 1284 33797)) (.stop 0 3841 100036 61765)),
(.split 19 (.stop 0 6849 4738 3587) (.stop 14080 13186 1474885 26439)),
(.split 6 (.stop 0 897 1986 707) (.stop 512 1537 44098 11716)),
(.split 3 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 512 129 1154 33797))⟩
set_option maxHeartbeats 1200000 in
theorem ban170 : Removed atlas 129 2 3 := removed (C:=cv170) (by decide +kernel)
def cv171 : Cover := ⟨(.split 3 (.split 4 (.split 6 (.split 0 (.stop 0 66 67 0) (.stop 50816 115073 203074 36931)) (.stop 384 5249 5826 244293)) (.stop 704 578 39687 1416)) (.stop 2560 513 82370 44099)),
(.split 4 (.split 5 (.stop 2624 3905 17027 92551) (.stop 114368 21761 178050 251652)) (.stop 193 14660 8773 193)),
(.split 5 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 1 (.split 4 (.stop 256 705 16130 13187) (.stop 256 835 1284 33797)) (.stop 0 3841 100036 61765)),
(.split 6 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 6 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 3 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 512 129 1154 33797))⟩
set_option maxHeartbeats 1200000 in
theorem ban171 : Removed atlas 130 3 3 := removed (C:=cv171) (by decide +kernel)
def cv172 : Cover := ⟨(.split 3 (.split 7 (.stop 192 129 3 8389) (.split 4 (.split 0 (.stop 0 65 68 0) (.stop 11136 49473 101507 113861)) (.stop 97664 77698 2884 4995913))) (.stop 2560 513 82370 44099)),
(.split 4 (.split 9 (.stop 1536 641 16642 1667) (.stop 193 8775 14664 193)) (.stop 193 14660 8773 193)),
(.split 0 (.stop 0 897 130 1923) (.split 1 (.stop 704 129 23491 16132) (.stop 1856 577 1666 33797))),
(.split 6 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 7 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 7 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 3 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 512 129 1154 33797))⟩
set_option maxHeartbeats 1200000 in
theorem ban172 : Removed atlas 131 3 3 := removed (C:=cv172) (by decide +kernel)
def cv173 : Cover := ⟨(.split 3 (.split 20 (.split 0 (.stop 89088 10241 18882 1466053) (.split 18 (.stop 960 897 386 67656) (.stop 0 67 453 0))) (.stop 36800 2881 110338 1558787)) (.stop 2560 513 82370 44099)),
(.split 4 (.split 9 (.stop 1536 1025 2626 18755) (.stop 192 14663 8776 192)) (.stop 193 14660 8773 193)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 0 (.stop 0 5313 3330 515) (.split 18 (.stop 2944 3009 148612 169221) (.stop 0 579 11717 0))),
(.split 18 (.stop 0 4609 6466 1219) (.stop 1856 769 176578 30852)),
(.split 3 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 512 129 1154 33797))⟩
set_option maxHeartbeats 1200000 in
theorem ban173 : Removed atlas 132 0 3 := removed (C:=cv173) (by decide +kernel)
def cv174 : Cover := ⟨(.split 3 (.split 11 (.stop 960 1 194 2435) (.split 0 (.split 4 (.stop 0 65 68 0) (.stop 576 450 4 33802)) (.stop 128 897 5827 44104))) (.stop 2560 513 82370 44099)),
(.split 14 (.stop 192 321 1090 192) (.split 3 (.stop 320 897 962 515) (.stop 704 4737 19076 132424))),
(.split 0 (.stop 0 897 130 1923) (.split 1 (.stop 704 129 23491 16132) (.stop 1856 577 1666 33797))),
(.split 19 (.stop 0 3585 130 2243) (.stop 896 5249 1218 406213)),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 15 (.stop 0 1985 5506 4995) (.stop 12032 36353 1616195 2640709)),
(.split 3 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 512 129 1154 33797))⟩
set_option maxHeartbeats 1200000 in
theorem ban174 : Removed atlas 132 1 3 := removed (C:=cv174) (by decide +kernel)
def cv175 : Cover := ⟨(.split 3 (.split 9 (.split 0 (.split 4 (.stop 0 65 67 0) (.stop 576 450 4 33801)) (.stop 1536 49153 47042 1533767)) (.stop 40384 31682 1412 2041606)) (.stop 2560 513 82370 44099)),
(.split 4 (.split 9 (.stop 1536 1025 12226 9155) (.stop 193 8775 14664 193)) (.stop 193 14660 8773 193)),
(.split 0 (.stop 0 897 130 1923) (.split 1 (.stop 704 129 23491 16132) (.stop 1856 577 1666 33797))),
(.split 1 (.split 4 (.stop 256 705 16130 13187) (.stop 256 835 1284 33797)) (.stop 0 3841 100036 61765)),
(.split 9 (.stop 0 2049 1282 1027) (.stop 512 129 1154 33797)),
(.split 8 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 3 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 512 129 1154 33797))⟩
set_option maxHeartbeats 1200000 in
theorem ban175 : Removed atlas 133 3 3 := removed (C:=cv175) (by decide +kernel)
def cv176 : Cover := ⟨(.split 3 (.split 11 (.stop 960 1 194 2435) (.split 0 (.split 4 (.stop 0 65 68 0) (.stop 576 450 4 33802)) (.stop 128 897 5827 44104))) (.stop 2560 513 82370 44099)),
(.split 14 (.stop 192 321 1090 192) (.split 3 (.stop 320 897 962 515) (.stop 704 4737 19076 132424))),
(.split 7 (.stop 128 449 2498 2051) (.stop 128 1409 41154 26436)),
(.split 1 (.split 4 (.stop 256 705 16130 13187) (.stop 256 835 1284 33797)) (.stop 0 3841 100036 61765)),
(.split 5 (.stop 0 2945 1538 260) (.stop 1344 129 42627 52932)),
(.split 18 (.stop 0 257 3010 196) (.stop 896 1409 79426 70596)),
(.split 3 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 512 129 1154 33797))⟩
set_option maxHeartbeats 1200000 in
theorem ban176 : Removed atlas 134 1 3 := removed (C:=cv176) (by decide +kernel)
def cv177 : Cover := ⟨(.split 3 (.split 4 (.split 12 (.stop 2880 449 2 4356) (.split 0 (.stop 0 67 68 0) (.stop 2816 23169 91203 1033287))) (.stop 704 578 39687 1416)) (.stop 2560 513 82370 44099)),
(.split 14 (.stop 64 321 326 64) (.split 4 (.stop 1472 1793 15428 41990) (.stop 705 14661 26441 705))),
(.split 7 (.stop 128 449 2498 2051) (.stop 128 1409 41154 26436)),
(.split 1 (.split 4 (.stop 256 705 16130 13187) (.stop 256 835 1284 33797)) (.stop 0 3841 100036 61765)),
(.split 5 (.stop 0 2945 1538 260) (.stop 1344 129 42627 52932)),
(.split 12 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 3 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 512 129 1154 33797))⟩
set_option maxHeartbeats 1200000 in
theorem ban177 : Removed atlas 134 2 3 := removed (C:=cv177) (by decide +kernel)
def cv178 : Cover := ⟨(.split 3 (.split 24 (.split 18 (.stop 88256 41665 300418 3325188) (.split 0 (.stop 128 67 324 128) (.stop 23168 192641 47042 8322633))) (.stop 2496 8194 3331 1218759)) (.stop 2560 513 82370 44099)),
(.split 4 (.split 3 (.split 0 (.stop 0 65 66 0) (.stop 2496 2049 3266 101509)) (.stop 128 577 1666 33800)) (.stop 193 14660 8773 193)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 8 (.stop 128 449 2498 2051) (.stop 128 1409 41154 26436)),
(.split 18 (.stop 0 6145 5762 1156) (.stop 256 65 10243 29380)),
(.split 5 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 3 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 512 129 1154 33797))⟩
set_option maxHeartbeats 1200000 in
theorem ban178 : Removed atlas 135 0 3 := removed (C:=cv178) (by decide +kernel)
def cv179 : Cover := ⟨(.split 20 (.stop 0 1601 66 3331) (.split 12 (.stop 100032 1 3842 185414) (.stop 512 1 1093 1863))),
(.split 14 (.stop 192 321 1090 192) (.split 3 (.stop 320 897 962 515) (.stop 704 4737 19076 132424))),
(.split 0 (.stop 0 897 130 1923) (.split 1 (.stop 704 129 23491 16132) (.stop 1856 577 1666 33797))),
(.split 8 (.stop 128 449 2498 2051) (.stop 128 1409 41154 26436)),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 5 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 3 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 512 129 1154 33797))⟩
set_option maxHeartbeats 1200000 in
theorem ban179 : Removed atlas 135 1 3 := removed (C:=cv179) (by decide +kernel)
def cv180 : Cover := ⟨(.split 3 (.split 19 (.split 0 (.stop 128 65 322 128) (.split 18 (.stop 960 897 386 67656) (.stop 0 67 453 0))) (.stop 2496 8194 3331 1218759)) (.stop 2560 513 82370 44099)),
(.split 4 (.split 3 (.split 0 (.stop 0 65 66 0) (.stop 2496 2049 3266 101509)) (.stop 128 577 1666 33800)) (.stop 193 14660 8773 193)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 0 (.stop 0 5313 3330 515) (.split 18 (.stop 2944 3009 148612 169221) (.stop 0 579 11717 0))),
(.split 18 (.stop 0 4609 6466 1219) (.stop 1856 769 176578 30852)),
(.split 3 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 512 129 1154 33797))⟩
set_option maxHeartbeats 1200000 in
theorem ban180 : Removed atlas 136 0 3 := removed (C:=cv180) (by decide +kernel)
def cv181 : Cover := ⟨(.split 3 (.split 11 (.stop 960 1 194 2435) (.split 0 (.split 4 (.stop 0 65 68 0) (.stop 576 450 4 33802)) (.stop 128 897 5827 44104))) (.stop 2560 513 82370 44099)),
(.split 14 (.stop 192 321 1090 192) (.split 3 (.stop 320 897 962 515) (.stop 704 4737 19076 132424))),
(.split 0 (.stop 0 897 130 1923) (.split 1 (.stop 704 129 23491 16132) (.stop 1856 577 1666 33797))),
(.split 1 (.split 4 (.stop 256 705 16130 13187) (.stop 256 835 1284 33797)) (.stop 0 3841 100036 61765)),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 0 (.stop 0 4993 3010 195) (.split 24 (.stop 8896 11649 126660 446725) (.stop 832 11266 35269 1020039))),
(.split 3 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 512 129 1154 33797))⟩
set_option maxHeartbeats 1200000 in
theorem ban181 : Removed atlas 136 1 3 := removed (C:=cv181) (by decide +kernel)
def cv182 : Cover := ⟨(.split 3 (.split 4 (.split 7 (.stop 29376 2241 20098 528388) (.split 0 (.stop 0 67 68 0) (.stop 17408 21377 67651 81988))) (.stop 704 578 39687 1416)) (.stop 2560 513 82370 44099)),
(.split 4 (.split 3 (.split 0 (.stop 0 65 66 0) (.stop 2496 2049 3266 101509)) (.stop 128 577 1666 33800)) (.stop 193 14660 8773 193)),
(.split 0 (.stop 0 897 130 1923) (.split 1 (.stop 704 129 23491 16132) (.stop 1856 577 1666 33797))),
(.split 1 (.split 4 (.stop 256 705 16130 13187) (.stop 256 835 1284 33797)) (.stop 0 3841 100036 61765)),
(.split 6 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0)),
(.split 7 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 3 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 512 129 1154 33797))⟩
set_option maxHeartbeats 1200000 in
theorem ban182 : Removed atlas 137 3 3 := removed (C:=cv182) (by decide +kernel)
def cv183 : Cover := ⟨(.split 3 (.split 4 (.split 0 (.stop 0 65 66 0) (.split 6 (.stop 95616 11457 64643 2537670) (.stop 35840 2561 27587 23876))) (.stop 704 578 39687 1416)) (.stop 2560 513 82370 44099)),
(.split 4 (.split 3 (.split 0 (.stop 0 65 66 0) (.stop 2496 2049 3266 101509)) (.stop 128 577 1666 33800)) (.stop 193 14660 8773 193)),
(.split 0 (.stop 0 897 130 1923) (.split 1 (.stop 704 129 23491 16132) (.stop 1856 577 1666 33797))),
(.split 1 (.split 4 (.stop 256 705 16130 13187) (.stop 256 835 1284 33797)) (.stop 0 3841 100036 61765)),
(.split 6 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187)),
(.split 0 (.stop 0 4993 3010 195) (.split 6 (.stop 8896 1665 177860 113157) (.stop 23872 2177 29379 275205))),
(.split 3 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 512 129 1154 33797))⟩
set_option maxHeartbeats 1200000 in
theorem ban183 : Removed atlas 138 3 3 := removed (C:=cv183) (by decide +kernel)
def cv184 : Cover := ⟨(.split 2 (.split 4 (.split 6 (.stop 7296 8641 2498 13187) (.split 1 (.stop 0 67 68 0) (.stop 896 7681 3907 344390))) (.stop 704 2883 63239 83848)) (.stop 2560 513 44098 82371)),
(.split 4 (.split 2 (.split 1 (.stop 0 65 66 0) (.stop 2496 2049 3266 101508)) (.stop 128 577 1666 33800)) (.stop 192 8772 14661 192)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 2 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 128 513 1155 33797)),
(.split 15 (.stop 0 14209 9346 259) (.stop 128 14401 1099523 1625028)),
(.split 6 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612))⟩
set_option maxHeartbeats 1200000 in
theorem ban184 : Removed atlas 140 0 3 := removed (C:=cv184) (by decide +kernel)
def cv185 : Cover := ⟨(.split 2 (.split 4 (.split 1 (.stop 0 65 66 0) (.split 6 (.stop 67648 5761 25730 41027) (.stop 22016 64513 94147 5060678))) (.stop 704 2883 63239 83848)) (.stop 2560 513 44098 82371)),
(.split 4 (.split 9 (.stop 832 1217 11650 29831) (.stop 19328 73217 11586 135364)) (.stop 192 8772 14661 192)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 2 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 128 513 1155 33797)),
(.split 20 (.stop 0 14209 9346 259) (.stop 128 14401 1099523 1625028)),
(.split 7 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187))⟩
set_option maxHeartbeats 1200000 in
theorem ban185 : Removed atlas 141 0 3 := removed (C:=cv185) (by decide +kernel)
def cv186 : Cover := ⟨(.split 2 (.split 11 (.split 8 (.stop 2176 2625 1666 40582) (.stop 180096 17537 3582786 300227)) (.stop 512 1 1859 1093)) (.stop 2560 513 44098 82371)),
(.split 14 (.stop 64 321 326 64) (.split 4 (.stop 704 577 2051 1924) (.stop 192 2885 14665 192))),
(.split 19 (.stop 0 897 2818 2243) (.stop 1216 3970 2179 406212)),
(.split 0 (.stop 128 4865 2690 899) (.split 1 (.stop 2112 2817 514 135365) (.stop 1664 577 1858 33797))),
(.split 2 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 128 513 1155 33797)),
(.split 15 (.stop 0 8321 3010 196) (.stop 13376 4481 1271747 507780)),
(.split 7 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187))⟩
set_option maxHeartbeats 1200000 in
theorem ban186 : Removed atlas 141 2 3 := removed (C:=cv186) (by decide +kernel)
def cv187 : Cover := ⟨(.split 2 (.split 6 (.split 4 (.stop 2048 2881 386 45573) (.stop 704 2883 63240 83849)) (.stop 4864 58625 91202 79430)) (.stop 2560 513 44098 82371)),
(.split 4 (.split 2 (.split 1 (.stop 0 65 66 0) (.stop 2496 2049 3266 101508)) (.stop 128 577 1666 33800)) (.stop 192 8772 14661 192)),
(.split 0 (.split 4 (.stop 256 705 16130 13187) (.stop 896 834 4 33797)) (.stop 0 3841 100036 61765)),
(.split 0 (.stop 128 4865 2690 899) (.split 1 (.stop 2112 2817 514 135365) (.stop 1664 577 1858 33797))),
(.split 2 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 128 513 1155 33797)),
(.split 6 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 7 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban187 : Removed atlas 142 3 3 := removed (C:=cv187) (by decide +kernel)
def cv188 : Cover := ⟨(.split 2 (.split 8 (.stop 192 129 770 1475) (.split 11 (.stop 73536 10369 1410 167750) (.stop 512 1 1861 1095))) (.stop 2560 513 44098 82371)),
(.split 14 (.stop 64 321 326 64) (.split 4 (.stop 704 577 2051 1924) (.stop 192 2885 14665 192))),
(.split 19 (.stop 0 897 2818 2243) (.stop 1216 3970 2179 406212)),
(.split 0 (.stop 128 4865 2690 899) (.split 1 (.stop 2112 2817 514 135365) (.stop 1664 577 1858 33797))),
(.split 2 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 128 513 1155 33797)),
(.split 15 (.stop 0 8321 3010 196) (.stop 13376 4481 1271747 507780)),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban188 : Removed atlas 143 2 3 := removed (C:=cv188) (by decide +kernel)
def cv189 : Cover := ⟨(.split 2 (.split 4 (.split 1 (.stop 0 65 66 0) (.split 8 (.stop 91200 37377 28162 2299205) (.stop 25088 144257 214851 4177480))) (.stop 704 2883 63239 83848)) (.stop 2560 513 44098 82371)),
(.split 4 (.split 2 (.split 1 (.stop 0 65 66 0) (.stop 2496 2049 3266 101508)) (.stop 128 577 1666 33800)) (.stop 192 8772 14661 192)),
(.split 5 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 0 (.stop 128 4865 2690 899) (.split 1 (.stop 2112 2817 514 135365) (.stop 1664 577 1858 33797))),
(.split 2 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 128 513 1155 33797)),
(.split 8 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 1 (.stop 0 4993 3010 195) (.split 8 (.stop 1216 513 16580 20613) (.stop 192 45697 58819 696197)))⟩
set_option maxHeartbeats 1200000 in
theorem ban189 : Removed atlas 145 3 3 := removed (C:=cv189) (by decide +kernel)
def cv190 : Cover := ⟨(.split 2 (.split 8 (.stop 192 129 2 8388) (.split 4 (.split 1 (.stop 0 65 68 0) (.stop 11136 49473 101507 113861)) (.stop 97664 216323 126532 8034122))) (.stop 2560 513 44098 82371)),
(.split 4 (.split 9 (.stop 1536 641 1666 16643) (.stop 192 14663 8776 192)) (.stop 192 8772 14661 192)),
(.split 5 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 0 (.stop 128 4865 2690 899) (.split 1 (.stop 2112 2817 514 135365) (.stop 1664 577 1858 33797))),
(.split 2 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 128 513 1155 33797)),
(.split 8 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 8 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155))⟩
set_option maxHeartbeats 1200000 in
theorem ban190 : Removed atlas 146 3 3 := removed (C:=cv190) (by decide +kernel)
def cv191 : Cover := ⟨(.split 2 (.split 4 (.split 5 (.split 1 (.stop 0 66 67 0) (.stop 50816 115073 203074 36931)) (.stop 384 5249 5826 244292)) (.stop 704 2883 63239 83848)) (.stop 2560 513 44098 82371)),
(.split 4 (.split 6 (.stop 2624 3905 17026 92551) (.stop 114368 21761 178050 251651)) (.stop 192 8772 14661 192)),
(.split 0 (.split 4 (.stop 256 705 16130 13187) (.stop 896 834 4 33797)) (.stop 0 3841 100036 61765)),
(.split 6 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 2 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 128 513 1155 33797)),
(.split 5 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 5 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652))⟩
set_option maxHeartbeats 1200000 in
theorem ban191 : Removed atlas 147 3 3 := removed (C:=cv191) (by decide +kernel)
def cv192 : Cover := ⟨(.split 2 (.split 9 (.split 1 (.split 4 (.stop 0 65 67 0) (.stop 576 1475 2692 101514)) (.stop 1536 49153 47042 1533766)) (.stop 448 23490 36740 122117)) (.stop 2560 513 44098 82371)),
(.split 4 (.split 9 (.stop 1536 1025 9154 12227) (.stop 192 14663 8776 192)) (.stop 192 8772 14661 192)),
(.split 0 (.split 4 (.stop 256 705 16130 13187) (.stop 896 834 4 33797)) (.stop 0 3841 100036 61765)),
(.split 0 (.stop 128 4865 2690 899) (.split 1 (.stop 2112 2817 514 135365) (.stop 1664 577 1858 33797))),
(.split 2 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 128 513 1155 33797)),
(.split 9 (.stop 0 2049 1282 1027) (.stop 128 513 1155 33797)),
(.split 7 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259))⟩
set_option maxHeartbeats 1200000 in
theorem ban192 : Removed atlas 148 3 3 := removed (C:=cv192) (by decide +kernel)
def cv193 : Cover := ⟨(.split 2 (.split 4 (.split 5 (.stop 2880 2497 3202 1411) (.split 18 (.stop 960 897 386 67653) (.stop 110720 9281 181763 406212))) (.stop 704 2883 63239 83848)) (.stop 2560 513 44098 82371)),
(.split 4 (.split 9 (.stop 1536 1025 18754 2627) (.stop 193 8775 14664 193)) (.stop 192 8772 14661 192)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 2 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 128 513 1155 33797)),
(.split 18 (.stop 0 4609 6466 1219) (.stop 1856 769 176578 30852)),
(.split 1 (.stop 0 4993 3010 195) (.split 18 (.stop 2176 2241 110980 127749) (.stop 88192 13697 338499 4630853)))⟩
set_option maxHeartbeats 1200000 in
theorem ban193 : Removed atlas 149 0 3 := removed (C:=cv193) (by decide +kernel)
def cv194 : Cover := ⟨(.split 2 (.split 11 (.split 12 (.stop 0 65 326 0) (.stop 1536 10497 15554 3395)) (.stop 512 1 1859 1093)) (.stop 2560 513 44098 82371)),
(.split 14 (.stop 64 321 326 64) (.split 4 (.stop 704 577 2051 1924) (.stop 192 2885 14665 192))),
(.split 19 (.stop 0 897 2818 2243) (.stop 1216 3970 2179 406212)),
(.split 0 (.stop 128 4865 2690 899) (.split 1 (.stop 2112 2817 514 135365) (.stop 1664 577 1858 33797))),
(.split 2 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 128 513 1155 33797)),
(.split 15 (.stop 0 8321 3010 196) (.stop 13376 4481 1271747 507780)),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban194 : Removed atlas 149 2 3 := removed (C:=cv194) (by decide +kernel)
def cv195 : Cover := ⟨(.split 2 (.split 4 (.split 1 (.stop 0 65 66 0) (.split 6 (.stop 47040 19329 8578 939079) (.stop 7616 46465 107395 2936582))) (.stop 704 2883 63239 83848)) (.stop 2560 513 44098 82371)),
(.split 4 (.split 2 (.split 1 (.stop 0 65 66 0) (.stop 2496 2049 3266 101508)) (.stop 128 577 1666 33800)) (.stop 192 8772 14661 192)),
(.split 7 (.stop 128 449 2498 2051) (.stop 128 1409 41154 26436)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 2 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 128 513 1155 33797)),
(.split 20 (.stop 0 14209 9346 259) (.stop 128 14401 1099523 1625028)),
(.split 6 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884))⟩
set_option maxHeartbeats 1200000 in
theorem ban195 : Removed atlas 150 0 3 := removed (C:=cv195) (by decide +kernel)
def cv196 : Cover := ⟨(.split 2 (.split 11 (.split 12 (.stop 0 65 326 0) (.stop 1536 10497 15554 3395)) (.stop 512 1 1859 1093)) (.stop 2560 513 44098 82371)),
(.split 14 (.stop 64 321 326 64) (.split 4 (.stop 704 577 2051 1924) (.stop 192 2885 14665 192))),
(.split 19 (.stop 0 897 2818 2243) (.stop 1216 3970 2179 406212)),
(.split 8 (.stop 128 449 2498 2051) (.stop 128 1409 41154 26436)),
(.split 2 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 128 513 1155 33797)),
(.split 6 (.stop 0 2945 1538 260) (.stop 1344 129 42627 52932)),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban196 : Removed atlas 151 2 3 := removed (C:=cv196) (by decide +kernel)
def cv197 : Cover := ⟨(.split 2 (.split 4 (.split 8 (.stop 29376 2241 20098 528387) (.split 1 (.stop 0 67 68 0) (.stop 17408 21377 67651 81988))) (.stop 704 2883 63239 83848)) (.stop 2560 513 44098 82371)),
(.split 4 (.split 2 (.split 1 (.stop 0 65 66 0) (.stop 2496 2049 3266 101508)) (.stop 128 577 1666 33800)) (.stop 192 8772 14661 192)),
(.split 0 (.split 4 (.stop 256 705 16130 13187) (.stop 896 834 4 33797)) (.stop 0 3841 100036 61765)),
(.split 0 (.stop 128 4865 2690 899) (.split 1 (.stop 2112 2817 514 135365) (.stop 1664 577 1858 33797))),
(.split 2 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 128 513 1155 33797)),
(.split 5 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0)),
(.split 8 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581))⟩
set_option maxHeartbeats 1200000 in
theorem ban197 : Removed atlas 152 3 3 := removed (C:=cv197) (by decide +kernel)
def cv198 : Cover := ⟨(.split 2 (.split 4 (.split 24 (.split 1 (.stop 0 66 67 0) (.stop 49024 122241 67650 20036)) (.stop 960 4738 7555 1218760)) (.stop 704 2883 63239 83848)) (.stop 2560 513 44098 82371)),
(.split 4 (.split 2 (.split 1 (.stop 0 65 66 0) (.stop 2496 2049 3266 101508)) (.stop 128 577 1666 33800)) (.stop 192 8772 14661 192)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 2 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 128 513 1155 33797)),
(.split 15 (.stop 0 14209 9346 259) (.stop 128 14401 1099523 1625028)),
(.split 20 (.stop 0 2241 4866 4995) (.stop 12032 36865 2234435 2358085))⟩
set_option maxHeartbeats 1200000 in
theorem ban198 : Removed atlas 153 0 3 := removed (C:=cv198) (by decide +kernel)
def cv199 : Cover := ⟨(.split 2 (.split 11 (.stop 960 1 1410 1219) (.split 1 (.split 4 (.stop 0 65 68 0) (.stop 576 1475 2692 101515)) (.stop 128 897 5827 44103))) (.stop 2560 513 44098 82371)),
(.split 14 (.stop 192 321 1090 192) (.split 2 (.stop 64 897 66 3079) (.stop 8192 13633 119170 541643))),
(.split 20 (.stop 0 2049 4098 451) (.stop 1664 14657 401794 1258501)),
(.split 0 (.stop 128 4865 2690 899) (.split 1 (.stop 2112 2817 514 135365) (.stop 1664 577 1858 33797))),
(.split 2 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 128 513 1155 33797)),
(.split 11 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 24 (.stop 0 8577 10690 4547) (.stop 576 1665 203076 30855))⟩
set_option maxHeartbeats 1200000 in
theorem ban199 : Removed atlas 153 1 3 := removed (C:=cv199) (by decide +kernel)
def cv200 : Cover := ⟨(.split 2 (.split 11 (.split 12 (.stop 0 65 326 0) (.stop 1536 10497 15554 3395)) (.stop 512 1 1859 1093)) (.stop 2560 513 44098 82371)),
(.split 14 (.stop 64 321 326 64) (.split 4 (.stop 704 577 2051 1924) (.stop 192 2885 14665 192))),
(.split 19 (.stop 0 897 2818 2243) (.stop 1216 3970 2179 406212)),
(.split 20 (.stop 128 1921 5634 10499) (.stop 128 833 70594 13187)),
(.split 2 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 128 513 1155 33797)),
(.split 15 (.stop 0 8321 3010 196) (.stop 13376 4481 1271747 507780)),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban200 : Removed atlas 153 2 3 := removed (C:=cv200) (by decide +kernel)
def cv201 : Cover := ⟨(.split 2 (.split 8 (.stop 960 641 1794 7875) (.split 1 (.split 4 (.stop 0 65 68 0) (.stop 576 1475 2692 101515)) (.stop 0 257 195 14663))) (.stop 2560 513 44098 82371)),
(.split 4 (.split 2 (.split 1 (.stop 0 65 66 0) (.stop 2496 2049 3266 101508)) (.stop 128 577 1666 33800)) (.stop 192 8772 14661 192)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 2 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 128 513 1155 33797)),
(.split 8 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612)),
(.split 1 (.stop 0 4993 3010 195) (.split 20 (.stop 261952 319617 2690 6247108) (.stop 21056 1 4355 2172612)))⟩
set_option maxHeartbeats 1200000 in
theorem ban201 : Removed atlas 154 0 3 := removed (C:=cv201) (by decide +kernel)
def cv202 : Cover := ⟨(.split 2 (.split 24 (.stop 960 2049 5506 23747) (.stop 192 5377 2 609351)) (.stop 2560 513 44098 82371)),
(.split 23 (.stop 192 2177 2562 11203) (.stop 14528 1025 741827 295813)),
(.split 19 (.stop 0 897 2818 2243) (.stop 1216 3970 2179 406212)),
(.split 0 (.stop 128 4865 2690 899) (.split 1 (.stop 2112 2817 514 135365) (.stop 1664 577 1858 33797))),
(.split 2 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 128 513 1155 33797)),
(.split 8 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612)),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban202 : Removed atlas 154 2 3 := removed (C:=cv202) (by decide +kernel)
def cv203 : Cover := ⟨(.split 2 (.split 4 (.split 1 (.stop 0 65 66 0) (.split 5 (.stop 95616 11457 64643 2537669) (.stop 35840 2561 27587 23876))) (.stop 704 2883 63239 83848)) (.stop 2560 513 44098 82371)),
(.split 4 (.split 2 (.split 1 (.stop 0 65 66 0) (.stop 2496 2049 3266 101508)) (.stop 128 577 1666 33800)) (.stop 192 8772 14661 192)),
(.split 0 (.split 4 (.stop 256 705 16130 13187) (.stop 896 834 4 33797)) (.stop 0 3841 100036 61765)),
(.split 0 (.stop 128 4865 2690 899) (.split 1 (.stop 2112 2817 514 135365) (.stop 1664 577 1858 33797))),
(.split 2 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 128 513 1155 33797)),
(.split 5 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187)),
(.split 1 (.stop 0 4993 3010 195) (.split 5 (.stop 8896 1665 177860 113157) (.stop 23872 2177 29379 275205)))⟩
set_option maxHeartbeats 1200000 in
theorem ban203 : Removed atlas 155 3 3 := removed (C:=cv203) (by decide +kernel)
def cv204 : Cover := ⟨(.split 3 (.stop 0 705 514 1156) (.split 7 (.stop 226624 10881 96898 3203013) (.split 12 (.stop 4103872 323457 5186 222211) (.split 15 (.split 2 (.stop 512 129 2499 32392) (.stop 70784 65665 49986 332617)) (.stop 128 21505 638787 1828169))))),
(.split 14 (.stop 64 321 326 64) (.split 20 (.stop 64 193 898 1284) (.stop 0 4293 17223 0))),
(.split 2 (.stop 0 321 1667 4) (.split 7 (.stop 67648 11137 61826 724163) (.stop 512 2561 97092 67653))),
(.split 8 (.stop 0 321 1667 4) (.split 3 (.stop 67648 11137 61826 724163) (.stop 512 2561 97092 67653))),
(.split 20 (.stop 0 5441 3330 1796) (.stop 512 2561 203075 291396)),
(.split 3 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187)),
(.split 11 (.stop 0 257 130 4) (.split 7 (.stop 64 1665 10628 5829) (.stop 0 1858 4293 0))),
(.split 1 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612))⟩
set_option maxHeartbeats 1200000 in
theorem ban204 : Removed atlas 156 2 3 := removed (C:=cv204) (by decide +kernel)
def cv205 : Cover := ⟨(.split 3 (.stop 0 705 514 1156) (.split 5 (.stop 113280 13121 29250 2203525) (.split 11 (.split 12 (.stop 0 65 326 0) (.stop 384 129 578 3400)) (.stop 320 12545 1283 708)))),
(.split 14 (.stop 192 321 1090 192) (.split 0 (.stop 320 3009 2 10887) (.stop 4352 513 13186 27908))),
(.split 2 (.stop 0 321 1667 4) (.split 9 (.stop 2944 897 31171 60548) (.stop 15872 6657 29381 788934))),
(.split 6 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 7 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 3 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187)),
(.split 11 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 1 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612))⟩
set_option maxHeartbeats 1200000 in
theorem ban205 : Removed atlas 159 1 3 := removed (C:=cv205) (by decide +kernel)
def cv206 : Cover := ⟨(.split 3 (.stop 0 705 514 1156) (.split 5 (.stop 113280 13121 29250 2203525) (.split 12 (.stop 60544 1345 4610 1539) (.split 6 (.stop 65024 129 237122 17413) (.split 19 (.stop 192 1089 325 192) (.stop 2944 129 1474 406220)))))),
(.split 14 (.stop 64 321 326 64) (.split 18 (.stop 192 257 4162 5126) (.stop 256 1473 67653 198663))),
(.split 2 (.stop 0 321 1667 4) (.split 9 (.stop 2944 897 31171 60548) (.stop 15872 6657 29381 788934))),
(.split 6 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 7 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 3 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187)),
(.split 15 (.stop 0 257 3010 196) (.stop 896 1409 79426 70596)),
(.split 1 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612))⟩
set_option maxHeartbeats 1200000 in
theorem ban206 : Removed atlas 159 2 3 := removed (C:=cv206) (by decide +kernel)
def cv207 : Cover := ⟨(.split 3 (.stop 0 705 514 1156) (.split 6 (.split 2 (.split 1 (.stop 2048 2369 1410 73543) (.stop 0 2049 7106 203078)) (.stop 15424 833 24962 39685)) (.stop 93312 202881 88258 5455173))),
(.split 9 (.split 6 (.split 7 (.stop 0 65 66 0) (.stop 896 961 515 33800)) (.stop 576 129 1666 33796)) (.stop 192 14662 8775 192)),
(.split 5 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 4 (.stop 0 1153 1538 515) (.split 9 (.stop 188352 5633 96260 5325640) (.stop 152192 7297 241349 3061704))),
(.split 6 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 3 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187)),
(.split 8 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 1 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612))⟩
set_option maxHeartbeats 1200000 in
theorem ban207 : Removed atlas 161 3 3 := removed (C:=cv207) (by decide +kernel)
def cv208 : Cover := ⟨(.split 3 (.stop 0 705 514 1156) (.split 5 (.split 2 (.stop 97856 135361 37890 11011) (.split 9 (.split 0 (.stop 192 322 69 192) (.stop 21248 28289 67650 11843)) (.stop 0 1793 3522 135370))) (.stop 2432 113857 63235 2927750))),
(.split 9 (.split 5 (.split 8 (.stop 0 65 66 0) (.stop 896 961 515 33800)) (.stop 576 129 1666 33795)) (.stop 193 8774 14663 193)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 6 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 7 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 3 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187)),
(.split 5 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 1 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612))⟩
set_option maxHeartbeats 1200000 in
theorem ban208 : Removed atlas 162 0 3 := removed (C:=cv208) (by decide +kernel)
def cv209 : Cover := ⟨(.split 3 (.stop 0 705 514 1156) (.split 5 (.split 2 (.stop 97856 135361 37890 11011) (.split 12 (.stop 67648 6081 1154 644) (.stop 12224 3329 901 32200))) (.stop 2432 113857 63235 2927750))),
(.split 14 (.stop 192 321 1090 192) (.split 0 (.stop 320 3009 2 10887) (.stop 4352 513 13186 27908))),
(.split 2 (.stop 0 321 1667 4) (.split 20 (.stop 8960 3585 602307 510596) (.stop 37376 97345 441539 5338884))),
(.split 6 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 7 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 3 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187)),
(.split 5 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 1 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612))⟩
set_option maxHeartbeats 1200000 in
theorem ban209 : Removed atlas 162 1 3 := removed (C:=cv209) (by decide +kernel)
def cv210 : Cover := ⟨(.split 3 (.stop 0 705 514 1156) (.split 6 (.split 1 (.stop 27008 27905 5698 588742) (.split 2 (.stop 7104 1 2050 203078) (.stop 576 193 1412 13191))) (.stop 28416 207105 141250 3476805))),
(.split 9 (.split 7 (.split 4 (.stop 1408 24705 33218 441540) (.stop 39616 2433 6274 67652)) (.stop 128 577 1666 33799)) (.stop 192 14662 8775 192)),
(.split 2 (.stop 0 321 1667 4) (.split 5 (.stop 8960 897 103363 198916) (.stop 35840 15937 52931 1376260))),
(.split 5 (.split 3 (.stop 256 961 6402 16515) (.stop 512 2561 97091 67652)) (.stop 0 3841 61764 100037)),
(.split 6 (.stop 0 4993 3010 195) (.split 3 (.stop 8896 1665 177860 113157) (.stop 23872 2177 29379 275205))),
(.split 3 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187)),
(.split 9 (.stop 0 2049 1282 1027) (.stop 128 513 1155 33797)),
(.split 1 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612))⟩
set_option maxHeartbeats 1200000 in
theorem ban210 : Removed atlas 163 3 3 := removed (C:=cv210) (by decide +kernel)
def cv211 : Cover := ⟨(.split 3 (.stop 0 705 514 1156) (.split 6 (.stop 226624 86913 54658 3980229) (.split 8 (.stop 1280 65 322 33798) (.split 20 (.split 1 (.split 2 (.stop 2944 321 514 67659) (.stop 0 450 328 0)) (.stop 37376 198209 110018 33795)) (.stop 135296 14849 70018 407555))))),
(.split 15 (.stop 64 3713 1474 5766) (.split 4 (.stop 49984 3713 8834 188358) (.split 5 (.split 9 (.stop 62016 151489 39682 2515592) (.stop 2 452 73 2)) (.stop 35456 114177 72066 1661833)))),
(.split 7 (.stop 128 449 2498 2051) (.stop 128 1409 41154 26436)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 5 (.stop 0 2945 1538 260) (.stop 1344 129 42627 52932)),
(.split 3 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187)),
(.split 20 (.stop 0 5761 4738 4099) (.stop 18560 4417 1152515 1148101)),
(.split 1 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612))⟩
set_option maxHeartbeats 1200000 in
theorem ban211 : Removed atlas 165 0 3 := removed (C:=cv211) (by decide +kernel)
def cv212 : Cover := ⟨(.split 3 (.stop 0 705 514 1156) (.split 23 (.stop 113280 201409 23106 4084741) (.split 1 (.stop 905984 37953 95618 321155) (.split 8 (.stop 8320 193 963 85640) (.split 2 (.stop 176576 1409 50564 4960585) (.stop 15680 8001 33795 29829)))))),
(.split 14 (.stop 192 321 1090 192) (.split 0 (.stop 320 3009 2 10887) (.stop 4352 513 13186 27908))),
(.split 7 (.stop 128 449 2498 2051) (.stop 128 1409 41154 26436)),
(.split 18 (.stop 128 12289 3330 17411) (.split 4 (.stop 5056 513 111811 169220) (.stop 257 68 11718 257))),
(.split 5 (.stop 0 2945 1538 260) (.stop 1344 129 42627 52932)),
(.split 3 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187)),
(.split 11 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 1 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612))⟩
set_option maxHeartbeats 1200000 in
theorem ban212 : Removed atlas 165 1 3 := removed (C:=cv212) (by decide +kernel)
def cv213 : Cover := ⟨(.split 3 (.stop 0 705 514 1156) (.split 7 (.stop 3968 1217 110979 9925) (.split 18 (.stop 222528 114945 475778 67651) (.split 2 (.stop 214848 36609 770 6123465) (.stop 108608 4609 33794 121414))))),
(.split 4 (.stop 64 897 1474 1926) (.split 19 (.stop 576 385 44101 23430) (.stop 897 5572 11337 897))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 8 (.stop 128 449 2498 2051) (.stop 128 1409 41154 26436)),
(.split 18 (.stop 0 6145 5762 1156) (.stop 256 65 10243 29380)),
(.split 3 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187)),
(.split 6 (.stop 0 2945 1538 260) (.stop 1344 129 42627 52932)),
(.split 1 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612))⟩
set_option maxHeartbeats 1200000 in
theorem ban213 : Removed atlas 166 0 3 := removed (C:=cv213) (by decide +kernel)
def cv214 : Cover := ⟨(.split 3 (.stop 0 705 514 1156) (.split 7 (.stop 3968 1217 110979 9925) (.split 11 (.split 12 (.stop 0 65 329 0) (.split 20 (.stop 192 65 5250 901) (.stop 128 385 2883 1095))) (.stop 12992 2561 899 50056)))),
(.split 14 (.stop 64 321 326 64) (.split 9 (.stop 704 1281 3138 5126) (.stop 3 1863 4297 3))),
(.split 2 (.stop 0 321 1667 4) (.split 9 (.stop 2944 897 52227 39492) (.stop 128 30721 138050 135365))),
(.split 8 (.stop 128 449 2498 2051) (.stop 128 1409 41154 26436)),
(.split 20 (.stop 0 5441 3330 1796) (.stop 512 2561 203075 291396)),
(.split 3 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187)),
(.split 6 (.stop 0 2945 1538 260) (.stop 1344 129 42627 52932)),
(.split 1 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612))⟩
set_option maxHeartbeats 1200000 in
theorem ban214 : Removed atlas 166 2 3 := removed (C:=cv214) (by decide +kernel)
def cv215 : Cover := ⟨(.split 3 (.stop 0 705 514 1156) (.split 5 (.stop 226624 17153 88834 3532741) (.split 2 (.stop 138304 67329 6658 1171655) (.split 6 (.stop 23488 2177 11269 300232) (.stop 1792 385 1794 387))))),
(.split 4 (.stop 64 897 1474 1926) (.split 9 (.stop 135360 5889 86530 3273673) (.stop 3328 513 135875 135364))),
(.split 2 (.stop 0 321 1667 4) (.split 5 (.stop 203072 32385 191618 2537667) (.stop 512 2561 67652 97093))),
(.split 6 (.stop 0 321 1155 516) (.split 3 (.stop 203072 32385 191618 2537668) (.stop 512 2561 97092 67653))),
(.split 7 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612)),
(.split 3 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187)),
(.split 5 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187)),
(.split 1 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612))⟩
set_option maxHeartbeats 1200000 in
theorem ban215 : Removed atlas 170 3 3 := removed (C:=cv215) (by decide +kernel)
def cv216 : Cover := ⟨(.split 2 (.stop 0 513 706 1155) (.split 11 (.split 24 (.split 0 (.stop 1664 65 13186 30856) (.stop 128 6273 7106 609351)) (.stop 896 193 1282 67652)) (.stop 8576 2113 514 26052))),
(.split 14 (.stop 64 321 326 64) (.split 7 (.stop 448 1 2884 1542) (.stop 1856 16129 52930 272266))),
(.split 7 (.split 4 (.stop 192 3585 25795 64260) (.stop 1024 769 5828 94151)) (.stop 320 1409 45570 17603)),
(.split 18 (.stop 128 12929 5762 1475) (.stop 1664 14657 401795 1258500)),
(.split 19 (.stop 0 8577 10690 4547) (.stop 576 3586 203076 163335)),
(.split 0 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612)),
(.split 6 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 2 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187))⟩
set_option maxHeartbeats 1200000 in
theorem ban216 : Removed atlas 171 2 3 := removed (C:=cv216) (by decide +kernel)
def cv217 : Cover := ⟨(.split 2 (.stop 0 513 706 1155) (.split 11 (.split 24 (.split 0 (.stop 1664 65 13186 30856) (.stop 128 6273 7106 609351)) (.stop 896 193 1282 67652)) (.stop 8576 2113 514 26052))),
(.split 14 (.stop 64 321 326 64) (.split 15 (.stop 192 129 1282 3140) (.stop 8000 14977 794823 472458))),
(.split 15 (.stop 0 2241 1986 5251) (.split 2 (.stop 158912 1089 66434 3281027) (.stop 512 2561 97092 67653))),
(.split 3 (.stop 0 321 1667 4) (.split 8 (.stop 57344 15873 25154 493060) (.stop 320 1409 45572 17605))),
(.split 5 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 0 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612)),
(.split 6 (.stop 0 2561 1154 260) (.split 19 (.stop 576 3841 113284 176581) (.stop 897 4292 67655 897))),
(.split 2 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187))⟩
set_option maxHeartbeats 1200000 in
theorem ban217 : Removed atlas 172 2 3 := removed (C:=cv217) (by decide +kernel)
def cv218 : Cover := ⟨(.split 2 (.stop 0 513 706 1155) (.split 5 (.split 3 (.split 0 (.stop 2048 2369 1410 73544) (.stop 0 2049 7106 203079)) (.stop 15424 833 24962 39686)) (.stop 93312 202881 88258 5455172))),
(.split 9 (.split 5 (.split 8 (.stop 0 65 66 0) (.stop 896 961 515 33800)) (.stop 576 129 1666 33795)) (.stop 193 8774 14663 193)),
(.split 4 (.stop 0 1153 1538 515) (.split 9 (.stop 100032 5633 52355 3017544) (.stop 7296 152193 241348 3061704))),
(.split 6 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 7 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 0 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612)),
(.split 5 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 2 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187))⟩
set_option maxHeartbeats 1200000 in
theorem ban218 : Removed atlas 176 3 3 := removed (C:=cv218) (by decide +kernel)
def cv219 : Cover := ⟨(.split 2 (.stop 0 513 706 1155) (.split 7 (.split 0 (.stop 12800 11713 1986 63237) (.split 6 (.split 9 (.stop 0 65 68 0) (.stop 576 1475 2692 101514)) (.stop 0 257 195 14664))) (.stop 174976 70529 164802 3241287))),
(.split 9 (.split 7 (.split 6 (.stop 0 65 66 0) (.stop 2496 2049 3266 101511)) (.stop 128 577 1666 33799)) (.stop 192 14662 8775 192)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 6 (.stop 0 4993 3010 195) (.split 18 (.stop 261952 319617 2690 6247108) (.stop 21056 1 4355 2172612))),
(.split 0 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612)),
(.split 9 (.stop 0 2049 1282 1027) (.stop 128 513 1155 33797)),
(.split 2 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187))⟩
set_option maxHeartbeats 1200000 in
theorem ban219 : Removed atlas 177 0 3 := removed (C:=cv219) (by decide +kernel)
def cv220 : Cover := ⟨(.split 2 (.stop 0 513 706 1155) (.split 24 (.split 3 (.stop 1152 769 1090 33799) (.stop 128 450 1091 128)) (.stop 192 5377 2 609351))),
(.split 23 (.stop 192 2561 8578 4804) (.stop 14528 1025 295810 741828)),
(.split 5 (.stop 0 961 1474 259) (.split 6 (.stop 2112 2817 514 135366) (.stop 1664 577 1858 33796))),
(.split 19 (.stop 0 3585 130 2243) (.stop 896 5249 1218 406213)),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 0 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612)),
(.split 9 (.stop 0 2049 1282 1027) (.stop 128 513 1155 33797)),
(.split 2 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187))⟩
set_option maxHeartbeats 1200000 in
theorem ban220 : Removed atlas 177 1 3 := removed (C:=cv220) (by decide +kernel)
def cv221 : Cover := ⟨(.split 2 (.stop 0 513 706 1155) (.split 5 (.split 0 (.stop 27008 27905 5698 588743) (.split 3 (.stop 7104 1 2050 203079) (.stop 576 193 1412 13192))) (.stop 28416 207105 141250 3476804))),
(.split 9 (.split 8 (.split 4 (.stop 1408 24705 33218 441539) (.stop 2432 39617 6275 67652)) (.stop 128 577 1666 33799)) (.stop 193 8774 14663 193)),
(.split 6 (.split 2 (.stop 256 961 6402 16515) (.stop 512 2561 97091 67652)) (.stop 0 3841 61764 100037)),
(.split 3 (.stop 0 321 1667 4) (.split 6 (.stop 8960 897 103363 198916) (.stop 35840 15937 52931 1376260))),
(.split 9 (.stop 0 2049 1282 1027) (.stop 512 129 1154 33797)),
(.split 0 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612)),
(.split 5 (.stop 0 4993 3010 195) (.split 2 (.stop 8896 1665 177860 113157) (.stop 23872 2177 29379 275205))),
(.split 2 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187))⟩
set_option maxHeartbeats 1200000 in
theorem ban221 : Removed atlas 178 3 3 := removed (C:=cv221) (by decide +kernel)
def cv222 : Cover := ⟨(.split 2 (.stop 0 513 706 1155) (.split 19 (.split 3 (.stop 1152 769 1090 33799) (.stop 128 450 1091 128)) (.stop 192 5377 2 609351))),
(.split 18 (.stop 192 2561 8578 4804) (.stop 14528 1025 295810 741828)),
(.split 7 (.stop 128 449 2498 2051) (.stop 128 1409 41154 26436)),
(.split 3 (.stop 0 321 1667 4) (.split 9 (.stop 2944 897 52227 39492) (.stop 30720 129 138051 135365))),
(.split 5 (.stop 0 2945 1538 260) (.stop 1344 129 42627 52932)),
(.split 0 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612)),
(.split 11 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 2 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187))⟩
set_option maxHeartbeats 1200000 in
theorem ban222 : Removed atlas 179 1 3 := removed (C:=cv222) (by decide +kernel)
def cv223 : Cover := ⟨(.split 2 (.stop 0 513 706 1155) (.split 5 (.stop 138304 67329 6658 1171651) (.split 3 (.split 0 (.stop 11264 11777 8770 531337) (.stop 0 2049 7106 203080)) (.stop 1792 385 1794 387)))),
(.split 4 (.stop 64 1473 898 1926) (.split 9 (.stop 135360 86529 5890 3273673) (.stop 512 3329 135874 135365))),
(.split 5 (.stop 0 321 1155 516) (.split 2 (.stop 203072 32385 191618 2537668) (.stop 512 2561 97092 67653))),
(.split 3 (.stop 0 321 1667 4) (.split 6 (.stop 203072 32385 191618 2537667) (.stop 512 2561 67652 97093))),
(.split 6 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187)),
(.split 0 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612)),
(.split 8 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612)),
(.split 2 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187))⟩
set_option maxHeartbeats 1200000 in
theorem ban223 : Removed atlas 183 3 3 := removed (C:=cv223) (by decide +kernel)
def cv224 : Cover := ⟨(.split 18 (.split 1 (.stop 2624 641 10242 38213) (.split 5 (.stop 91200 28161 37378 894919) (.split 15 (.stop 121536 100993 204738 30083) (.split 20 (.stop 307584 35777 199746 12757769) (.stop 22016 64513 94147 15182153))))) (.stop 7424 1 379715 936132)),
(.split 4 (.stop 192 3073 898 4804) (.split 9 (.stop 23488 10113 8258 593157) (.split 18 (.stop 19136 12737 28162 54917) (.stop 17216 385409 688834 33627790)))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 5 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 8 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0)),
(.split 1 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 2 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban224 : Removed atlas 185 0 3 := removed (C:=cv224) (by decide +kernel)
def cv225 : Cover := ⟨(.split 12 (.split 3 (.stop 64 1665 642 4740) (.split 20 (.stop 2944 577 55748 164102) (.split 1 (.split 2 (.stop 704576 1423425 252034 131203) (.stop 0 450 325 0)) (.stop 211328 950145 347331 19545158)))) (.stop 512 1 1091 1861)),
(.split 14 (.stop 192 321 1090 192) (.split 9 (.stop 704 6081 4099 32775) (.stop 2816 1025 29380 5837))),
(.split 18 (.stop 128 5633 1922 10500) (.stop 128 833 13186 70595)),
(.split 8 (.split 9 (.stop 1024 1281 1410 19075) (.stop 896 961 514 67656)) (.stop 320 1409 45570 17603)),
(.split 5 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 8 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0)),
(.split 1 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 2 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban225 : Removed atlas 185 1 3 := removed (C:=cv225) (by decide +kernel)
def cv226 : Cover := ⟨(.split 5 (.stop 0 65 578 1539) (.split 1 (.stop 229568 20225 122370 2222662) (.split 7 (.stop 55104 4353 25859 369414) (.split 24 (.split 20 (.stop 492224 660161 304642 1022725) (.split 12 (.split 19 (.stop 64 329 330 64) (.stop 512 19265 1124548 30854)) (.stop 3136 12289 2 1478))) (.stop 5376 4738 31107 101509))))),
(.split 4 (.stop 192 3073 898 4804) (.split 23 (.split 8 (.stop 135360 48065 122626 38403) (.stop 12416 67009 7298 1261447)) (.stop 128 2305 5124 101510))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 6 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 7 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 24 (.stop 0 8961 3970 516) (.stop 4480 8386 1073029 547526)),
(.split 1 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 2 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban226 : Removed atlas 186 0 3 := removed (C:=cv226) (by decide +kernel)
def cv227 : Cover := ⟨(.split 5 (.stop 0 65 578 1539) (.split 12 (.stop 72064 65 7490 110340) (.split 6 (.stop 3008 513 18434 34886) (.split 24 (.stop 192 1089 325 192) (.stop 2944 129 1474 406218))))),
(.split 14 (.stop 64 321 326 64) (.split 2 (.stop 448 1 2884 1542) (.stop 1856 16129 52930 272266))),
(.split 2 (.split 4 (.stop 1024 1281 1410 19075) (.stop 1280 129 3138 135367)) (.stop 320 1409 45570 17603)),
(.split 6 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 7 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 12 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 1 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 2 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban227 : Removed atlas 186 2 3 := removed (C:=cv227) (by decide +kernel)
def cv228 : Cover := ⟨(.split 15 (.stop 0 65 3202 1732) (.split 11 (.stop 100032 1 3842 185411) (.stop 512 1 1860 1094))),
(.split 14 (.stop 64 321 326 64) (.split 2 (.stop 448 1 2884 1542) (.stop 1856 16129 52930 272266))),
(.split 5 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 23 (.stop 128 12929 5762 1475) (.stop 1664 14657 401795 1258500)),
(.split 19 (.stop 0 6849 4738 3587) (.stop 14080 13186 1474885 26439)),
(.split 6 (.stop 0 897 1986 707) (.stop 512 1537 44098 11716)),
(.split 1 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 2 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban228 : Removed atlas 187 2 3 := removed (C:=cv228) (by decide +kernel)
def cv229 : Cover := ⟨(.split 6 (.split 23 (.split 1 (.stop 34240 18945 38210 278147) (.split 9 (.split 2 (.stop 37248 42433 1474 11141) (.stop 21376 14209 38852 67654)) (.stop 1792 1 3523 135368))) (.stop 80000 20097 126530 10574789)) (.stop 1792 5121 126531 88261)),
(.split 9 (.split 24 (.stop 640 897 23362 1091) (.stop 3840 14977 4418 1218758)) (.stop 192 14662 8775 192)),
(.split 5 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 6 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 6 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 1 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 2 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban229 : Removed atlas 188 0 3 := removed (C:=cv229) (by decide +kernel)
def cv230 : Cover := ⟨(.split 6 (.split 3 (.stop 64 129 642 3780) (.split 8 (.stop 2944 1089 61892 6662) (.split 1 (.stop 170240 36289 2050 90499) (.split 15 (.stop 117952 4801 257543 9051272) (.stop 32000 149953 796931 1218760))))) (.stop 1792 5121 126531 88261)),
(.split 14 (.stop 192 321 1090 192) (.split 5 (.stop 64 833 2053 4234) (.stop 1792 193 27906 70600))),
(.split 5 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 24 (.split 20 (.stop 896 4993 92674 269315) (.split 4 (.stop 1216 129 15300 21893) (.stop 4736 331331 98693 42182))) (.stop 448 2818 269316 264902)),
(.split 6 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 6 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 1 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 2 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban230 : Removed atlas 188 1 3 := removed (C:=cv230) (by decide +kernel)
def cv231 : Cover := ⟨(.split 6 (.split 3 (.stop 64 129 642 3780) (.split 8 (.stop 2944 1089 61892 6662) (.split 1 (.stop 170240 36289 2050 90499) (.split 15 (.stop 60288 1281 24963 124102) (.stop 1 323 4940 1))))) (.stop 1792 5121 126531 88261)),
(.split 14 (.stop 64 321 326 64) (.split 2 (.stop 448 1 2884 1542) (.stop 1856 16129 52930 272266))),
(.split 5 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 23 (.stop 128 12929 5762 1475) (.stop 1664 14657 401795 1258500)),
(.split 6 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 6 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 1 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 2 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban231 : Removed atlas 188 2 3 := removed (C:=cv231) (by decide +kernel)
def cv232 : Cover := ⟨(.split 5 (.split 7 (.stop 64 1 1411 2885) (.split 2 (.split 9 (.stop 26304 33793 2370 42372) (.stop 0 1793 3522 135369)) (.stop 31744 7297 31490 2179))) (.stop 1792 5121 126530 88260)),
(.split 9 (.split 5 (.split 0 (.stop 10240 4545 2946 129475) (.stop 384 11649 1986 19267)) (.stop 576 129 1666 33795)) (.stop 193 8774 14663 193)),
(.split 2 (.split 4 (.stop 1024 1281 1410 19075) (.stop 1280 129 3138 135367)) (.stop 320 1409 45570 17603)),
(.split 6 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 7 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 7 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 1 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 2 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban232 : Removed atlas 189 3 3 := removed (C:=cv232) (by decide +kernel)
def cv233 : Cover := ⟨(.split 7 (.split 1 (.stop 832 641 3138 12933) (.split 9 (.split 6 (.stop 0 65 68 0) (.split 19 (.stop 32576 18433 77698 20036) (.stop 960 4738 7555 1218763))) (.stop 704 2883 83847 63240))) (.stop 2560 513 82372 44101)),
(.split 9 (.split 7 (.split 4 (.stop 1408 19329 25538 353220) (.stop 42112 34689 123844 43205)) (.stop 128 577 1666 33799)) (.stop 192 14662 8775 192)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 15 (.stop 0 2241 4866 4995) (.stop 12032 36865 2234435 2358085)),
(.split 19 (.stop 0 8961 3970 516) (.stop 4480 8386 1073029 547526)),
(.split 1 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 2 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban233 : Removed atlas 190 0 3 := removed (C:=cv233) (by decide +kernel)
def cv234 : Cover := ⟨(.split 7 (.split 12 (.split 11 (.stop 0 65 323 0) (.stop 1536 10497 15554 3395)) (.stop 512 1 1092 1862)) (.stop 2560 513 82372 44101)),
(.split 14 (.stop 192 321 1090 192) (.split 9 (.stop 704 1281 2690 579) (.stop 192 2886 14666 192))),
(.split 18 (.stop 128 5633 1922 10500) (.stop 128 833 13186 70595)),
(.split 24 (.stop 0 3585 130 2243) (.stop 896 5249 1218 406213)),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 20 (.stop 0 1985 5506 4995) (.stop 12032 36353 1616195 2640709)),
(.split 1 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 2 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban234 : Removed atlas 190 1 3 := removed (C:=cv234) (by decide +kernel)
def cv235 : Cover := ⟨(.split 7 (.split 12 (.stop 1728 129 1218 3077) (.split 6 (.split 9 (.stop 0 65 68 0) (.stop 576 1475 2692 101512)) (.stop 128 897 5827 44102))) (.stop 2560 513 82372 44101)),
(.split 14 (.stop 64 321 326 64) (.split 2 (.stop 448 1 2884 1542) (.stop 1856 16129 52930 272266))),
(.split 2 (.split 4 (.stop 1024 1281 1410 19075) (.stop 1280 129 3138 135367)) (.stop 320 1409 45570 17603)),
(.split 23 (.stop 128 12929 5762 1475) (.stop 1664 14657 401795 1258500)),
(.split 24 (.stop 0 8577 10690 4547) (.stop 576 3586 203076 163335)),
(.split 12 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 1 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 2 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban235 : Removed atlas 190 2 3 := removed (C:=cv235) (by decide +kernel)
def cv236 : Cover := ⟨(.split 8 (.split 1 (.stop 192 129 706 3844) (.split 5 (.split 9 (.stop 0 65 68 0) (.stop 576 450 4 33801)) (.stop 24576 70145 47043 1887045))) (.stop 2560 513 44100 82373)),
(.split 9 (.split 8 (.split 5 (.stop 0 65 66 0) (.stop 2496 2049 3266 101510)) (.stop 128 577 1666 33799)) (.stop 193 8774 14663 193)),
(.split 2 (.split 4 (.stop 1024 1281 1410 19075) (.stop 1280 129 3138 135367)) (.stop 320 1409 45570 17603)),
(.split 5 (.stop 128 2497 834 5891) (.split 6 (.stop 704 129 16131 23492) (.stop 1856 577 1666 33796))),
(.split 9 (.stop 0 2049 1282 1027) (.stop 512 129 1154 33797)),
(.split 8 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 1 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 2 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban236 : Removed atlas 191 3 3 := removed (C:=cv236) (by decide +kernel)
def cv237 : Cover := ⟨(.split 6 (.stop 0 513 771 1092) (.split 8 (.stop 1280 65 322 33796) (.split 20 (.split 24 (.split 23 (.stop 0 65 66 0) (.stop 54656 30721 28738 203079)) (.stop 21760 833 94914 304647)) (.stop 6400 76417 91203 6921286)))),
(.split 4 (.stop 192 3073 898 4804) (.split 15 (.stop 203072 444161 67715 15338183) (.split 23 (.stop 312768 182849 34050 796547) (.stop 63552 158337 76482 12254348)))),
(.split 7 (.stop 128 449 2498 2051) (.stop 128 1409 41154 26436)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 5 (.stop 0 2945 1538 260) (.stop 1344 129 42627 52932)),
(.split 19 (.stop 0 5313 8578 4739) (.stop 1216 3970 2179 406215)),
(.split 1 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 2 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban237 : Removed atlas 192 0 3 := removed (C:=cv237) (by decide +kernel)
def cv238 : Cover := ⟨(.split 5 (.stop 0 513 515 1348) (.split 7 (.stop 1280 65 322 33795) (.split 2 (.stop 67648 1 39938 6083) (.split 15 (.stop 7040 22593 1026 33798) (.stop 128 769 1666 2051))))),
(.split 4 (.stop 192 3073 898 4804) (.split 6 (.stop 135360 82945 1282 7619) (.split 11 (.stop 8768 769 386 14665) (.split 8 (.split 9 (.stop 12224 28737 101506 89731) (.split 15 (.split 18 (.stop 184576 422081 38530 725898) (.stop 185344 461697 383298 1828166)) (.stop 542336 69697 1549954 2996936))) (.stop 1536 2561 3141 67658))))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 8 (.stop 128 449 2498 2051) (.stop 128 1409 41154 26436)),
(.split 15 (.stop 0 2241 4866 4995) (.stop 12032 36865 2234435 2358085)),
(.split 5 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 1 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 2 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban238 : Removed atlas 193 0 3 := removed (C:=cv238) (by decide +kernel)
def cv239 : Cover := ⟨(.split 5 (.stop 0 513 515 1348) (.split 7 (.stop 1280 65 322 33795) (.split 2 (.stop 67648 1 39938 6083) (.split 12 (.stop 1633856 604545 95618 641734) (.stop 1409 322 17609 1409))))),
(.split 14 (.stop 64 321 326 64) (.split 2 (.stop 448 1 2884 1542) (.stop 1856 16129 52930 272266))),
(.split 2 (.split 4 (.stop 1024 1281 1410 19075) (.stop 1280 129 3138 135367)) (.stop 320 1409 45570 17603)),
(.split 8 (.stop 128 449 2498 2051) (.stop 128 1409 41154 26436)),
(.split 19 (.stop 0 8577 10690 4547) (.stop 576 3586 203076 163335)),
(.split 5 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 1 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 2 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban239 : Removed atlas 193 2 3 := removed (C:=cv239) (by decide +kernel)
def cv240 : Cover := ⟨(.split 18 (.split 5 (.stop 4032 1537 5378 23747) (.split 19 (.split 6 (.stop 22016 27905 31298 999429) (.split 7 (.stop 192 65 324 192) (.stop 95488 107777 1986 67652))) (.stop 960 4738 7555 1218760))) (.stop 7424 1 379715 936132)),
(.split 4 (.stop 192 3073 898 4804) (.split 18 (.split 15 (.split 0 (.stop 128 65 66 128) (.stop 64 1 3 132)) (.stop 0 450 1092 0)) (.stop 128 2305 5124 101510))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 15 (.stop 0 2241 4866 4995) (.stop 12032 36865 2234435 2358085)),
(.split 19 (.stop 0 8961 3970 516) (.stop 4480 8386 1073029 547526)),
(.split 1 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 2 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban240 : Removed atlas 194 0 3 := removed (C:=cv240) (by decide +kernel)
def cv241 : Cover := ⟨(.split 11 (.split 6 (.stop 0 449 1987 645) (.split 15 (.stop 1664 577 80901 35271) (.split 5 (.stop 4160 257 1282 67653) (.stop 896 451 1092 896)))) (.stop 512 1 1858 1092)),
(.split 14 (.stop 64 321 326 64) (.split 2 (.stop 448 1 2884 1542) (.stop 1856 16129 52930 272266))),
(.split 2 (.split 4 (.stop 1024 1281 1410 19075) (.stop 1280 129 3138 135367)) (.stop 320 1409 45570 17603)),
(.split 23 (.stop 128 12929 5762 1475) (.stop 1664 14657 401795 1258500)),
(.split 24 (.stop 0 8577 10690 4547) (.stop 576 3586 203076 163335)),
(.split 12 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 1 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 2 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban241 : Removed atlas 194 2 3 := removed (C:=cv241) (by decide +kernel)
def cv242 : Cover := ⟨(.split 3 (.stop 0 961 130 1476) (.split 5 (.stop 64704 25345 14338 1139267) (.split 1 (.split 2 (.stop 67328 23745 5826 1181958) (.stop 0 450 325 0)) (.split 7 (.split 6 (.stop 22400 21121 8770 245769) (.stop 0 450 325 0)) (.stop 384 1793 386 1795))))),
(.split 4 (.stop 192 3073 898 4804) (.split 9 (.stop 23488 13953 5954 663813) (.stop 3520 514 135683 135364))),
(.split 2 (.split 4 (.stop 1024 1281 1410 19075) (.stop 1280 129 3138 135367)) (.stop 320 1409 45570 17603)),
(.split 6 (.split 9 (.stop 1024 1281 19074 1411) (.stop 128 2945 1475 135368)) (.stop 320 1409 17602 45571)),
(.split 6 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0)),
(.split 7 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 1 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 2 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban242 : Removed atlas 195 3 3 := removed (C:=cv242) (by decide +kernel)
def cv243 : Cover := ⟨(.split 5 (.stop 0 65 578 1539) (.split 12 (.stop 72064 65 7490 110340) (.split 6 (.stop 3008 513 18434 34886) (.split 24 (.stop 192 1089 325 192) (.stop 2944 129 1474 406218))))),
(.split 14 (.stop 64 321 326 64) (.split 15 (.stop 192 129 1282 3140) (.stop 8000 14977 794823 472458))),
(.split 15 (.stop 0 2241 1986 5251) (.split 5 (.stop 264896 2241 116738 7096451) (.split 9 (.stop 64 129 8773 7302) (.stop 704 257 1220 33800)))),
(.split 6 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 0 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 3 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0)),
(.split 20 (.stop 0 257 3010 196) (.stop 896 1409 79426 70596)),
(.split 5 (.stop 0 897 1986 707) (.stop 512 1537 44098 11716))⟩
set_option maxHeartbeats 1200000 in
theorem ban243 : Removed atlas 198 2 3 := removed (C:=cv243) (by decide +kernel)
def cv244 : Cover := ⟨(.split 6 (.stop 0 577 66 1540) (.split 20 (.stop 4480 577 41283 287621) (.split 0 (.stop 234944 23937 11202 101508) (.split 12 (.stop 203072 2817 13570 7876) (.stop 508928 15809 59651 62150))))),
(.split 14 (.stop 192 321 1090 192) (.split 4 (.stop 704 6081 4099 32775) (.stop 2816 1025 29380 5837))),
(.split 5 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 3 (.split 4 (.stop 1024 1281 1410 19075) (.stop 896 961 514 67656)) (.stop 320 1409 45570 17603)),
(.split 0 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 3 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0)),
(.split 8 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 0 (.stop 0 129 1026 516) (.split 8 (.stop 26432 45825 31490 1159877) (.stop 896 46785 54403 323782)))⟩
set_option maxHeartbeats 1200000 in
theorem ban244 : Removed atlas 199 1 3 := removed (C:=cv244) (by decide +kernel)
def cv245 : Cover := ⟨(.split 15 (.stop 0 65 3202 1732) (.split 11 (.stop 100032 1 3842 185411) (.stop 512 1 1860 1094))),
(.split 14 (.stop 64 321 326 64) (.split 20 (.stop 192 129 1282 3140) (.stop 8000 14977 794823 472458))),
(.split 5 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 3 (.split 4 (.stop 1024 1281 1410 19075) (.stop 896 961 514 67656)) (.stop 320 1409 45570 17603)),
(.split 0 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 3 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0)),
(.split 8 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban245 : Removed atlas 199 2 3 := removed (C:=cv245) (by decide +kernel)
def cv246 : Cover := ⟨(.split 6 (.split 8 (.stop 64 1 1410 2884) (.split 3 (.split 9 (.stop 26304 33793 2370 42372) (.stop 1792 1 3523 135368)) (.stop 31744 7297 31490 2179))) (.stop 1792 5121 126531 88261)),
(.split 9 (.split 6 (.split 1 (.stop 10240 4545 2946 129476) (.stop 384 11649 1986 19267)) (.stop 576 129 1666 33796)) (.stop 192 14662 8775 192)),
(.split 5 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 3 (.split 4 (.stop 1024 1281 1410 19075) (.stop 896 961 514 67656)) (.stop 320 1409 45570 17603)),
(.split 0 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 3 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0)),
(.split 8 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 8 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155))⟩
set_option maxHeartbeats 1200000 in
theorem ban246 : Removed atlas 200 3 3 := removed (C:=cv246) (by decide +kernel)
def cv247 : Cover := ⟨(.split 5 (.split 2 (.stop 512 449 6274 15813) (.split 7 (.stop 2944 1089 61893 6663) (.split 0 (.stop 170240 36289 2050 90499) (.split 9 (.split 3 (.stop 37248 42433 1474 11144) (.stop 21376 14209 38852 67657)) (.stop 0 1793 3522 135372))))) (.stop 1792 5121 126530 88260)),
(.split 9 (.split 4 (.stop 2752 4801 112642 24707) (.split 1 (.stop 6976 1 2885 77959) (.split 5 (.stop 55232 5505 31106 21319) (.stop 277120 234881 27970 335685)))) (.stop 193 8774 14663 193)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 6 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 0 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 3 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0)),
(.split 5 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 5 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652))⟩
set_option maxHeartbeats 1200000 in
theorem ban247 : Removed atlas 201 0 3 := removed (C:=cv247) (by decide +kernel)
def cv248 : Cover := ⟨(.split 5 (.split 2 (.stop 512 449 6274 15813) (.split 12 (.split 0 (.split 3 (.stop 1728 9857 33794 6467) (.stop 0 450 324 0)) (.stop 0 2305 26434 5829)) (.stop 512 1 1094 1864))) (.stop 1792 5121 126530 88260)),
(.split 14 (.stop 192 321 1090 192) (.split 4 (.stop 704 6081 4099 32775) (.stop 2816 1025 29380 5837))),
(.split 12 (.stop 0 129 2 195) (.split 15 (.stop 64 257 2434 2628) (.stop 4736 193 264900 498949))),
(.split 6 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 0 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 3 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0)),
(.split 5 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 5 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652))⟩
set_option maxHeartbeats 1200000 in
theorem ban248 : Removed atlas 201 1 3 := removed (C:=cv248) (by decide +kernel)
def cv249 : Cover := ⟨(.split 5 (.split 2 (.stop 512 449 6274 15813) (.split 7 (.stop 2944 1089 61893 6663) (.split 0 (.stop 170240 36289 2050 90499) (.split 9 (.split 3 (.stop 37248 42433 1474 11144) (.stop 21376 14209 38852 67657)) (.stop 0 1793 3522 135372))))) (.stop 1792 5121 126530 88260)),
(.split 14 (.stop 64 321 326 64) (.split 9 (.stop 512 65 3332 13577) (.stop 193 8778 14667 193))),
(.split 17 (.stop 0 4737 1282 4547) (.split 20 (.stop 110336 103937 26434 7767684) (.split 8 (.stop 320832 4225 46850 2222662) (.split 4 (.stop 203072 23937 48514 50374) (.stop 2816 75202 89733 588746))))),
(.split 6 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 0 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 3 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0)),
(.split 5 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 5 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652))⟩
set_option maxHeartbeats 1200000 in
theorem ban249 : Removed atlas 201 2 3 := removed (C:=cv249) (by decide +kernel)
def cv250 : Cover := ⟨(.split 7 (.split 0 (.stop 832 513 1090 15621) (.split 6 (.split 9 (.stop 0 65 68 0) (.stop 576 1475 2692 101512)) (.stop 24576 70145 47043 1887046))) (.stop 2560 513 82372 44101)),
(.split 9 (.split 7 (.split 6 (.stop 0 65 66 0) (.stop 2496 2049 3266 101511)) (.stop 128 577 1666 33799)) (.stop 192 14662 8775 192)),
(.split 5 (.stop 0 961 1474 259) (.split 6 (.stop 2112 2817 514 135366) (.stop 1664 577 1858 33796))),
(.split 3 (.split 4 (.stop 1024 1281 1410 19075) (.stop 896 961 514 67656)) (.stop 320 1409 45570 17603)),
(.split 0 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 3 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0)),
(.split 9 (.stop 0 2049 1282 1027) (.stop 128 513 1155 33797)),
(.split 7 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259))⟩
set_option maxHeartbeats 1200000 in
theorem ban250 : Removed atlas 202 3 3 := removed (C:=cv250) (by decide +kernel)
def cv251 : Cover := ⟨(.split 8 (.split 19 (.split 5 (.stop 128 65 322 128) (.split 18 (.stop 960 897 386 67653) (.stop 0 67 453 0))) (.stop 2496 8194 3331 1218758)) (.stop 2560 513 44100 82373)),
(.split 9 (.split 8 (.split 4 (.stop 1408 19329 25538 353219) (.stop 34688 42113 123844 43205)) (.stop 128 577 1666 33799)) (.stop 193 8774 14663 193)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 0 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 3 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0)),
(.split 18 (.stop 0 4609 6466 1219) (.stop 1856 769 176578 30852)),
(.split 0 (.stop 0 129 1026 516) (.split 18 (.stop 13184 56193 30914 1358597) (.stop 345920 56833 984707 4914948)))⟩
set_option maxHeartbeats 1200000 in
theorem ban251 : Removed atlas 203 0 3 := removed (C:=cv251) (by decide +kernel)
def cv252 : Cover := ⟨(.split 8 (.split 12 (.stop 704 1 194 1668) (.split 5 (.split 9 (.stop 0 65 68 0) (.stop 576 450 4 33801)) (.stop 128 897 5827 44101))) (.stop 2560 513 44100 82373)),
(.split 14 (.stop 64 321 326 64) (.split 8 (.stop 320 513 387 1476) (.stop 704 4737 19075 132423))),
(.split 6 (.split 9 (.stop 256 705 13186 16131) (.stop 256 835 1284 33798)) (.stop 0 3841 61764 100037)),
(.split 3 (.split 4 (.stop 1024 1281 1410 19075) (.stop 896 961 514 67656)) (.stop 320 1409 45570 17603)),
(.split 0 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 3 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0)),
(.split 1 (.stop 0 2561 1154 260) (.split 19 (.stop 576 3841 113284 176581) (.stop 897 4292 67655 897))),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban252 : Removed atlas 203 2 3 := removed (C:=cv252) (by decide +kernel)
def cv253 : Cover := ⟨(.split 5 (.stop 0 513 515 1348) (.split 7 (.stop 1280 65 322 33795) (.split 15 (.split 12 (.stop 64128 1537 322 193096) (.stop 1152 9537 578 2052)) (.stop 74240 6145 123589 5060679)))),
(.split 14 (.stop 64 321 326 64) (.split 9 (.stop 704 1281 3138 5126) (.stop 3 1863 4297 3))),
(.split 15 (.stop 0 2241 1986 5251) (.split 9 (.stop 1600 129 23299 12356) (.stop 27200 320770 117635 135365))),
(.split 8 (.stop 128 449 2498 2051) (.stop 128 1409 41154 26436)),
(.split 0 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 3 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0)),
(.split 6 (.stop 0 2945 1538 260) (.stop 1344 129 42627 52932)),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban253 : Removed atlas 205 2 3 := removed (C:=cv253) (by decide +kernel)
def cv254 : Cover := ⟨(.split 2 (.stop 0 129 962 1475) (.split 6 (.stop 64704 25345 14338 1139268) (.split 0 (.split 3 (.stop 67328 23745 5826 1181959) (.stop 0 450 325 0)) (.split 8 (.split 5 (.stop 22400 21121 8770 245768) (.stop 0 450 325 0)) (.stop 384 1793 386 1795))))),
(.split 4 (.stop 192 897 3074 4803) (.split 9 (.stop 23488 5953 13954 663814) (.stop 3520 132098 4099 135365))),
(.split 5 (.split 9 (.stop 1024 1281 19074 1411) (.stop 2944 129 1474 135368)) (.stop 320 1409 17602 45571)),
(.split 3 (.split 4 (.stop 1024 1281 1410 19075) (.stop 896 961 514 67656)) (.stop 320 1409 45570 17603)),
(.split 0 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 3 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0)),
(.split 5 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0)),
(.split 8 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581))⟩
set_option maxHeartbeats 1200000 in
theorem ban254 : Removed atlas 206 3 3 := removed (C:=cv254) (by decide +kernel)
def cv255 : Cover := ⟨(.split 23 (.split 3 (.stop 3072 705 9026 20099) (.split 24 (.split 1 (.split 2 (.stop 128 1153 1475 33800) (.stop 0 450 324 0)) (.stop 93440 109825 67650 1988)) (.stop 960 4738 7555 1218761))) (.stop 9536 3265 189826 1020035)),
(.split 4 (.stop 192 897 3074 4803) (.split 23 (.split 24 (.split 20 (.stop 0 65 66 0) (.stop 128 65 642 39689)) (.stop 27648 102401 77250 406214)) (.stop 116096 525377 1073026 25559753))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 0 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 3 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0)),
(.split 24 (.stop 0 8961 3970 516) (.stop 4480 8386 1073029 547526)),
(.split 20 (.stop 0 2241 4866 4995) (.stop 12032 36865 2234435 2358085))⟩
set_option maxHeartbeats 1200000 in
theorem ban255 : Removed atlas 207 0 3 := removed (C:=cv255) (by decide +kernel)
def cv256 : Cover := ⟨(.split 12 (.split 2 (.stop 0 449 642 1988) (.split 20 (.stop 1664 577 35268 80902) (.split 3 (.stop 4160 257 1282 67653) (.stop 896 451 1092 896)))) (.stop 512 1 1091 1861)),
(.split 14 (.stop 192 321 1090 192) (.split 4 (.stop 704 6081 4099 32775) (.stop 2816 1025 29380 5837))),
(.split 15 (.stop 0 2049 4098 451) (.stop 1664 14657 401794 1258501)),
(.split 3 (.split 4 (.stop 1024 1281 1410 19075) (.stop 896 961 514 67656)) (.stop 320 1409 45570 17603)),
(.split 0 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 3 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0)),
(.split 11 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 19 (.stop 0 8577 10690 4547) (.stop 576 1665 203076 30855))⟩
set_option maxHeartbeats 1200000 in
theorem ban256 : Removed atlas 207 1 3 := removed (C:=cv256) (by decide +kernel)
def cv257 : Cover := ⟨(.split 0 (.stop 0 65 578 1539) (.split 6 (.split 7 (.split 9 (.stop 0 65 66 0) (.stop 1792 1 3523 135368)) (.stop 28032 9281 17090 33796)) (.stop 1792 5121 126533 88263))),
(.split 9 (.split 6 (.split 3 (.stop 4352 4545 2 32327) (.stop 3584 6657 14659 170696)) (.stop 576 129 1666 33796)) (.stop 192 14662 8775 192)),
(.split 5 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 1 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 2 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 6 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 8 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 0 (.stop 0 897 1986 707) (.stop 512 1537 44098 11716))⟩
set_option maxHeartbeats 1200000 in
theorem ban257 : Removed atlas 211 3 3 := removed (C:=cv257) (by decide +kernel)
def cv258 : Cover := ⟨(.split 0 (.stop 0 65 578 1539) (.split 8 (.split 1 (.stop 83456 98561 8898 317893) (.split 5 (.stop 135360 99969 6210 25220) (.stop 30720 74753 29379 2522951))) (.stop 18944 2561 11715 450375))),
(.split 9 (.split 5 (.split 8 (.stop 0 65 66 0) (.stop 896 961 515 33800)) (.stop 576 129 1666 33795)) (.stop 193 8774 14663 193)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 1 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 2 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 7 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 5 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 0 (.stop 0 897 1986 707) (.stop 512 1537 44098 11716))⟩
set_option maxHeartbeats 1200000 in
theorem ban258 : Removed atlas 212 0 3 := removed (C:=cv258) (by decide +kernel)
def cv259 : Cover := ⟨(.split 0 (.stop 0 65 578 1539) (.split 8 (.split 1 (.stop 83456 98561 8898 317893) (.split 5 (.stop 135360 99969 6210 25220) (.stop 30720 74753 29379 2522951))) (.stop 18944 2561 11715 450375))),
(.split 14 (.stop 64 321 326 64) (.split 9 (.stop 512 65 3332 13577) (.stop 193 8778 14667 193))),
(.split 17 (.stop 0 4737 1282 4547) (.split 1 (.split 18 (.stop 350336 331137 138243 7467397) (.split 4 (.stop 26432 3585 4994 8774) (.split 6 (.stop 67648 28673 18370 3971) (.stop 705 326 585 705)))) (.stop 0 2885 5831 0))),
(.split 1 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 2 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 7 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 5 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 0 (.stop 0 897 1986 707) (.stop 512 1537 44098 11716))⟩
set_option maxHeartbeats 1200000 in
theorem ban259 : Removed atlas 212 2 3 := removed (C:=cv259) (by decide +kernel)
def cv260 : Cover := ⟨(.split 0 (.stop 0 65 578 1539) (.split 2 (.stop 6208 2817 514 67652) (.split 6 (.split 19 (.stop 64 324 325 64) (.stop 832 30657 225156 2247689)) (.stop 7616 107521 45571 2892425)))),
(.split 9 (.split 7 (.split 6 (.stop 0 65 66 0) (.stop 2496 2049 3266 101511)) (.stop 128 577 1666 33799)) (.stop 192 14662 8775 192)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 1 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 2 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 23 (.stop 0 14209 9346 259) (.stop 128 14401 1099523 1625028)),
(.split 9 (.stop 0 2049 1282 1027) (.stop 128 513 1155 33797)),
(.split 0 (.stop 0 897 1986 707) (.stop 512 1537 44098 11716))⟩
set_option maxHeartbeats 1200000 in
theorem ban260 : Removed atlas 213 0 3 := removed (C:=cv260) (by decide +kernel)
def cv261 : Cover := ⟨(.split 0 (.stop 0 65 578 1539) (.split 12 (.split 5 (.stop 155968 1569089 22402 50563) (.stop 4992 78209 47044 2257989)) (.stop 512 1 1093 1863))),
(.split 14 (.stop 192 321 1090 192) (.split 3 (.stop 128 1473 258 3978) (.stop 896 8833 14658 214854))),
(.split 6 (.split 4 (.stop 0 129 3266 5571) (.stop 31936 12801 8962 67652)) (.stop 0 3841 61764 100037)),
(.split 1 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 2 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 8 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 11 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 0 (.stop 0 897 1986 707) (.stop 512 1537 44098 11716))⟩
set_option maxHeartbeats 1200000 in
theorem ban261 : Removed atlas 214 1 3 := removed (C:=cv261) (by decide +kernel)
def cv262 : Cover := ⟨(.split 0 (.stop 0 65 578 1539) (.split 12 (.stop 72064 65 7490 110340) (.split 1 (.stop 3008 513 18434 34886) (.split 5 (.stop 27904 54849 2882 1588231) (.stop 4992 78209 47043 2257992))))),
(.split 14 (.stop 64 321 326 64) (.split 8 (.stop 320 513 387 1476) (.stop 704 4737 19075 132423))),
(.split 6 (.split 4 (.stop 0 129 3266 5571) (.stop 31936 12801 8962 67652)) (.stop 0 3841 61764 100037)),
(.split 1 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 2 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 8 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 20 (.stop 0 257 3010 196) (.stop 896 1409 79426 70596)),
(.split 0 (.stop 0 897 1986 707) (.stop 512 1537 44098 11716))⟩
set_option maxHeartbeats 1200000 in
theorem ban262 : Removed atlas 214 2 3 := removed (C:=cv262) (by decide +kernel)
def cv263 : Cover := ⟨(.split 0 (.stop 0 65 578 1539) (.split 12 (.split 11 (.stop 0 65 324 0) (.stop 192 3201 3266 516)) (.stop 512 1 1093 1863))),
(.split 14 (.stop 192 321 1090 192) (.split 3 (.stop 128 1473 258 3978) (.stop 896 8833 14658 214854))),
(.split 7 (.stop 128 449 2498 2051) (.stop 128 1409 41154 26436)),
(.split 1 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 2 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 18 (.stop 0 257 3010 196) (.stop 896 1409 79426 70596)),
(.split 11 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 0 (.stop 0 897 1986 707) (.stop 512 1537 44098 11716))⟩
set_option maxHeartbeats 1200000 in
theorem ban263 : Removed atlas 215 1 3 := removed (C:=cv263) (by decide +kernel)
def cv264 : Cover := ⟨(.split 0 (.stop 0 65 578 1539) (.split 12 (.stop 72064 65 7490 110340) (.split 1 (.stop 3008 513 18434 34886) (.split 24 (.stop 192 1089 325 192) (.stop 2944 129 1474 406218))))),
(.split 14 (.stop 64 321 326 64) (.split 5 (.stop 512 577 4228 8201) (.stop 2304 7553 72069 322311))),
(.split 7 (.stop 128 449 2498 2051) (.stop 128 1409 41154 26436)),
(.split 1 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 2 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 12 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 15 (.stop 0 2177 6082 4803) (.stop 21824 9857 105923 1567621)),
(.split 0 (.stop 0 897 1986 707) (.stop 512 1537 44098 11716))⟩
set_option maxHeartbeats 1200000 in
theorem ban264 : Removed atlas 215 2 3 := removed (C:=cv264) (by decide +kernel)
def cv265 : Cover := ⟨(.split 0 (.stop 0 65 578 1539) (.split 2 (.stop 6208 2817 514 67652) (.split 5 (.stop 203072 38145 162050 180164) (.split 7 (.stop 1280 65 322 33799) (.split 23 (.stop 320 129 770 68) (.split 8 (.stop 192 65 70 192) (.stop 55040 38401 2626 67659))))))),
(.split 18 (.stop 192 8321 12802 965) (.split 4 (.stop 7744 1089 136835 139784) (.split 6 (.split 1 (.stop 99008 135361 16514 37382) (.stop 193 580 71 193)) (.stop 9600 68097 31619 52869)))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 1 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 2 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 5 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 6 (.stop 0 2945 1538 260) (.stop 1344 129 42627 52932)),
(.split 0 (.stop 0 897 1986 707) (.stop 512 1537 44098 11716))⟩
set_option maxHeartbeats 1200000 in
theorem ban265 : Removed atlas 216 0 3 := removed (C:=cv265) (by decide +kernel)
def cv266 : Cover := ⟨(.split 0 (.stop 0 65 578 1539) (.split 2 (.stop 6208 2817 514 67652) (.split 20 (.split 24 (.split 23 (.stop 0 65 66 0) (.stop 54656 30721 28738 203077)) (.stop 21760 833 94914 304645)) (.stop 6400 76417 91205 6921289)))),
(.split 9 (.stop 192 1665 3074 4035) (.split 18 (.stop 67648 22529 79747 1972422) (.split 23 (.stop 312768 182849 34050 796550) (.stop 63552 158337 76482 12254349)))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 1 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 2 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 7 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 19 (.stop 0 5313 8578 4739) (.stop 896 5249 1218 406215)),
(.split 0 (.stop 0 897 1986 707) (.stop 512 1537 44098 11716))⟩
set_option maxHeartbeats 1200000 in
theorem ban266 : Removed atlas 218 0 3 := removed (C:=cv266) (by decide +kernel)
def cv267 : Cover := ⟨(.split 0 (.stop 0 65 578 1539) (.split 12 (.stop 72064 65 7490 110340) (.split 1 (.stop 3008 513 18434 34886) (.split 5 (.stop 1408 513 7300 67655) (.stop 138048 42817 160642 51462))))),
(.split 18 (.stop 192 2177 2562 11203) (.stop 14528 1025 741827 295813)),
(.split 5 (.stop 0 321 1155 516) (.split 4 (.stop 2944 897 39491 52228) (.stop 107264 30721 30914 135365))),
(.split 1 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 2 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 12 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 8 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612)),
(.split 0 (.stop 0 897 1986 707) (.stop 512 1537 44098 11716))⟩
set_option maxHeartbeats 1200000 in
theorem ban267 : Removed atlas 219 2 3 := removed (C:=cv267) (by decide +kernel)
def cv268 : Cover := ⟨(.split 0 (.stop 0 65 578 1539) (.split 2 (.stop 6208 2817 514 67652) (.split 5 (.stop 203072 120705 32130 31684) (.split 20 (.stop 384 321 66 33802) (.split 6 (.stop 3392 129 770 323) (.split 3 (.stop 179264 159489 14594 78794) (.stop 14976 3393 3586 16582))))))),
(.split 18 (.stop 192 8321 12802 965) (.split 9 (.stop 49984 3713 8834 188355) (.split 1 (.stop 551616 46017 240772 90757) (.split 4 (.stop 704 321 1154 33806) (.stop 257 453 74 257))))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 1 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 2 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 20 (.stop 0 3329 6082 1731) (.stop 512 1537 132418 35269)),
(.split 5 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187)),
(.split 0 (.stop 0 897 1986 707) (.stop 512 1537 44098 11716))⟩
set_option maxHeartbeats 1200000 in
theorem ban268 : Removed atlas 220 0 3 := removed (C:=cv268) (by decide +kernel)
def cv269 : Cover := ⟨(.split 0 (.stop 0 65 578 1539) (.split 12 (.stop 72064 65 7490 110340) (.split 15 (.stop 960 3841 17666 24134) (.stop 9536 449 763910 702087)))),
(.split 14 (.stop 64 321 326 64) (.split 7 (.stop 1088 1 195 5380) (.stop 5824 1857 13186 125063))),
(.split 18 (.stop 0 3009 2114 5763) (.split 9 (.stop 5056 513 169219 111812) (.stop 258 68 11719 258))),
(.split 1 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 2 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 12 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 5 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187)),
(.split 0 (.stop 0 897 1986 707) (.stop 512 1537 44098 11716))⟩
set_option maxHeartbeats 1200000 in
theorem ban269 : Removed atlas 220 2 3 := removed (C:=cv269) (by decide +kernel)
def cv270 : Cover := ⟨(.split 1 (.stop 0 577 66 1540) (.split 7 (.split 0 (.stop 83456 98561 8898 317892) (.split 6 (.stop 135360 99969 6210 25220) (.stop 30720 74753 29379 2522952))) (.stop 18944 2561 11715 450374))),
(.split 9 (.split 6 (.split 7 (.stop 0 65 66 0) (.stop 896 961 515 33800)) (.stop 576 129 1666 33796)) (.stop 192 14662 8775 192)),
(.split 0 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 6 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 1 (.stop 0 897 1986 707) (.stop 512 1537 44098 11716)),
(.split 3 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 8 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155))⟩
set_option maxHeartbeats 1200000 in
theorem ban270 : Removed atlas 221 0 3 := removed (C:=cv270) (by decide +kernel)
def cv271 : Cover := ⟨(.split 1 (.stop 0 577 66 1540) (.split 5 (.split 8 (.split 9 (.stop 0 65 66 0) (.stop 0 1793 3522 135369)) (.stop 28032 9281 17090 33796)) (.stop 1792 5121 126532 88262))),
(.split 9 (.split 5 (.split 2 (.stop 4352 4545 2 32327) (.stop 3584 6657 14659 170696)) (.stop 576 129 1666 33795)) (.stop 193 8774 14663 193)),
(.split 0 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 6 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 7 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 1 (.stop 0 897 1986 707) (.stop 512 1537 44098 11716)),
(.split 3 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 5 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652))⟩
set_option maxHeartbeats 1200000 in
theorem ban271 : Removed atlas 222 3 3 := removed (C:=cv271) (by decide +kernel)
def cv272 : Cover := ⟨(.split 1 (.stop 0 577 66 1540) (.split 3 (.stop 6208 2817 514 67651) (.split 6 (.split 7 (.split 9 (.stop 0 65 66 0) (.stop 6336 23553 15939 33799)) (.stop 1280 513 1218 67657)) (.stop 4992 78209 47045 2257991)))),
(.split 14 (.stop 192 321 1090 192) (.split 4 (.stop 704 2817 3842 23754) (.stop 0 1860 4298 0))),
(.split 0 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 19 (.stop 0 3585 130 2243) (.stop 896 5249 1218 406213)),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 1 (.stop 0 897 1986 707) (.stop 512 1537 44098 11716)),
(.split 3 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 7 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259))⟩
set_option maxHeartbeats 1200000 in
theorem ban272 : Removed atlas 223 1 3 := removed (C:=cv272) (by decide +kernel)
def cv273 : Cover := ⟨(.split 1 (.stop 0 577 66 1540) (.split 20 (.stop 6208 2817 13058 67651) (.split 19 (.split 5 (.stop 191168 139585 78082 13827) (.stop 23168 192641 47043 8322631)) (.stop 2496 87682 347779 1218758)))),
(.split 9 (.split 8 (.split 5 (.stop 0 65 66 0) (.stop 2496 2049 3266 101510)) (.stop 128 577 1666 33799)) (.stop 193 8774 14663 193)),
(.split 0 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 9 (.stop 0 2049 1282 1027) (.stop 512 129 1154 33797)),
(.split 1 (.stop 0 897 1986 707) (.stop 512 1537 44098 11716)),
(.split 3 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 20 (.stop 0 6145 5762 1156) (.stop 256 65 10243 29380))⟩
set_option maxHeartbeats 1200000 in
theorem ban273 : Removed atlas 224 0 3 := removed (C:=cv273) (by decide +kernel)
def cv274 : Cover := ⟨(.split 15 (.stop 0 65 3202 1732) (.split 11 (.stop 100032 1 3842 185411) (.stop 512 1 1860 1094))),
(.split 14 (.stop 64 321 326 64) (.split 8 (.stop 320 513 387 1476) (.stop 704 4737 19075 132423))),
(.split 0 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 5 (.stop 128 2497 834 5891) (.split 4 (.stop 192 129 9987 11716) (.stop 1 68 1734 1))),
(.split 9 (.stop 0 2049 1282 1027) (.stop 512 129 1154 33797)),
(.split 1 (.stop 0 897 1986 707) (.stop 512 1537 44098 11716)),
(.split 3 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban274 : Removed atlas 224 2 3 := removed (C:=cv274) (by decide +kernel)
def cv275 : Cover := ⟨(.split 1 (.stop 0 577 66 1540) (.split 20 (.stop 6208 2817 13058 67651) (.split 3 (.stop 18496 513 9731 169221) (.split 8 (.stop 63232 29761 7490 445960) (.split 0 (.stop 192 68 69 192) (.stop 55040 38401 67651 2630)))))),
(.split 15 (.stop 64 3713 1474 5766) (.split 4 (.stop 8768 129 1538 26438) (.split 5 (.split 9 (.stop 83008 209537 39682 2889480) (.stop 2 452 73 2)) (.stop 9600 68097 31618 52868)))),
(.split 0 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 5 (.stop 0 2945 1538 260) (.stop 1344 129 42627 52932)),
(.split 1 (.stop 0 897 1986 707) (.stop 512 1537 44098 11716)),
(.split 3 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 6 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884))⟩
set_option maxHeartbeats 1200000 in
theorem ban275 : Removed atlas 225 0 3 := removed (C:=cv275) (by decide +kernel)
def cv276 : Cover := ⟨(.split 20 (.stop 0 1601 66 3331) (.split 12 (.stop 100032 1 3842 185414) (.stop 512 1 1093 1863))),
(.split 14 (.stop 192 321 1090 192) (.split 4 (.stop 704 2817 3842 23754) (.stop 0 1860 4298 0))),
(.split 0 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 8 (.stop 128 449 2498 2051) (.stop 128 1409 41154 26436)),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 1 (.stop 0 897 1986 707) (.stop 512 1537 44098 11716)),
(.split 3 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 24 (.stop 0 6849 4738 3587) (.stop 14080 13186 1474885 26439))⟩
set_option maxHeartbeats 1200000 in
theorem ban276 : Removed atlas 226 1 3 := removed (C:=cv276) (by decide +kernel)
def cv277 : Cover := ⟨(.split 15 (.stop 0 65 3202 1732) (.split 11 (.stop 100032 1 3842 185411) (.stop 512 1 1860 1094))),
(.split 14 (.stop 64 321 326 64) (.split 9 (.stop 704 1281 3138 5126) (.stop 3 1863 4297 3))),
(.split 0 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 8 (.stop 128 449 2498 2051) (.stop 128 1409 41154 26436)),
(.split 19 (.stop 0 6849 4738 3587) (.stop 14080 13186 1474885 26439)),
(.split 1 (.stop 0 897 1986 707) (.stop 512 1537 44098 11716)),
(.split 3 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban277 : Removed atlas 226 2 3 := removed (C:=cv277) (by decide +kernel)
def cv278 : Cover := ⟨(.split 1 (.stop 0 577 66 1540) (.split 24 (.split 19 (.stop 6016 1409 10306 194244) (.stop 12288 27010 17859 67652)) (.stop 9024 30082 115971 406213))),
(.split 14 (.stop 192 321 1090 192) (.split 4 (.stop 704 2817 3842 23754) (.stop 0 1860 4298 0))),
(.split 0 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 23 (.stop 128 11393 1538 15875) (.split 4 (.stop 1600 129 12355 23300) (.stop 90368 348033 27202 135365))),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 1 (.stop 0 897 1986 707) (.stop 512 1537 44098 11716)),
(.split 3 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 8 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581))⟩
set_option maxHeartbeats 1200000 in
theorem ban278 : Removed atlas 227 1 3 := removed (C:=cv278) (by decide +kernel)
def cv279 : Cover := ⟨(.split 1 (.stop 0 577 66 1540) (.split 6 (.stop 44096 2561 28162 47044) (.split 3 (.stop 73536 93825 13186 4454213) (.split 15 (.stop 51456 5377 221250 137987) (.stop 60032 153217 24899 478791))))),
(.split 9 (.stop 192 1665 3074 4035) (.split 2 (.stop 135360 1281 6274 84292) (.split 12 (.stop 8768 769 386 14664) (.split 0 (.split 4 (.stop 12224 28737 101506 89731) (.split 15 (.split 18 (.stop 94848 259393 38530 414474) (.stop 185344 461697 383298 1828163)) (.stop 41792 7553 172162 5581779))) (.stop 896 1217 4805 101515))))),
(.split 0 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 6 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0)),
(.split 1 (.stop 0 897 1986 707) (.stop 512 1537 44098 11716)),
(.split 3 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 15 (.stop 0 2241 4866 4995) (.stop 12032 36865 2234435 2358085))⟩
set_option maxHeartbeats 1200000 in
theorem ban279 : Removed atlas 228 0 3 := removed (C:=cv279) (by decide +kernel)
def cv280 : Cover := ⟨(.split 1 (.stop 0 577 66 1540) (.split 6 (.stop 44096 2561 28162 47044) (.split 18 (.stop 704 2881 67 704) (.stop 7424 65 900 812488)))),
(.split 14 (.stop 192 321 1090 192) (.split 4 (.stop 704 2817 3842 23754) (.stop 0 1860 4298 0))),
(.split 0 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 6 (.split 9 (.stop 1024 1281 19074 1411) (.stop 128 2945 1475 135368)) (.stop 320 1409 17602 45571)),
(.split 6 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0)),
(.split 1 (.stop 0 897 1986 707) (.stop 512 1537 44098 11716)),
(.split 3 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 24 (.stop 0 8577 10690 4547) (.stop 576 1665 203076 30855))⟩
set_option maxHeartbeats 1200000 in
theorem ban280 : Removed atlas 228 1 3 := removed (C:=cv280) (by decide +kernel)
def cv281 : Cover := ⟨(.split 1 (.stop 0 577 66 1540) (.split 20 (.stop 6208 2817 13058 67651) (.split 3 (.stop 18496 513 9731 169221) (.split 6 (.stop 214848 2433 36611 6123464) (.stop 103616 4609 121411 35460))))),
(.split 4 (.stop 192 1665 3586 3526) (.split 9 (.stop 10432 961 203653 152326) (.split 24 (.stop 64 325 328 64) (.stop 9538 67655 11336 9538)))),
(.split 0 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 7 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612)),
(.split 1 (.stop 0 897 1986 707) (.stop 512 1537 44098 11716)),
(.split 3 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 20 (.stop 0 6145 5762 1156) (.stop 256 65 10243 29380))⟩
set_option maxHeartbeats 1200000 in
theorem ban281 : Removed atlas 230 0 3 := removed (C:=cv281) (by decide +kernel)
def cv282 : Cover := ⟨(.split 1 (.stop 0 577 66 1540) (.split 3 (.stop 6208 2817 514 67651) (.split 12 (.split 11 (.stop 0 65 326 0) (.split 18 (.stop 192 65 5250 903) (.stop 91904 238337 1427779 609350))) (.stop 12992 2561 901 50055)))),
(.split 14 (.stop 192 321 1090 192) (.split 4 (.stop 704 2817 3842 23754) (.stop 0 1860 4298 0))),
(.split 0 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 6 (.stop 0 321 1155 516) (.split 4 (.stop 2944 897 39491 52228) (.stop 30720 107265 30915 135365))),
(.split 7 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612)),
(.split 1 (.stop 0 897 1986 707) (.stop 512 1537 44098 11716)),
(.split 3 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 18 (.stop 0 5441 3330 1796) (.stop 512 2561 203075 291396))⟩
set_option maxHeartbeats 1200000 in
theorem ban282 : Removed atlas 230 1 3 := removed (C:=cv282) (by decide +kernel)
def cv283 : Cover := ⟨(.split 1 (.split 3 (.stop 64 1 1410 2884) (.split 2 (.split 4 (.stop 0 65 68 0) (.stop 1792 1 3523 135368)) (.stop 0 322 452 0))) (.stop 1792 5121 126531 88261)),
(.split 4 (.split 1 (.split 2 (.stop 0 65 66 0) (.stop 896 961 515 33800)) (.stop 576 129 1666 33796)) (.stop 192 14662 8775 192)),
(.split 0 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 6 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 1 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 1 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 3 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 3 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155))⟩
set_option maxHeartbeats 1200000 in
theorem ban283 : Removed atlas 231 3 3 := removed (C:=cv283) (by decide +kernel)
def cv284 : Cover := ⟨(.split 1 (.split 6 (.split 2 (.split 4 (.stop 0 65 67 0) (.stop 1792 1 3523 135367)) (.stop 32000 2817 47042 1733958)) (.stop 25984 106625 91202 2172614)) (.stop 1792 5121 126531 88261)),
(.split 4 (.split 1 (.split 2 (.stop 0 65 66 0) (.stop 896 961 515 33800)) (.stop 576 129 1666 33796)) (.stop 192 14662 8775 192)),
(.split 0 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 5 (.split 9 (.stop 256 705 13186 16131) (.stop 896 834 4 33798)) (.stop 0 3841 61764 100037)),
(.split 1 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 1 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 3 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 3 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155))⟩
set_option maxHeartbeats 1200000 in
theorem ban284 : Removed atlas 232 3 3 := removed (C:=cv284) (by decide +kernel)
def cv285 : Cover := ⟨(.split 1 (.split 5 (.stop 640 513 1090 5061) (.split 2 (.stop 141248 30977 125698 4913476) (.stop 25856 11009 47043 2252103))) (.stop 1792 5121 126531 88261)),
(.split 4 (.split 8 (.stop 2752 5313 9602 47363) (.stop 192 1537 19075 44100)) (.stop 192 14662 8775 192)),
(.split 0 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 5 (.stop 128 2497 834 5891) (.split 6 (.stop 704 129 16131 23492) (.stop 1856 577 1666 33796))),
(.split 1 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 1 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 3 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 3 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155))⟩
set_option maxHeartbeats 1200000 in
theorem ban285 : Removed atlas 233 3 3 := removed (C:=cv285) (by decide +kernel)
def cv286 : Cover := ⟨(.split 1 (.split 3 (.stop 64 1 1410 2884) (.split 2 (.split 4 (.stop 0 65 68 0) (.stop 1792 1 3523 135368)) (.stop 0 322 452 0))) (.stop 1792 5121 126531 88261)),
(.split 4 (.split 5 (.stop 0 1 194 326) (.stop 0 5633 2882 147142)) (.stop 192 14662 8775 192)),
(.split 0 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 1 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 1 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 3 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 3 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155))⟩
set_option maxHeartbeats 1200000 in
theorem ban286 : Removed atlas 234 0 3 := removed (C:=cv286) (by decide +kernel)
def cv287 : Cover := ⟨(.split 1 (.split 3 (.stop 64 1 1410 2884) (.split 12 (.split 4 (.split 2 (.stop 0 65 69 0) (.stop 0 324 454 0)) (.stop 1792 1 3523 135368)) (.stop 26432 19073 898 7428))) (.stop 1792 5121 126531 88261)),
(.split 14 (.stop 192 321 1090 192) (.split 0 (.stop 64 833 2053 4234) (.stop 1792 193 27906 70600))),
(.split 0 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 24 (.split 9 (.stop 0 1 2946 4739) (.stop 64 9091 11716 537222)) (.stop 448 2818 269316 264902)),
(.split 1 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 1 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 3 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 3 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155))⟩
set_option maxHeartbeats 1200000 in
theorem ban287 : Removed atlas 234 1 3 := removed (C:=cv287) (by decide +kernel)
def cv288 : Cover := ⟨(.split 1 (.split 15 (.stop 512 577 90052 512) (.split 2 (.stop 270272 371073 10626 1870403) (.stop 495488 6017 182466 23743304))) (.stop 1792 5121 126531 88261)),
(.split 14 (.stop 64 321 326 64) (.split 1 (.stop 3392 2177 25604 74057) (.stop 768 129 4356 16135))),
(.split 0 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 11 (.stop 128 385 258 707) (.split 7 (.split 4 (.stop 80192 55233 222082 68995) (.split 18 (.split 0 (.split 8 (.stop 50432 4353 8386 323785) (.stop 704 1 515 33804)) (.stop 19328 120321 79426 1498441)) (.stop 14912 66817 152578 97092))) (.stop 0 2884 5830 0))),
(.split 1 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 1 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 3 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 3 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155))⟩
set_option maxHeartbeats 1200000 in
theorem ban288 : Removed atlas 234 2 3 := removed (C:=cv288) (by decide +kernel)
def cv289 : Cover := ⟨(.split 1 (.split 3 (.stop 64 1 1410 2884) (.split 2 (.split 4 (.stop 0 65 68 0) (.stop 1792 1 3523 135368)) (.stop 0 322 452 0))) (.stop 1792 5121 126531 88261)),
(.split 4 (.split 1 (.split 2 (.stop 0 65 66 0) (.stop 896 961 515 33800)) (.stop 576 129 1666 33796)) (.stop 192 14662 8775 192)),
(.split 0 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 8 (.stop 128 449 2498 2051) (.stop 128 1409 41154 26436)),
(.split 1 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 1 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 3 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 3 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155))⟩
set_option maxHeartbeats 1200000 in
theorem ban289 : Removed atlas 235 3 3 := removed (C:=cv289) (by decide +kernel)
def cv290 : Cover := ⟨(.split 1 (.split 3 (.stop 64 1 1410 2884) (.split 2 (.split 4 (.stop 0 65 68 0) (.stop 1792 1 3523 135368)) (.stop 0 322 452 0))) (.stop 1792 5121 126531 88261)),
(.split 4 (.split 9 (.stop 2752 4033 26242 104963) (.stop 2816 69442 147140 1128969)) (.stop 192 14662 8775 192)),
(.split 0 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 1 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 1 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 3 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 3 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155))⟩
set_option maxHeartbeats 1200000 in
theorem ban290 : Removed atlas 236 0 3 := removed (C:=cv290) (by decide +kernel)
def cv291 : Cover := ⟨(.split 1 (.split 3 (.stop 64 1 1410 2884) (.split 2 (.split 4 (.stop 0 65 68 0) (.stop 1792 1 3523 135368)) (.stop 0 322 452 0))) (.stop 1792 5121 126531 88261)),
(.split 4 (.split 1 (.split 2 (.stop 0 65 66 0) (.stop 896 961 515 33800)) (.stop 576 129 1666 33796)) (.stop 192 14662 8775 192)),
(.split 0 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 6 (.split 2 (.stop 0 193 578 4741) (.stop 26624 39425 26434 1206979)) (.stop 320 1409 17602 45571)),
(.split 1 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 1 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 3 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 3 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155))⟩
set_option maxHeartbeats 1200000 in
theorem ban291 : Removed atlas 237 3 3 := removed (C:=cv291) (by decide +kernel)
def cv292 : Cover := ⟨(.split 1 (.split 3 (.stop 64 1 1410 2884) (.split 2 (.split 4 (.stop 0 65 68 0) (.stop 1792 1 3523 135368)) (.stop 0 322 452 0))) (.stop 1792 5121 126531 88261)),
(.split 4 (.split 9 (.stop 2752 961 40834 65795) (.stop 2560 16834 39684 195718)) (.stop 192 14662 8775 192)),
(.split 0 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 1 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 1 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 3 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 3 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155))⟩
set_option maxHeartbeats 1200000 in
theorem ban292 : Removed atlas 238 0 3 := removed (C:=cv292) (by decide +kernel)
def cv293 : Cover := ⟨(.split 1 (.split 24 (.split 4 (.stop 12800 7297 25282 57347) (.stop 1792 1 3523 135366)) (.stop 192 5377 2 609351)) (.stop 1792 5121 126531 88261)),
(.split 23 (.stop 192 2177 2562 11203) (.stop 14528 1025 741827 295813)),
(.split 0 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 11 (.stop 128 385 258 707) (.split 9 (.stop 256 513 5059 2564) (.stop 256 13315 67653 161863))),
(.split 1 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 1 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 3 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 3 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155))⟩
set_option maxHeartbeats 1200000 in
theorem ban293 : Removed atlas 238 2 3 := removed (C:=cv293) (by decide +kernel)
def cv294 : Cover := ⟨(.split 1 (.split 3 (.stop 64 1 1410 2884) (.split 6 (.stop 67648 74625 1922 166723) (.stop 106304 385 95618 793349))) (.stop 1792 5121 126531 88261)),
(.split 4 (.split 1 (.split 2 (.stop 0 65 66 0) (.stop 896 961 515 33800)) (.stop 576 129 1666 33796)) (.stop 192 14662 8775 192)),
(.split 0 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 1 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 1 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 3 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 3 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155))⟩
set_option maxHeartbeats 1200000 in
theorem ban294 : Removed atlas 239 0 3 := removed (C:=cv294) (by decide +kernel)
def cv295 : Cover := ⟨(.split 0 (.split 6 (.stop 768 513 2242 5572) (.split 2 (.stop 1792 321 16581 26247) (.stop 39296 19201 49987 485702))) (.stop 1792 5121 126530 88260)),
(.split 4 (.split 7 (.stop 2752 5313 47362 9603) (.stop 192 1537 44099 19076)) (.stop 193 8774 14663 193)),
(.split 5 (.stop 0 961 1474 259) (.split 3 (.stop 24960 71233 706 2424326) (.stop 2752 4033 1410 116228))),
(.split 1 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 2 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 2 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 0 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 0 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652))⟩
set_option maxHeartbeats 1200000 in
theorem ban295 : Removed atlas 240 3 3 := removed (C:=cv295) (by decide +kernel)
def cv296 : Cover := ⟨(.split 0 (.split 5 (.split 2 (.stop 0 1 1540 1542) (.split 4 (.stop 118336 80769 16770 203075) (.stop 0 1793 3522 135369))) (.stop 25984 106625 91202 2172613)) (.stop 1792 5121 126530 88260)),
(.split 4 (.split 0 (.split 3 (.stop 0 65 66 0) (.stop 896 961 515 33800)) (.stop 576 129 1666 33795)) (.stop 193 8774 14663 193)),
(.split 6 (.split 9 (.stop 256 705 13186 16131) (.stop 256 835 1284 33798)) (.stop 0 3841 61764 100037)),
(.split 1 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 2 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 2 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 0 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 0 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652))⟩
set_option maxHeartbeats 1200000 in
theorem ban296 : Removed atlas 241 3 3 := removed (C:=cv296) (by decide +kernel)
def cv297 : Cover := ⟨(.split 0 (.split 2 (.stop 64 1 1411 2885) (.split 3 (.split 4 (.stop 0 65 68 0) (.stop 0 1793 3522 135369)) (.stop 0 322 452 0))) (.stop 1792 5121 126530 88260)),
(.split 4 (.split 0 (.split 3 (.stop 0 65 66 0) (.stop 896 961 515 33800)) (.stop 576 129 1666 33795)) (.stop 193 8774 14663 193)),
(.split 7 (.stop 128 449 2498 2051) (.stop 128 1409 41154 26436)),
(.split 1 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 2 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 2 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 0 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 0 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652))⟩
set_option maxHeartbeats 1200000 in
theorem ban297 : Removed atlas 242 3 3 := removed (C:=cv297) (by decide +kernel)
def cv298 : Cover := ⟨(.split 0 (.split 2 (.stop 64 1 1411 2885) (.split 3 (.split 4 (.stop 0 65 68 0) (.stop 0 1793 3522 135369)) (.stop 0 322 452 0))) (.stop 1792 5121 126530 88260)),
(.split 4 (.split 6 (.stop 896 1409 2242 11334) (.stop 0 5633 2882 147141)) (.stop 193 8774 14663 193)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 1 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 2 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 2 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 0 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 0 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652))⟩
set_option maxHeartbeats 1200000 in
theorem ban298 : Removed atlas 243 0 3 := removed (C:=cv298) (by decide +kernel)
def cv299 : Cover := ⟨(.split 15 (.stop 0 1601 66 3331) (.split 12 (.stop 100032 1 3842 185414) (.stop 512 1 1093 1863))),
(.split 14 (.stop 192 321 1090 192) (.split 0 (.stop 320 897 194 1283) (.stop 2624 897 2884 66184))),
(.split 12 (.stop 0 129 2 195) (.split 9 (.stop 0 129 771 196) (.split 15 (.stop 22592 8577 518086 763912) (.stop 1856 577 5124 101513)))),
(.split 1 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 2 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 2 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 0 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 0 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652))⟩
set_option maxHeartbeats 1200000 in
theorem ban299 : Removed atlas 243 1 3 := removed (C:=cv299) (by decide +kernel)
def cv300 : Cover := ⟨(.split 0 (.split 2 (.stop 64 1 1411 2885) (.split 3 (.split 4 (.stop 0 65 68 0) (.stop 0 1793 3522 135369)) (.stop 0 322 452 0))) (.stop 1792 5121 126530 88260)),
(.split 4 (.split 0 (.split 3 (.stop 0 65 66 0) (.stop 896 961 515 33800)) (.stop 576 129 1666 33795)) (.stop 193 8774 14663 193)),
(.split 5 (.split 3 (.stop 0 193 578 4741) (.stop 26624 39425 26434 1206979)) (.stop 320 1409 17602 45571)),
(.split 1 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 2 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 2 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 0 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 0 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652))⟩
set_option maxHeartbeats 1200000 in
theorem ban300 : Removed atlas 244 3 3 := removed (C:=cv300) (by decide +kernel)
def cv301 : Cover := ⟨(.split 0 (.split 2 (.stop 64 1 1411 2885) (.split 20 (.split 4 (.stop 87744 33793 3778 118148) (.stop 0 1793 3522 135369)) (.stop 24704 200321 1539010 1779012))) (.stop 1792 5121 126530 88260)),
(.split 4 (.split 9 (.stop 2752 4033 104962 26243) (.stop 896 28355 58820 431241)) (.stop 193 8774 14663 193)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 1 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 2 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 2 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 0 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 0 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652))⟩
set_option maxHeartbeats 1200000 in
theorem ban301 : Removed atlas 245 0 3 := removed (C:=cv301) (by decide +kernel)
def cv302 : Cover := ⟨(.split 0 (.split 2 (.stop 64 1 1411 2885) (.split 3 (.split 4 (.stop 0 65 68 0) (.stop 0 1793 3522 135369)) (.stop 0 322 452 0))) (.stop 1792 5121 126530 88260)),
(.split 14 (.stop 192 321 1090 192) (.split 0 (.stop 320 897 194 1283) (.stop 2624 897 2884 66184))),
(.split 15 (.stop 0 2049 4098 451) (.stop 1664 14657 401794 1258501)),
(.split 1 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 2 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 2 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 0 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 0 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652))⟩
set_option maxHeartbeats 1200000 in
theorem ban302 : Removed atlas 245 1 3 := removed (C:=cv302) (by decide +kernel)
def cv303 : Cover := ⟨(.split 0 (.split 2 (.stop 64 1 1411 2885) (.split 5 (.stop 67648 74625 1922 166723) (.stop 106304 385 95618 793350))) (.stop 1792 5121 126530 88260)),
(.split 4 (.split 0 (.split 3 (.stop 0 65 66 0) (.stop 896 961 515 33800)) (.stop 576 129 1666 33795)) (.stop 193 8774 14663 193)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 1 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 2 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 2 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 0 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 0 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652))⟩
set_option maxHeartbeats 1200000 in
theorem ban303 : Removed atlas 246 0 3 := removed (C:=cv303) (by decide +kernel)
def cv304 : Cover := ⟨(.split 0 (.split 2 (.stop 64 1 1411 2885) (.split 3 (.split 4 (.stop 0 65 68 0) (.stop 0 1793 3522 135369)) (.stop 0 322 452 0))) (.stop 1792 5121 126530 88260)),
(.split 4 (.split 9 (.stop 2752 961 65794 40835) (.stop 2560 43459 113284 763909)) (.stop 193 8774 14663 193)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 1 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 2 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 2 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 0 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 0 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652))⟩
set_option maxHeartbeats 1200000 in
theorem ban304 : Removed atlas 247 0 3 := removed (C:=cv304) (by decide +kernel)
def cv305 : Cover := ⟨(.split 0 (.split 23 (.split 4 (.split 3 (.stop 0 65 67 0) (.stop 6080 961 33795 97540)) (.stop 0 1793 3522 135367)) (.stop 3584 16385 556356 1413062)) (.stop 1792 5121 126530 88260)),
(.split 14 (.stop 64 321 326 64) (.split 4 (.stop 512 65 3332 13577) (.stop 193 8778 14667 193))),
(.split 17 (.stop 0 4737 1282 4547) (.split 5 (.split 1 (.stop 119168 70593 7682 1700101) (.split 18 (.stop 320 1665 2050 580) (.stop 128 1475 581 128))) (.stop 512 2561 67652 97093))),
(.split 1 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 2 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 2 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 0 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 0 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652))⟩
set_option maxHeartbeats 1200000 in
theorem ban305 : Removed atlas 247 2 3 := removed (C:=cv305) (by decide +kernel)
def cv306 : Cover := ⟨(.split 2 (.split 4 (.split 1 (.stop 0 65 66 0) (.split 7 (.stop 95616 21697 77507 2035720) (.stop 74752 3585 72643 6725))) (.stop 704 2883 83845 63238)) (.stop 2560 513 82372 44101)),
(.split 4 (.split 8 (.stop 4288 5313 36866 27779) (.stop 192 1537 19075 44100)) (.stop 192 14662 8775 192)),
(.split 0 (.stop 0 961 1474 259) (.split 1 (.stop 2112 2817 514 135366) (.stop 1664 577 1858 33796))),
(.split 0 (.split 4 (.stop 256 705 13186 16131) (.stop 896 834 4 33798)) (.stop 0 3841 61764 100037)),
(.split 9 (.stop 0 2049 1282 1027) (.stop 512 129 1154 33797)),
(.split 8 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 128 513 1155 33797)),
(.split 2 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259))⟩
set_option maxHeartbeats 1200000 in
theorem ban306 : Removed atlas 248 3 3 := removed (C:=cv306) (by decide +kernel)
def cv307 : Cover := ⟨(.split 2 (.split 4 (.split 1 (.stop 0 65 66 0) (.split 5 (.stop 91200 37377 28162 2299208) (.stop 25088 144257 214851 4177479))) (.stop 704 2883 83845 63238)) (.stop 2560 513 82372 44101)),
(.split 4 (.split 2 (.split 1 (.stop 0 65 66 0) (.stop 2496 2049 3266 101511)) (.stop 128 577 1666 33799)) (.stop 192 14662 8775 192)),
(.split 0 (.stop 0 961 1474 259) (.split 1 (.stop 2112 2817 514 135366) (.stop 1664 577 1858 33796))),
(.split 8 (.stop 128 449 2498 2051) (.stop 128 1409 41154 26436)),
(.split 1 (.stop 0 4993 3010 195) (.split 5 (.stop 1216 513 16580 20613) (.stop 192 45697 58819 696197))),
(.split 5 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 128 513 1155 33797)),
(.split 2 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259))⟩
set_option maxHeartbeats 1200000 in
theorem ban307 : Removed atlas 250 3 3 := removed (C:=cv307) (by decide +kernel)
def cv308 : Cover := ⟨(.split 2 (.split 5 (.stop 1280 1537 898 8451) (.split 12 (.stop 73536 5505 1410 55876) (.stop 512 1 1094 1864))) (.stop 2560 513 82372 44101)),
(.split 14 (.stop 192 321 1090 192) (.split 4 (.stop 704 1281 2690 579) (.stop 192 2886 14666 192))),
(.split 0 (.stop 0 961 1474 259) (.split 1 (.stop 2112 2817 514 135366) (.stop 1664 577 1858 33796))),
(.split 19 (.stop 0 3585 130 2243) (.stop 896 5249 1218 406213)),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 15 (.stop 0 1985 5506 4995) (.stop 12032 36353 1616195 2640709)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 128 513 1155 33797)),
(.split 2 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259))⟩
set_option maxHeartbeats 1200000 in
theorem ban308 : Removed atlas 251 1 3 := removed (C:=cv308) (by decide +kernel)
def cv309 : Cover := ⟨(.split 2 (.split 7 (.split 4 (.stop 2048 2881 386 45572) (.stop 704 2883 83846 63239)) (.stop 4864 58625 91202 79427)) (.stop 2560 513 82372 44101)),
(.split 4 (.split 2 (.split 1 (.stop 0 65 66 0) (.stop 2496 2049 3266 101511)) (.stop 128 577 1666 33799)) (.stop 192 14662 8775 192)),
(.split 0 (.stop 0 961 1474 259) (.split 1 (.stop 2112 2817 514 135366) (.stop 1664 577 1858 33796))),
(.split 0 (.split 4 (.stop 256 705 13186 16131) (.stop 896 834 4 33798)) (.stop 0 3841 61764 100037)),
(.split 6 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0)),
(.split 7 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 128 513 1155 33797)),
(.split 2 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259))⟩
set_option maxHeartbeats 1200000 in
theorem ban309 : Removed atlas 252 3 3 := removed (C:=cv309) (by decide +kernel)
def cv310 : Cover := ⟨(.split 2 (.split 4 (.split 1 (.stop 0 65 66 0) (.split 6 (.stop 0 68 4422 0) (.stop 34496 8705 69123 1567625))) (.stop 704 2883 83845 63238)) (.stop 2560 513 82372 44101)),
(.split 4 (.split 9 (.stop 4288 961 67330 93059) (.stop 11584 61570 30979 135364)) (.stop 192 14662 8775 192)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 6 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187)),
(.split 18 (.stop 0 14209 9346 259) (.stop 128 14401 1099523 1625028)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 128 513 1155 33797)),
(.split 2 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259))⟩
set_option maxHeartbeats 1200000 in
theorem ban310 : Removed atlas 253 0 3 := removed (C:=cv310) (by decide +kernel)
def cv311 : Cover := ⟨(.split 2 (.split 12 (.split 5 (.stop 2176 2625 1666 40579) (.stop 180096 17537 3582786 300227)) (.stop 512 1 1092 1862)) (.stop 2560 513 82372 44101)),
(.split 14 (.stop 192 321 1090 192) (.split 4 (.stop 704 1281 2690 579) (.stop 192 2886 14666 192))),
(.split 0 (.stop 0 961 1474 259) (.split 1 (.stop 2112 2817 514 135366) (.stop 1664 577 1858 33796))),
(.split 19 (.stop 0 3585 130 2243) (.stop 896 5249 1218 406213)),
(.split 6 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187)),
(.split 15 (.stop 0 1985 5506 4995) (.stop 12032 36353 1616195 2640709)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 128 513 1155 33797)),
(.split 2 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259))⟩
set_option maxHeartbeats 1200000 in
theorem ban311 : Removed atlas 253 1 3 := removed (C:=cv311) (by decide +kernel)
def cv312 : Cover := ⟨(.split 2 (.split 4 (.split 7 (.stop 10240 8897 1794 52931) (.split 1 (.stop 0 67 68 0) (.stop 896 7681 3907 344393))) (.stop 704 2883 83845 63238)) (.stop 2560 513 82372 44101)),
(.split 4 (.split 2 (.split 1 (.stop 0 65 66 0) (.stop 2496 2049 3266 101511)) (.stop 128 577 1666 33799)) (.stop 192 14662 8775 192)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 7 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612)),
(.split 15 (.stop 0 3329 6082 1731) (.stop 512 1537 132418 35269)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 128 513 1155 33797)),
(.split 2 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259))⟩
set_option maxHeartbeats 1200000 in
theorem ban312 : Removed atlas 254 0 3 := removed (C:=cv312) (by decide +kernel)
def cv313 : Cover := ⟨(.split 3 (.split 4 (.split 0 (.stop 0 65 66 0) (.split 6 (.stop 91200 37377 28162 2299207) (.stop 25088 144257 214851 4177478))) (.stop 704 578 1413 39686)) (.stop 2560 513 44100 82373)),
(.split 4 (.split 3 (.split 0 (.stop 0 65 66 0) (.stop 2496 2049 3266 101510)) (.stop 128 577 1666 33799)) (.stop 193 8774 14663 193)),
(.split 7 (.stop 128 449 2498 2051) (.stop 128 1409 41154 26436)),
(.split 0 (.stop 128 2497 834 5891) (.split 1 (.stop 704 129 16131 23492) (.stop 1856 577 1666 33796))),
(.split 4 (.stop 0 2049 1282 1027) (.stop 512 129 1154 33797)),
(.split 3 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 0 (.stop 0 4993 3010 195) (.split 6 (.stop 1216 513 16580 20613) (.stop 192 45697 58819 696197))),
(.split 6 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884))⟩
set_option maxHeartbeats 1200000 in
theorem ban313 : Removed atlas 255 3 3 := removed (C:=cv313) (by decide +kernel)
def cv314 : Cover := ⟨(.split 3 (.split 19 (.split 0 (.stop 128 65 322 128) (.split 6 (.stop 304640 99009 180034 5635) (.stop 0 67 8520 0))) (.stop 2496 8194 3331 1218758)) (.stop 2560 513 44100 82373)),
(.split 4 (.split 24 (.stop 4288 5313 315010 184835) (.stop 15424 79233 388548 2556806)) (.stop 193 8774 14663 193)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 8 (.stop 128 449 2498 2051) (.stop 128 1409 41154 26436)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 512 129 1154 33797)),
(.split 3 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 6 (.stop 0 2945 1538 260) (.stop 1344 129 42627 52932)),
(.split 0 (.stop 0 5313 3330 515) (.split 18 (.stop 2944 3009 148612 169221) (.stop 0 579 11717 0)))⟩
set_option maxHeartbeats 1200000 in
theorem ban314 : Removed atlas 256 0 3 := removed (C:=cv314) (by decide +kernel)
def cv315 : Cover := ⟨(.split 15 (.stop 0 1601 66 3331) (.split 12 (.stop 100032 1 3842 185414) (.stop 512 1 1093 1863))),
(.split 14 (.stop 192 321 1090 192) (.split 4 (.stop 64 257 130 1349) (.stop 705 14662 26442 705))),
(.split 1 (.split 4 (.stop 256 705 13186 16131) (.stop 256 835 1284 33798)) (.stop 0 3841 61764 100037)),
(.split 8 (.stop 128 449 2498 2051) (.stop 128 1409 41154 26436)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 512 129 1154 33797)),
(.split 3 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 6 (.stop 0 2945 1538 260) (.stop 1344 129 42627 52932)),
(.split 19 (.stop 0 6849 4738 3587) (.stop 14080 13186 1474885 26439))⟩
set_option maxHeartbeats 1200000 in
theorem ban315 : Removed atlas 256 1 3 := removed (C:=cv315) (by decide +kernel)
def cv316 : Cover := ⟨(.split 3 (.split 12 (.stop 704 1 194 1668) (.split 0 (.split 4 (.stop 0 65 68 0) (.stop 576 450 4 33801)) (.stop 128 897 5827 44101))) (.stop 2560 513 44100 82373)),
(.split 14 (.stop 64 321 326 64) (.split 3 (.stop 320 513 387 1476) (.stop 704 4737 19075 132423))),
(.split 1 (.split 4 (.stop 256 705 13186 16131) (.stop 256 835 1284 33798)) (.stop 0 3841 61764 100037)),
(.split 8 (.stop 128 449 2498 2051) (.stop 128 1409 41154 26436)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 512 129 1154 33797)),
(.split 3 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 6 (.stop 0 2945 1538 260) (.stop 1344 129 42627 52932)),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban316 : Removed atlas 256 2 3 := removed (C:=cv316) (by decide +kernel)
def cv317 : Cover := ⟨(.split 3 (.split 8 (.split 4 (.stop 2048 2881 386 45571) (.stop 704 578 1414 39687)) (.stop 4864 58625 91202 79428)) (.stop 2560 513 44100 82373)),
(.split 4 (.split 3 (.split 0 (.stop 0 65 66 0) (.stop 2496 2049 3266 101510)) (.stop 128 577 1666 33799)) (.stop 193 8774 14663 193)),
(.split 1 (.split 4 (.stop 256 705 13186 16131) (.stop 256 835 1284 33798)) (.stop 0 3841 61764 100037)),
(.split 0 (.stop 128 2497 834 5891) (.split 1 (.stop 704 129 16131 23492) (.stop 1856 577 1666 33796))),
(.split 4 (.stop 0 2049 1282 1027) (.stop 512 129 1154 33797)),
(.split 3 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 5 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0)),
(.split 8 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581))⟩
set_option maxHeartbeats 1200000 in
theorem ban317 : Removed atlas 257 3 3 := removed (C:=cv317) (by decide +kernel)
def cv318 : Cover := ⟨(.split 3 (.split 6 (.stop 1280 1537 8450 899) (.split 0 (.stop 36736 65601 2882 1844356) (.split 11 (.stop 47040 2049 4610 191302) (.stop 1409 324 17609 1409)))) (.stop 2560 513 44100 82373)),
(.split 14 (.stop 192 321 1090 192) (.split 4 (.stop 64 257 130 1349) (.stop 705 14662 26442 705))),
(.split 15 (.stop 0 2049 4098 451) (.stop 1664 14657 401794 1258501)),
(.split 0 (.stop 128 2497 834 5891) (.split 1 (.stop 704 129 16131 23492) (.stop 1856 577 1666 33796))),
(.split 4 (.stop 0 2049 1282 1027) (.stop 512 129 1154 33797)),
(.split 3 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 11 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 19 (.stop 0 8577 10690 4547) (.stop 576 1665 203076 30855))⟩
set_option maxHeartbeats 1200000 in
theorem ban318 : Removed atlas 258 1 3 := removed (C:=cv318) (by decide +kernel)
def cv319 : Cover := ⟨(.split 3 (.split 19 (.split 8 (.stop 4352 1601 1666 8771) (.split 0 (.stop 128 67 324 128) (.stop 896 7681 3907 344392))) (.stop 2496 8194 3331 1218758)) (.stop 2560 513 44100 82373)),
(.split 4 (.split 3 (.split 0 (.stop 0 65 66 0) (.stop 2496 2049 3266 101510)) (.stop 128 577 1666 33799)) (.stop 193 8774 14663 193)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 512 129 1154 33797)),
(.split 3 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 8 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612)),
(.split 0 (.stop 0 5313 3330 515) (.split 18 (.stop 2944 3009 148612 169221) (.stop 0 579 11717 0)))⟩
set_option maxHeartbeats 1200000 in
theorem ban319 : Removed atlas 259 0 3 := removed (C:=cv319) (by decide +kernel)
def cv320 : Cover := ⟨(.split 3 (.split 12 (.stop 704 1 194 1668) (.split 0 (.split 4 (.stop 0 65 68 0) (.stop 576 450 4 33801)) (.stop 128 897 5827 44101))) (.stop 2560 513 44100 82373)),
(.split 18 (.stop 192 2177 2562 11203) (.stop 14528 1025 741827 295813)),
(.split 1 (.split 4 (.stop 256 705 13186 16131) (.stop 256 835 1284 33798)) (.stop 0 3841 61764 100037)),
(.split 0 (.stop 128 2497 834 5891) (.split 1 (.stop 704 129 16131 23492) (.stop 1856 577 1666 33796))),
(.split 4 (.stop 0 2049 1282 1027) (.stop 512 129 1154 33797)),
(.split 3 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 8 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612)),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban320 : Removed atlas 259 2 3 := removed (C:=cv320) (by decide +kernel)
def cv321 : Cover := ⟨(.split 3 (.split 19 (.split 0 (.stop 128 65 322 128) (.split 5 (.stop 0 68 4421 0) (.stop 34496 8705 69123 1567624))) (.stop 2496 8194 3331 1218758)) (.stop 2560 513 44100 82373)),
(.split 4 (.split 9 (.stop 4288 961 93058 67331) (.stop 11584 19330 73219 135364)) (.stop 193 8774 14663 193)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 512 129 1154 33797)),
(.split 3 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 5 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187)),
(.split 0 (.stop 0 5313 3330 515) (.split 18 (.stop 2944 3009 148612 169221) (.stop 0 579 11717 0)))⟩
set_option maxHeartbeats 1200000 in
theorem ban321 : Removed atlas 260 0 3 := removed (C:=cv321) (by decide +kernel)
def cv322 : Cover := ⟨(.split 3 (.split 12 (.stop 704 1 194 1668) (.split 15 (.stop 6720 22273 66818 8003) (.stop 9536 449 763909 702086))) (.stop 2560 513 44100 82373)),
(.split 14 (.stop 64 321 326 64) (.split 3 (.stop 320 513 387 1476) (.stop 704 4737 19075 132423))),
(.split 1 (.split 4 (.stop 256 705 13186 16131) (.stop 256 835 1284 33798)) (.stop 0 3841 61764 100037)),
(.split 0 (.stop 128 2497 834 5891) (.split 1 (.stop 704 129 16131 23492) (.stop 1856 577 1666 33796))),
(.split 4 (.stop 0 2049 1282 1027) (.stop 512 129 1154 33797)),
(.split 3 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 5 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187)),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban322 : Removed atlas 260 2 3 := removed (C:=cv322) (by decide +kernel)
def cv323 : Cover := ⟨(.split 1 (.stop 0 513 771 1092) (.split 3 (.stop 1280 65 322 33796) (.split 11 (.stop 33792 193 3842 1540) (.split 18 (.stop 7936 5825 6086 507786) (.stop 2624 6017 169219 6855))))),
(.split 14 (.stop 192 321 1090 192) (.split 15 (.stop 192 3841 2818 23754) (.stop 576 7425 122114 529862))),
(.split 2 (.stop 128 449 2498 2051) (.stop 128 1409 41154 26436)),
(.split 23 (.stop 128 11393 1538 15875) (.split 3 (.stop 264896 2241 116738 7096452) (.split 4 (.stop 64 129 7301 8774) (.stop 64 1027 1476 33801)))),
(.split 0 (.stop 0 2945 1538 260) (.stop 1344 129 42627 52932)),
(.split 18 (.stop 0 257 3010 196) (.stop 896 1409 79426 70596)),
(.split 5 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0)),
(.split 1 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884))⟩
set_option maxHeartbeats 1200000 in
theorem ban323 : Removed atlas 262 1 3 := removed (C:=cv323) (by decide +kernel)
def cv324 : Cover := ⟨(.split 1 (.stop 0 513 771 1092) (.split 3 (.stop 1280 65 322 33796) (.split 7 (.stop 229568 20225 122370 2222661) (.split 24 (.split 20 (.stop 704 577 514 1283) (.split 11 (.split 19 (.stop 64 327 328 64) (.stop 512 13634 774212 22022)) (.stop 3136 12289 2 1482))) (.stop 5376 4738 31107 101513))))),
(.split 9 (.stop 192 1665 3074 4035) (.split 23 (.split 0 (.stop 473920 91457 38402 410117) (.stop 189696 469889 144194 7568968)) (.stop 128 2305 5123 101513))),
(.split 2 (.stop 128 449 2498 2051) (.stop 128 1409 41154 26436)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 0 (.stop 0 2945 1538 260) (.stop 1344 129 42627 52932)),
(.split 7 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 24 (.stop 0 8961 3970 516) (.stop 4480 8386 1073029 547526)),
(.split 1 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884))⟩
set_option maxHeartbeats 1200000 in
theorem ban324 : Removed atlas 263 0 3 := removed (C:=cv324) (by decide +kernel)
def cv325 : Cover := ⟨(.split 1 (.stop 0 513 771 1092) (.split 3 (.stop 1280 65 322 33796) (.split 11 (.stop 33792 193 3842 1540) (.split 18 (.stop 7936 5825 6086 507786) (.stop 2624 6017 169219 6855))))),
(.split 14 (.stop 192 321 1090 192) (.split 6 (.stop 2240 11265 258 3013) (.stop 320 1409 5827 45579))),
(.split 2 (.stop 128 449 2498 2051) (.stop 128 1409 41154 26436)),
(.split 6 (.split 2 (.stop 192 385 194 4741) (.stop 0 2883 5829 0)) (.stop 320 1409 17602 45571)),
(.split 0 (.stop 0 2945 1538 260) (.stop 1344 129 42627 52932)),
(.split 7 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 11 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 1 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884))⟩
set_option maxHeartbeats 1200000 in
theorem ban325 : Removed atlas 263 1 3 := removed (C:=cv325) (by decide +kernel)
def cv326 : Cover := ⟨(.split 1 (.stop 0 513 771 1092) (.split 3 (.stop 1280 65 322 33796) (.split 11 (.stop 33792 193 3842 1540) (.split 23 (.stop 7936 5825 6086 507786) (.stop 2624 6017 169219 6855))))),
(.split 14 (.stop 192 321 1090 192) (.split 18 (.stop 64 1025 194 1155) (.stop 0 4290 17224 0))),
(.split 2 (.stop 128 449 2498 2051) (.stop 128 1409 41154 26436)),
(.split 6 (.stop 0 321 1155 516) (.split 4 (.stop 2944 897 60547 31172) (.stop 4416 37635 58821 1340935))),
(.split 0 (.stop 0 2945 1538 260) (.stop 1344 129 42627 52932)),
(.split 23 (.stop 0 257 3010 196) (.stop 896 1409 79426 70596)),
(.split 5 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187)),
(.split 1 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884))⟩
set_option maxHeartbeats 1200000 in
theorem ban326 : Removed atlas 265 1 3 := removed (C:=cv326) (by decide +kernel)
def cv327 : Cover := ⟨(.split 1 (.stop 0 513 771 1092) (.split 3 (.stop 1280 65 322 33796) (.split 11 (.split 12 (.stop 0 65 329 0) (.stop 192 3201 3266 516)) (.stop 3008 641 133 9926)))),
(.split 14 (.stop 64 321 326 64) (.split 0 (.stop 512 577 4228 8201) (.stop 2304 7553 72069 322311))),
(.split 2 (.stop 128 449 2498 2051) (.stop 128 1409 41154 26436)),
(.split 6 (.stop 0 321 1155 516) (.split 4 (.stop 2944 897 60547 31172) (.stop 4416 37635 58821 1340935))),
(.split 0 (.stop 0 2945 1538 260) (.stop 1344 129 42627 52932)),
(.split 12 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 5 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187)),
(.split 1 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884))⟩
set_option maxHeartbeats 1200000 in
theorem ban327 : Removed atlas 265 2 3 := removed (C:=cv327) (by decide +kernel)
def cv328 : Cover := ⟨(.split 15 (.stop 0 1601 66 3331) (.split 12 (.stop 100032 1 3842 185414) (.stop 512 1 1093 1863))),
(.split 14 (.stop 192 321 1090 192) (.split 20 (.stop 320 513 2947 23749) (.stop 1344 129 42626 158923))),
(.split 5 (.split 3 (.stop 192 385 194 4741) (.stop 0 2883 5829 0)) (.stop 320 1409 17602 45571)),
(.split 3 (.stop 128 449 2498 2051) (.stop 128 1409 41154 26436)),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 0 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 1 (.stop 0 2945 1538 260) (.stop 1344 129 42627 52932)),
(.split 8 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581))⟩
set_option maxHeartbeats 1200000 in
theorem ban328 : Removed atlas 266 1 3 := removed (C:=cv328) (by decide +kernel)
def cv329 : Cover := ⟨(.split 0 (.stop 0 513 515 1348) (.split 2 (.stop 1280 65 322 33795) (.split 8 (.stop 229568 20225 122370 2222662) (.split 11 (.split 12 (.stop 0 65 331 0) (.stop 2816 41857 20868 17800)) (.stop 508928 15809 59651 62148))))),
(.split 14 (.stop 64 321 326 64) (.split 4 (.stop 704 1281 3138 5126) (.stop 3 1863 4297 3))),
(.split 5 (.split 3 (.stop 192 385 194 4741) (.stop 0 2883 5829 0)) (.stop 320 1409 17602 45571)),
(.split 3 (.stop 128 449 2498 2051) (.stop 128 1409 41154 26436)),
(.split 7 (.stop 0 2945 1282 132) (.split 0 (.stop 5568 3969 147460 61637) (.stop 896 46785 54403 323782))),
(.split 0 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 1 (.stop 0 2945 1538 260) (.stop 1344 129 42627 52932)),
(.split 8 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581))⟩
set_option maxHeartbeats 1200000 in
theorem ban329 : Removed atlas 266 2 3 := removed (C:=cv329) (by decide +kernel)
def cv330 : Cover := ⟨(.split 20 (.stop 0 1601 66 3331) (.split 12 (.stop 100032 1 3842 185414) (.stop 512 1 1093 1863))),
(.split 14 (.stop 192 321 1090 192) (.split 6 (.stop 2240 11265 258 3013) (.stop 320 1409 5827 45579))),
(.split 15 (.stop 0 2049 4098 451) (.stop 1664 14657 401794 1258501)),
(.split 3 (.stop 128 449 2498 2051) (.stop 128 1409 41154 26436)),
(.split 6 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0)),
(.split 0 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 1 (.stop 0 2945 1538 260) (.stop 1344 129 42627 52932)),
(.split 19 (.stop 0 8577 10690 4547) (.stop 576 1665 203076 30855))⟩
set_option maxHeartbeats 1200000 in
theorem ban330 : Removed atlas 267 1 3 := removed (C:=cv330) (by decide +kernel)
def cv331 : Cover := ⟨(.split 18 (.split 3 (.stop 3072 513 52226 8003) (.split 15 (.stop 22016 19265 35010 231044) (.split 20 (.stop 17856 3649 482056 922121) (.stop 34496 8705 69123 4702986)))) (.stop 9536 3265 189826 1020035)),
(.split 4 (.stop 192 3073 1666 4036) (.split 19 (.stop 135360 58113 15490 239171) (.stop 3840 14977 4418 1218762))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 6 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0)),
(.split 7 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 0 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0)),
(.split 3 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581))⟩
set_option maxHeartbeats 1200000 in
theorem ban331 : Removed atlas 270 0 3 := removed (C:=cv331) (by decide +kernel)
def cv332 : Cover := ⟨(.split 11 (.split 1 (.stop 0 449 1987 645) (.split 20 (.stop 1664 577 80901 35271) (.split 0 (.stop 4160 257 1282 67653) (.stop 896 451 1092 896)))) (.stop 512 1 1858 1092)),
(.split 14 (.stop 64 321 326 64) (.split 4 (.stop 3008 6273 3907 38534) (.stop 2816 10562 147143 334092))),
(.split 0 (.split 4 (.stop 1024 1281 19074 1411) (.stop 2944 129 1474 135368)) (.stop 320 1409 17602 45571)),
(.split 15 (.stop 128 1921 5634 10499) (.stop 128 833 70594 13187)),
(.split 6 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0)),
(.split 7 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 0 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0)),
(.split 3 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581))⟩
set_option maxHeartbeats 1200000 in
theorem ban332 : Removed atlas 270 2 3 := removed (C:=cv332) (by decide +kernel)
def cv333 : Cover := ⟨(.split 6 (.stop 0 705 386 1284) (.split 12 (.split 19 (.split 3 (.stop 512 1 2242 16837) (.stop 40064 159873 232514 15261640)) (.stop 192 1025 1155 67652)) (.stop 8576 2113 514 26055))),
(.split 14 (.stop 192 321 1090 192) (.split 20 (.stop 320 513 2947 23749) (.stop 1344 129 42626 158923))),
(.split 0 (.split 4 (.stop 1024 1281 19074 1411) (.stop 2944 129 1474 135368)) (.stop 320 1409 17602 45571)),
(.split 23 (.stop 128 11393 1538 15875) (.split 6 (.stop 158912 1089 66434 3281028) (.stop 512 2561 67652 97093))),
(.split 6 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187)),
(.split 2 (.stop 0 2561 1154 260) (.split 24 (.stop 576 3841 113284 176581) (.stop 898 4292 67655 898))),
(.split 0 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0)),
(.split 3 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581))⟩
set_option maxHeartbeats 1200000 in
theorem ban333 : Removed atlas 271 1 3 := removed (C:=cv333) (by decide +kernel)
def cv334 : Cover := ⟨(.split 6 (.stop 0 705 386 1284) (.split 12 (.split 19 (.split 8 (.stop 1664 65 13186 30853) (.stop 128 6273 7106 609352)) (.stop 192 1025 1155 67652)) (.stop 8576 2113 514 26055))),
(.split 14 (.stop 192 321 1090 192) (.split 1 (.stop 2240 11265 258 3013) (.stop 320 1409 5827 45579))),
(.split 20 (.stop 0 2049 4098 451) (.stop 1664 14657 401794 1258501)),
(.split 1 (.split 4 (.stop 1024 1281 19074 1411) (.stop 128 2945 1475 135368)) (.stop 320 1409 17602 45571)),
(.split 1 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0)),
(.split 2 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 8 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612)),
(.split 24 (.stop 0 8577 10690 4547) (.stop 576 1665 203076 30855))⟩
set_option maxHeartbeats 1200000 in
theorem ban334 : Removed atlas 273 1 3 := removed (C:=cv334) (by decide +kernel)
def cv335 : Cover := ⟨(.split 1 (.stop 0 705 386 1284) (.split 5 (.stop 226624 10881 96898 3203011) (.split 11 (.stop 4103872 223361 5186 322307) (.split 19 (.stop 64 323 324 64) (.split 6 (.stop 10880 1 24966 304654) (.split 0 (.stop 203072 29889 36996 30214) (.stop 33216 2945 62914 14981))))))),
(.split 14 (.stop 192 321 1090 192) (.split 18 (.stop 64 1025 194 1155) (.stop 0 4290 17224 0))),
(.split 0 (.stop 0 321 1155 516) (.split 5 (.stop 67648 11137 61826 724164) (.stop 512 2561 67652 97093))),
(.split 6 (.stop 0 321 1155 516) (.split 1 (.stop 67648 11137 61826 724164) (.stop 512 2561 67652 97093))),
(.split 1 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187)),
(.split 12 (.stop 0 257 130 4) (.split 1 (.stop 64 1665 10628 5829) (.stop 0 1858 4293 0))),
(.split 3 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612)),
(.split 18 (.stop 0 5441 3330 1796) (.stop 512 2561 203075 291396))⟩
set_option maxHeartbeats 1200000 in
theorem ban335 : Removed atlas 275 1 3 := removed (C:=cv335) (by decide +kernel)
def cv336 : Cover := ⟨(.split 4 (.stop 0 257 899 1028) (.split 2 (.split 7 (.stop 80896 32385 3138 1307078) (.split 20 (.stop 52736 72065 55813 3937545) (.split 5 (.stop 781376 8193 451459 139593) (.stop 11456 91329 33795 20100)))) (.stop 2048 129 580 67654))),
(.split 0 (.stop 192 385 5634 2755) (.split 33 (.stop 5824 34561 194 27907) (.split 1 (.stop 219264 9537 45826 12163079) (.stop 14765696 5246721 89218 1643011)))),
(.split 3 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 20 (.stop 0 5121 7682 2563) (.stop 2816 18305 927298 785988)),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 898 5251 135366)),
(.split 15 (.stop 0 5761 4738 4099) (.stop 18560 4417 1152515 1148101)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 898 5251 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban336 : Removed atlas 7 0 0 := removed (C:=cv336) (by decide +kernel)
def cv337 : Cover := ⟨(.split 4 (.stop 0 257 707 1220) (.split 12 (.stop 67648 1281 1218 4995) (.split 20 (.split 11 (.stop 512 1 66 2824) (.stop 128 1 68 1097)) (.stop 128 21505 638787 1828169)))),
(.split 14 (.stop 64 321 326 64) (.split 35 (.stop 192 5057 3203 8068) (.stop 57152 833 1355651 13791111))),
(.split 18 (.stop 0 4737 3458 195) (.split 0 (.split 3 (.stop 896 6017 1026 33797) (.stop 1 450 67 1)) (.stop 20480 6657 1987 609351))),
(.split 2 (.stop 0 257 770 963) (.stop 256 1921 49986 14660)),
(.split 27 (.stop 0 513 834 195) (.stop 704 257 10306 516)),
(.split 4 (.stop 0 2241 2434 259) (.stop 1216 3970 2179 135366)),
(.split 11 (.stop 0 257 130 4) (.split 7 (.stop 64 1665 10628 5829) (.stop 0 1858 4293 0))),
(.split 4 (.stop 0 3009 2818 259) (.stop 1216 3970 2179 135366))⟩
set_option maxHeartbeats 1200000 in
theorem ban337 : Removed atlas 30 2 0 := removed (C:=cv337) (by decide +kernel)
def cv338 : Cover := ⟨(.split 4 (.stop 0 705 1218 259) (.split 1 (.split 6 (.stop 66176 22529 3138 1254089) (.split 23 (.stop 27776 69121 18564 4178954) (.split 8 (.stop 781376 8193 451459 139590) (.stop 11456 91329 33795 20100)))) (.stop 2048 129 579 67657))),
(.split 2 (.stop 192 2049 2178 3012) (.split 3 (.stop 1856 577 514 33797) (.split 30 (.stop 135360 776833 20418 3587) (.stop 89216 1643009 5246723 14765700)))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 0 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 4 (.stop 0 2241 2434 259) (.stop 3968 2177 1218 135366)),
(.split 15 (.stop 0 3329 6082 1731) (.stop 512 1537 132418 35269)),
(.split 4 (.stop 0 3009 2818 259) (.stop 3968 2177 1218 135366)),
(.split 20 (.stop 0 9857 4674 452) (.stop 0 11715 14660 0))⟩
set_option maxHeartbeats 1200000 in
theorem ban338 : Removed atlas 65 0 0 := removed (C:=cv338) (by decide +kernel)
def cv339 : Cover := ⟨(.split 4 (.stop 0 897 1026 259) (.split 11 (.stop 67648 1217 3714 2564) (.split 18 (.split 12 (.stop 512 1 66 2827) (.stop 128 1 68 1100)) (.stop 128 21505 638787 1828170)))),
(.split 14 (.stop 192 321 1090 192) (.split 33 (.stop 192 2945 8322 5059) (.stop 57152 833 1355652 13791112))),
(.split 1 (.stop 0 769 258 964) (.stop 128 833 19075 4356)),
(.split 20 (.stop 128 10753 14082 707) (.split 0 (.stop 9536 2433 1154 406214) (.split 3 (.stop 192 66 67 192) (.stop 6784 2177 1986 203080)))),
(.split 4 (.stop 0 3009 2818 259) (.stop 896 5249 1218 135366)),
(.split 12 (.stop 0 257 130 4) (.split 6 (.stop 64 1665 10628 5829) (.stop 0 1858 4293 0))),
(.split 4 (.stop 0 2241 2434 259) (.stop 896 5249 1218 135366)),
(.split 26 (.stop 0 513 834 195) (.stop 704 257 10306 516))⟩
set_option maxHeartbeats 1200000 in
theorem ban339 : Removed atlas 84 1 0 := removed (C:=cv339) (by decide +kernel)
def cv340 : Cover := ⟨(.split 34 (.split 1 (.split 5 (.stop 75008 56961 3522 1108355) (.split 2 (.stop 512 1091 68 512) (.stop 192640 23169 141250 8322631))) (.stop 1792 5121 88259 126533)) (.stop 2944 8321 5058 3656391)),
(.split 14 (.stop 192 321 1090 192) (.split 1 (.stop 2240 17793 2178 58314) (.stop 21824 9857 11714 522502))),
(.split 27 (.stop 0 129 386 195) (.stop 896 1 10306 5700)),
(.split 0 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 3 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 3 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 1 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 1 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284))⟩
set_option maxHeartbeats 1200000 in
theorem ban340 : Removed atlas 121 1 0 := removed (C:=cv340) (by decide +kernel)
def cv341 : Cover := ⟨(.split 1 (.split 39 (.split 2 (.stop 57152 14657 4738 3501830) (.stop 135808 40065 23490 7333445)) (.stop 6144 780673 101954 10969284)) (.stop 1792 5121 88258 126532)),
(.split 14 (.stop 192 321 1090 192) (.split 1 (.stop 2240 17793 2178 58314) (.stop 21824 9857 11714 522502))),
(.split 5 (.stop 0 321 1155 516) (.split 2 (.stop 344384 24705 138498 3211843) (.split 35 (.stop 39680 358017 105410 4785414) (.stop 504704 27265 5484611 43903815)))),
(.split 0 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 3 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 3 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 1 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 1 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284))⟩
set_option maxHeartbeats 1200000 in
theorem ban341 : Removed atlas 121 1 2 := removed (C:=cv341) (by decide +kernel)
def cv342 : Cover := ⟨(.split 1 (.split 3 (.stop 64 1 2883 1413) (.split 11 (.split 24 (.stop 49984 2128449 258562 2051) (.stop 192 5377 2 609354)) (.stop 26432 19073 898 7428))) (.stop 1792 5121 88258 126532)),
(.split 23 (.stop 192 2177 2562 11203) (.stop 14528 1025 741827 295813)),
(.split 5 (.stop 0 321 1155 516) (.split 27 (.stop 67648 2305 17666 588740) (.stop 512 1025 12612 3397))),
(.split 0 (.stop 128 4481 1922 899) (.stop 4736 193 77955 88260)),
(.split 3 (.stop 0 897 2114 963) (.stop 2944 897 167746 41155)),
(.split 3 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 1 (.stop 0 1857 1026 516) (.stop 512 2561 97091 67652)),
(.split 1 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284))⟩
set_option maxHeartbeats 1200000 in
theorem ban342 : Removed atlas 121 2 2 := removed (C:=cv342) (by decide +kernel)
def cv343 : Cover := ⟨(.split 2 (.split 8 (.stop 192 129 770 1475) (.split 1 (.stop 36736 65601 2882 1844358) (.split 30 (.stop 0 1730 67654 0) (.stop 33152 36097 491843 23766857)))) (.stop 2560 513 44098 82371)),
(.split 4 (.split 2 (.split 1 (.stop 0 65 66 0) (.stop 2496 2049 3266 101508)) (.stop 128 577 1666 33800)) (.stop 192 8772 14661 192)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 2 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 128 513 1155 33797)),
(.split 20 (.stop 0 14209 9346 259) (.stop 128 14401 1099523 1625028)),
(.split 30 (.stop 0 16065 12290 11395) (.stop 4352 19969 3682883 3735877))⟩
set_option maxHeartbeats 1200000 in
theorem ban343 : Removed atlas 143 0 0 := removed (C:=cv343) (by decide +kernel)
def cv344 : Cover := ⟨(.split 2 (.split 8 (.stop 192 129 770 1475) (.split 1 (.stop 36736 65601 2882 1844358) (.split 39 (.stop 91200 312705 168322 18803270) (.stop 10944 297346 149635 3656389)))) (.stop 2560 513 44098 82371)),
(.split 29 (.stop 192 897 514 709) (.split 2 (.stop 20672 9665 9091 26756) (.stop 128 769 13191 16139))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 2 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 128 513 1155 33797)),
(.split 20 (.stop 0 14209 9346 259) (.stop 128 14401 1099523 1625028)),
(.split 1 (.stop 0 4993 3010 195) (.split 39 (.stop 8896 32769 1194180 1362565) (.stop 10944 297346 149635 3656389)))⟩
set_option maxHeartbeats 1200000 in
theorem ban344 : Removed atlas 143 0 2 := removed (C:=cv344) (by decide +kernel)
def cv345 : Cover := ⟨(.split 3 (.stop 0 705 514 1156) (.split 11 (.split 27 (.stop 8832 24001 322 124933) (.split 2 (.stop 5120 12609 2754 82691) (.stop 62336 833 135362 18821))) (.stop 512 1 1860 1094))),
(.split 14 (.stop 64 321 326 64) (.split 7 (.stop 448 1 2884 1542) (.stop 1856 16129 52930 272266))),
(.split 2 (.stop 0 321 1667 4) (.split 7 (.stop 57344 15873 25154 493060) (.stop 320 1409 45572 17605))),
(.split 18 (.stop 128 12929 5762 1475) (.stop 1664 14657 401795 1258500)),
(.split 19 (.stop 0 8577 10690 4547) (.stop 576 3586 203076 163335)),
(.split 3 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187)),
(.split 6 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 1 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612))⟩
set_option maxHeartbeats 1200000 in
theorem ban345 : Removed atlas 157 2 0 := removed (C:=cv345) (by decide +kernel)
def cv346 : Cover := ⟨(.split 3 (.stop 0 705 514 1156) (.split 18 (.stop 832 513 1026 31683) (.split 23 (.stop 2944 833 1090 74245) (.split 2 (.stop 2291264 116481 443522 67652) (.split 0 (.stop 192 321 71 192) (.stop 11904 96257 12418 33798)))))),
(.split 29 (.stop 192 897 514 709) (.split 4 (.stop 2240 1281 1218 32778) (.stop 8960 4225 4482 33799))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 5 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 3 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187)),
(.split 20 (.stop 0 5761 4738 4099) (.stop 18560 4417 1152515 1148101)),
(.split 1 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612))⟩
set_option maxHeartbeats 1200000 in
theorem ban346 : Removed atlas 158 0 2 := removed (C:=cv346) (by decide +kernel)
def cv347 : Cover := ⟨(.split 3 (.stop 0 705 514 1156) (.split 11 (.split 2 (.stop 11648 39681 1346 226628) (.split 24 (.stop 64 322 324 64) (.split 5 (.stop 406208 60097 41602 127237) (.split 38 (.stop 250560 159105 845637 1558023) (.stop 8192 98945 328835 914056))))) (.stop 512 1 1860 1094))),
(.split 14 (.stop 64 321 326 64) (.split 15 (.stop 192 129 1282 3140) (.stop 8000 14977 794823 472458))),
(.split 2 (.stop 0 321 1667 4) (.split 35 (.stop 8960 6657 1770691 1843972) (.stop 323456 155329 4769219 69697668))),
(.split 8 (.split 4 (.stop 192 3585 25795 64260) (.stop 768 1025 5828 94151)) (.stop 320 1409 45570 17603)),
(.split 5 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 3 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187)),
(.split 27 (.stop 0 449 898 387) (.stop 128 769 10306 1092)),
(.split 1 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612))⟩
set_option maxHeartbeats 1200000 in
theorem ban347 : Removed atlas 158 2 1 := removed (C:=cv347) (by decide +kernel)
def cv348 : Cover := ⟨(.split 3 (.stop 0 705 514 1156) (.split 39 (.split 1 (.split 2 (.stop 2944 321 130 67655) (.stop 0 450 324 0)) (.stop 128 769 66 68)) (.stop 0 1281 1477 406214))),
(.split 29 (.stop 192 129 514 1478) (.split 35 (.stop 192 3841 2818 71365) (.stop 256 1473 67650 596106))),
(.split 5 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 34 (.stop 0 12033 20482 16259) (.stop 12928 44417 8898 10969287)),
(.split 3 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187)),
(.split 8 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 1 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612))⟩
set_option maxHeartbeats 1200000 in
theorem ban348 : Removed atlas 160 0 1 := removed (C:=cv348) (by decide +kernel)
def cv349 : Cover := ⟨(.split 2 (.stop 0 513 706 1155) (.split 26 (.split 27 (.stop 14464 6593 322 122245) (.split 0 (.stop 284480 13185 625538 407748) (.stop 513 2883 52935 513))) (.stop 6464 1 1666 78279))),
(.split 29 (.stop 192 897 514 709) (.split 0 (.stop 1472 1 2884 4746) (.stop 16128 1857 17602 272265))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 5 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 0 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612)),
(.split 34 (.stop 0 32001 32194 7619) (.stop 576 3586 609348 490118)),
(.split 2 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187))⟩
set_option maxHeartbeats 1200000 in
theorem ban349 : Removed atlas 172 0 2 := removed (C:=cv349) (by decide +kernel)
def cv350 : Cover := ⟨(.split 39 (.split 30 (.split 7 (.stop 235072 13185 29506 7243652) (.split 3 (.stop 2090304 132609 1166594 102595) (.stop 65024 7425 11459 12357))) (.stop 896 5761 8770 2835014)) (.stop 1920 1537 10562 3656388)),
(.split 14 (.stop 64 321 326 64) (.split 18 (.stop 192 257 4162 5126) (.stop 256 1473 67653 198663))),
(.split 35 (.stop 0 5505 10754 6915) (.split 2 (.split 15 (.stop 73408 39681 47106 6593028) (.stop 719744 62529 2742274 61700)) (.stop 512 2561 97092 67653))),
(.split 6 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 7 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 0 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612)),
(.split 15 (.stop 0 257 3010 196) (.stop 896 1409 79426 70596)),
(.split 2 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187))⟩
set_option maxHeartbeats 1200000 in
theorem ban350 : Removed atlas 173 2 0 := removed (C:=cv350) (by decide +kernel)
def cv351 : Cover := ⟨(.split 2 (.stop 0 513 706 1155) (.split 19 (.split 3 (.stop 1152 769 1090 33799) (.stop 128 450 1091 128)) (.stop 192 5377 2 609351))),
(.split 18 (.stop 192 2561 8578 4804) (.stop 14528 1025 295810 741828)),
(.split 5 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 3 (.stop 0 321 1667 4) (.split 26 (.stop 67648 2305 17666 588739) (.stop 512 1025 3396 12613))),
(.split 6 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 0 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612)),
(.split 8 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 2 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187))⟩
set_option maxHeartbeats 1200000 in
theorem ban351 : Removed atlas 175 1 1 := removed (C:=cv351) (by decide +kernel)
def cv352 : Cover := ⟨(.split 39 (.split 2 (.stop 1664 1 25283 39108) (.split 34 (.split 0 (.stop 22400 1153 10306 304648) (.stop 512 18945 7106 1828167)) (.stop 8704 84226 570180 67654))) (.stop 5056 3202 8067 3656388)),
(.split 14 (.stop 64 321 326 64) (.split 6 (.stop 3392 2177 25604 74057) (.stop 768 129 4356 16135))),
(.split 5 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 26 (.stop 128 1537 258 707) (.stop 320 1 2819 1668)),
(.split 6 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 0 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612)),
(.split 8 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 2 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187))⟩
set_option maxHeartbeats 1200000 in
theorem ban352 : Removed atlas 175 2 0 := removed (C:=cv352) (by decide +kernel)
def cv353 : Cover := ⟨(.split 2 (.stop 0 513 706 1155) (.split 6 (.split 34 (.split 7 (.stop 57152 14657 4738 3501829) (.stop 394368 268417 83778 637636)) (.stop 101952 678658 108163 10969284)) (.stop 2432 113857 63235 2927751))),
(.split 14 (.stop 64 321 326 64) (.split 6 (.stop 3392 2177 25604 74057) (.stop 768 129 4356 16135))),
(.split 5 (.stop 0 705 1346 259) (.stop 4736 193 77954 88261)),
(.split 3 (.stop 0 321 1667 4) (.split 7 (.stop 344384 24705 138498 3211844) (.split 33 (.stop 39680 358017 105410 4785413) (.stop 504704 27265 5484611 43903814)))),
(.split 6 (.stop 0 3841 1858 195) (.stop 896 4801 176579 113284)),
(.split 0 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612)),
(.split 8 (.stop 0 1217 2434 1283) (.stop 8832 897 44099 214853)),
(.split 2 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187))⟩
set_option maxHeartbeats 1200000 in
theorem ban353 : Removed atlas 175 2 1 := removed (C:=cv353) (by decide +kernel)
def cv354 : Cover := ⟨(.split 2 (.stop 0 513 706 1155) (.split 5 (.stop 226624 86913 54658 3980230) (.split 7 (.stop 1280 65 322 33797) (.split 18 (.stop 320 129 770 68) (.split 3 (.stop 203072 41985 13826 173510) (.stop 103168 2689 33794 123016)))))),
(.split 34 (.split 9 (.stop 40640 1729 891778 661763) (.split 33 (.stop 831296 1113345 8453892 1684293) (.stop 72512 501377 2066628 73062666))) (.stop 3840 14977 4418 3656393)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 8 (.stop 128 449 2498 2051) (.stop 128 1409 41154 26436)),
(.split 18 (.stop 0 6145 5762 1156) (.stop 256 65 10243 29380)),
(.split 0 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612)),
(.split 6 (.stop 0 2945 1538 260) (.stop 1344 129 42627 52932)),
(.split 2 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187))⟩
set_option maxHeartbeats 1200000 in
theorem ban354 : Removed atlas 180 0 0 := removed (C:=cv354) (by decide +kernel)
def cv355 : Cover := ⟨(.split 2 (.stop 0 513 706 1155) (.split 5 (.stop 226624 86913 54658 3980230) (.split 12 (.stop 2873280 11521 153666 207491) (.split 7 (.stop 5120 5825 964 116231) (.split 3 (.stop 22976 129 50564 646986) (.stop 47168 24129 101507 687365)))))),
(.split 14 (.stop 64 321 326 64) (.split 9 (.stop 704 1281 3138 5126) (.stop 3 1863 4297 3))),
(.split 4 (.stop 0 1153 1538 515) (.split 30 (.stop 100032 14593 514947 25403720) (.stop 32960 971713 6682114 2843651))),
(.split 8 (.stop 128 449 2498 2051) (.stop 128 1409 41154 26436)),
(.split 27 (.stop 0 513 834 195) (.stop 704 257 10306 516)),
(.split 0 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612)),
(.split 6 (.stop 0 2945 1538 260) (.stop 1344 129 42627 52932)),
(.split 2 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187))⟩
set_option maxHeartbeats 1200000 in
theorem ban355 : Removed atlas 180 2 0 := removed (C:=cv355) (by decide +kernel)
def cv356 : Cover := ⟨(.split 2 (.stop 0 513 706 1155) (.split 26 (.stop 138304 22401 2178 621123) (.split 0 (.stop 9152 3969 18818 180808) (.split 3 (.stop 7104 1 2050 203080) (.split 6 (.stop 101504 54401 46914 49027) (.stop 1228544 148545 1218754 3964039)))))),
(.split 29 (.stop 192 129 514 1478) (.split 38 (.stop 64 1025 194 1155) (.stop 0 4290 51786 0))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 7 (.stop 0 2945 1282 132) (.split 18 (.stop 111808 209025 40514 7708804) (.stop 45440 5441 135363 3964038))),
(.split 0 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612)),
(.split 5 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0)),
(.split 2 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187))⟩
set_option maxHeartbeats 1200000 in
theorem ban356 : Removed atlas 181 0 1 := removed (C:=cv356) (by decide +kernel)
def cv357 : Cover := ⟨(.split 6 (.stop 0 705 386 1284) (.split 27 (.stop 138304 22401 2178 621126) (.split 8 (.stop 9152 3969 18818 180805) (.split 0 (.split 2 (.stop 110336 108865 7170 116999) (.stop 1664 4546 2886 1664)) (.stop 896 3073 3907 79434))))),
(.split 29 (.stop 192 897 514 709) (.split 35 (.stop 64 193 898 1284) (.stop 0 4293 51787 0))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 0 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 3 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0)),
(.split 8 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612)),
(.split 0 (.stop 0 129 1026 516) (.split 20 (.stop 45568 165697 24258 3387011) (.stop 45440 5441 135363 3964038)))⟩
set_option maxHeartbeats 1200000 in
theorem ban357 : Removed atlas 208 0 2 := removed (C:=cv357) (by decide +kernel)
def cv358 : Cover := ⟨(.split 1 (.stop 0 577 66 1540) (.split 20 (.stop 6208 2817 13058 67651) (.split 3 (.stop 18496 513 9731 169221) (.split 30 (.stop 135360 212289 809218 339843) (.stop 128 30337 52931 9935945))))),
(.split 34 (.split 4 (.stop 320 65 2434 20103) (.split 33 (.stop 561344 6751233 1113346 1500101) (.stop 501056 1534081 6200002 342262023))) (.stop 3840 14977 4418 3656392)),
(.split 0 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 6 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187)),
(.split 1 (.stop 0 897 1986 707) (.stop 512 1537 44098 11716)),
(.split 3 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 20 (.stop 0 6145 5762 1156) (.stop 256 65 10243 29380))⟩
set_option maxHeartbeats 1200000 in
theorem ban358 : Removed atlas 229 0 0 := removed (C:=cv358) (by decide +kernel)
def cv359 : Cover := ⟨(.split 1 (.stop 0 577 66 1540) (.split 3 (.stop 6208 2817 514 67651) (.split 6 (.stop 203072 120705 32130 31684) (.split 11 (.stop 4168640 315585 11522 222212) (.split 5 (.stop 3008 129 6786 86347) (.stop 47168 24129 687363 101513)))))),
(.split 14 (.stop 192 321 1090 192) (.split 4 (.stop 704 2817 3842 23754) (.stop 0 1860 4298 0))),
(.split 0 (.stop 128 2497 450 2052) (.stop 320 1409 27907 17604)),
(.split 9 (.stop 0 1729 962 515) (.split 30 (.stop 88256 14593 433666 21502919) (.stop 32960 971713 2843652 6682117))),
(.split 6 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187)),
(.split 1 (.stop 0 897 1986 707) (.stop 512 1537 44098 11716)),
(.split 3 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 26 (.stop 0 513 834 195) (.stop 704 257 10306 516))⟩
set_option maxHeartbeats 1200000 in
theorem ban359 : Removed atlas 229 1 0 := removed (C:=cv359) (by decide +kernel)
def cv360 : Cover := ⟨(.split 2 (.split 5 (.stop 1280 1537 898 8451) (.split 1 (.stop 110336 36545 8770 1844356) (.split 35 (.stop 200192 561025 66180 31253447) (.stop 4736 641 17219 26436)))) (.stop 2560 513 82372 44101)),
(.split 4 (.split 2 (.split 1 (.stop 0 65 66 0) (.stop 2496 2049 3266 101511)) (.stop 128 577 1666 33799)) (.stop 192 14662 8775 192)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 35 (.stop 0 16641 23298 6915) (.stop 57728 11009 11631682 5590597)),
(.split 18 (.stop 0 14209 9346 259) (.stop 128 14401 1099523 1625028)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 128 513 1155 33797)),
(.split 2 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259))⟩
set_option maxHeartbeats 1200000 in
theorem ban360 : Removed atlas 251 0 0 := removed (C:=cv360) (by decide +kernel)
def cv361 : Cover := ⟨(.split 2 (.split 5 (.stop 1280 1537 898 8451) (.split 1 (.stop 110336 36545 8770 1844356) (.split 34 (.stop 91200 312705 168322 18803273) (.stop 138624 308353 10946 3656389)))) (.stop 2560 513 82372 44101)),
(.split 29 (.stop 192 129 514 1478) (.split 2 (.stop 20672 17025 18818 9667) (.stop 192 1537 44102 19079))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 1 (.stop 0 4993 3010 195) (.split 34 (.stop 8896 32769 1194180 1362565) (.stop 138624 308353 10946 3656389))),
(.split 18 (.stop 0 14209 9346 259) (.stop 128 14401 1099523 1625028)),
(.split 4 (.stop 0 2049 1282 1027) (.stop 128 513 1155 33797)),
(.split 2 (.stop 0 3073 1858 963) (.stop 2560 513 49986 88259))⟩
set_option maxHeartbeats 1200000 in
theorem ban361 : Removed atlas 251 0 1 := removed (C:=cv361) (by decide +kernel)
def cv362 : Cover := ⟨(.split 34 (.split 38 (.split 1 (.stop 235072 13185 29506 7243653) (.split 5 (.stop 2090304 132609 1166594 102595) (.stop 65024 7425 11459 12357))) (.stop 896 5761 8770 2835011)) (.stop 1536 8961 3523 3656391)),
(.split 14 (.stop 192 321 1090 192) (.split 20 (.stop 192 3841 2818 23754) (.stop 576 7425 122114 529862))),
(.split 2 (.stop 128 449 2498 2051) (.stop 128 1409 41154 26436)),
(.split 33 (.stop 128 39361 9666 20867) (.split 4 (.stop 86336 4737 6402 609348) (.split 23 (.stop 29760 1665 14021 1726600) (.stop 1856 577 5125 101513)))),
(.split 0 (.stop 0 2945 1538 260) (.stop 1344 129 42627 52932)),
(.split 23 (.stop 0 257 3010 196) (.stop 896 1409 79426 70596)),
(.split 8 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612)),
(.split 1 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884))⟩
set_option maxHeartbeats 1200000 in
theorem ban362 : Removed atlas 264 1 0 := removed (C:=cv362) (by decide +kernel)
def cv363 : Cover := ⟨(.split 0 (.stop 0 513 515 1348) (.split 2 (.stop 1280 65 322 33795) (.split 7 (.stop 7296 65 4546 27911) (.split 30 (.stop 896 1025 1414 164809) (.stop 49664 228097 2497859 2234439))))),
(.split 29 (.stop 192 897 514 709) (.split 33 (.stop 576 3329 1858 46598) (.stop 256 1473 67653 596107))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 3 (.stop 128 449 2498 2051) (.stop 128 1409 41154 26436)),
(.split 7 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612)),
(.split 0 (.stop 0 2561 2818 515) (.stop 128 769 26434 2884)),
(.split 1 (.stop 0 2945 1538 260) (.stop 1344 129 42627 52932)),
(.split 34 (.stop 0 5121 8194 12419) (.stop 640 3778 3497412 2556805))⟩
set_option maxHeartbeats 1200000 in
theorem ban363 : Removed atlas 269 0 2 := removed (C:=cv363) (by decide +kernel)
def cv364 : Cover := ⟨(.split 6 (.stop 0 705 386 1284) (.split 27 (.split 26 (.stop 14464 6593 322 122246) (.split 7 (.stop 94784 13185 625538 218052) (.stop 513 2883 52938 513))) (.stop 6464 1 1666 78276))),
(.split 29 (.stop 192 129 514 1478) (.split 7 (.stop 20672 47745 1922 516037) (.stop 51456 5313 52930 1022983))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 6 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187)),
(.split 33 (.stop 0 9665 10114 12291) (.stop 32000 100865 16453955 20640325)),
(.split 0 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0)),
(.split 3 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581))⟩
set_option maxHeartbeats 1200000 in
theorem ban364 : Removed atlas 271 0 1 := removed (C:=cv364) (by decide +kernel)
def cv365 : Cover := ⟨(.split 5 (.stop 0 385 706 1283) (.split 20 (.stop 226624 34561 418050 2190276) (.split 15 (.stop 179520 105601 15490 10253894) (.split 6 (.stop 2291264 116481 443522 67652) (.split 3 (.stop 67648 41985 13826 57799) (.stop 2688 103169 101506 40966)))))),
(.split 29 (.stop 192 129 514 1478) (.split 9 (.stop 1088 1281 1923 34505) (.stop 4224 193 13251 33796))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 7 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612)),
(.split 15 (.stop 0 3329 6082 1731) (.stop 512 1537 132418 35269)),
(.split 0 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0)),
(.split 3 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581))⟩
set_option maxHeartbeats 1200000 in
theorem ban365 : Removed atlas 272 0 1 := removed (C:=cv365) (by decide +kernel)
def cv366 : Cover := ⟨(.split 5 (.stop 0 385 706 1283) (.split 12 (.split 3 (.stop 94144 644673 73730 7683) (.split 6 (.stop 12800 1345 30851 201289) (.split 19 (.stop 64 322 326 64) (.split 33 (.stop 135360 52993 377730 703813) (.stop 8192 98945 914054 328841))))) (.stop 512 1 1093 1863))),
(.split 14 (.stop 192 321 1090 192) (.split 18 (.stop 64 1025 194 1155) (.stop 0 4290 17224 0))),
(.split 0 (.split 4 (.stop 1024 1281 19074 1411) (.stop 2944 129 1474 135368)) (.stop 320 1409 17602 45571)),
(.split 6 (.stop 0 321 1155 516) (.split 30 (.stop 8960 6657 1843971 1770692) (.stop 323456 155329 4769219 69697669))),
(.split 7 (.stop 0 1089 1282 644) (.stop 4352 9473 167747 332612)),
(.split 26 (.stop 0 449 898 387) (.stop 128 769 10306 1092)),
(.split 0 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0)),
(.split 3 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581))⟩
set_option maxHeartbeats 1200000 in
theorem ban366 : Removed atlas 272 1 2 := removed (C:=cv366) (by decide +kernel)
def cv367 : Cover := ⟨(.split 5 (.stop 0 385 706 1283) (.split 12 (.split 26 (.stop 8832 24001 322 124934) (.split 2 (.stop 47744 57665 688003 39876) (.stop 1664 81537 347330 727108))) (.stop 512 1 1093 1863))),
(.split 14 (.stop 192 321 1090 192) (.split 1 (.stop 2240 11265 258 3013) (.stop 320 1409 5827 45579))),
(.split 20 (.stop 0 2049 4098 451) (.stop 1664 14657 401794 1258501)),
(.split 1 (.split 4 (.stop 1024 1281 19074 1411) (.stop 128 2945 1475 135368)) (.stop 320 1409 17602 45571)),
(.split 1 (.stop 0 193 1282 1539) (.stop 0 14658 8771 0)),
(.split 2 (.stop 0 2817 3074 1923) (.stop 576 7425 122115 176581)),
(.split 5 (.stop 0 1793 2818 1283) (.stop 1536 193 76482 13187)),
(.split 18 (.stop 0 5441 3330 1796) (.stop 512 2561 203075 291396))⟩
set_option maxHeartbeats 1200000 in
theorem ban367 : Removed atlas 274 1 0 := removed (C:=cv367) (by decide +kernel)
def rules : List (ℕ × ℕ × ℕ) := [(0,1,3),(0,2,3),(1,1,3),(1,2,3),(2,0,3),(2,1,3),(3,2,3),(4,3,3),(5,2,3),(6,0,3),(6,2,3),(9,0,3),(9,1,3),(9,2,3),(10,2,3),(11,2,3),(12,1,3),(12,2,3),(13,0,3),(14,3,3),(15,0,3),(15,1,3),(16,0,3),(16,1,3),(16,2,3),(18,0,3),(18,1,3),(19,1,3),(20,3,3),(21,3,3),(22,0,3),(22,1,3),(23,0,3),(23,2,3),(25,3,3),(26,0,3),(27,0,3),(27,1,3),(28,2,3),(29,0,3),(29,1,3),(30,0,3),(30,1,3),(31,1,3),(32,0,3),(33,0,3),(34,1,3),(35,3,3),(36,2,3),(37,0,3),(37,1,3),(37,2,3),(39,1,3),(40,0,3),(40,1,3),(41,3,3),(42,1,3),(44,3,3),(45,1,3),(45,2,3),(46,3,3),(47,0,3),(48,0,3),(48,1,3),(48,2,3),(49,0,3),(49,2,3),(50,0,3),(50,2,3),(51,3,3),(52,3,3),(53,2,3),(55,0,3),(55,2,3),(56,3,3),(57,1,3),(58,0,3),(58,1,3),(59,1,3),(60,1,3),(61,1,3),(61,2,3),(62,1,3),(63,0,3),(63,1,3),(63,2,3),(66,1,3),(67,3,3),(69,0,3),(69,1,3),(69,2,3),(70,3,3),(72,2,3),(73,3,3),(74,2,3),(75,0,3),(75,2,3),(76,0,3),(77,3,3),(78,1,3),(79,0,3),(79,2,3),(80,0,3),(81,2,3),(82,0,3),(83,2,3),(84,0,3),(84,2,3),(85,0,3),(85,2,3),(86,3,3),(87,3,3),(88,3,3),(89,0,3),(89,1,3),(90,0,3),(91,0,3),(91,2,3),(92,3,3),(93,3,3),(94,0,3),(94,2,3),(95,0,3),(95,2,3),(96,3,3),(97,3,3),(98,3,3),(99,0,3),(99,1,3),(100,3,3),(101,0,3),(101,1,3),(101,2,3),(102,3,3),(103,3,3),(104,0,3),(104,2,3),(105,3,3),(106,3,3),(107,0,3),(108,0,3),(108,1,3),(109,3,3),(110,0,3),(111,0,3),(111,1,3),(111,2,3),(112,3,3),(113,3,3),(114,0,3),(114,1,3),(115,3,3),(116,3,3),(117,3,3),(118,0,3),(119,3,3),(120,0,3),(120,1,3),(120,2,3),(122,3,3),(123,3,3),(124,0,3),(124,1,3),(125,0,3),(125,1,3),(126,2,3),(127,3,3),(128,3,3),(129,0,3),(129,1,3),(129,2,3),(130,3,3),(131,3,3),(132,0,3),(132,1,3),(133,3,3),(134,1,3),(134,2,3),(135,0,3),(135,1,3),(136,0,3),(136,1,3),(137,3,3),(138,3,3),(140,0,3),(141,0,3),(141,2,3),(142,3,3),(143,2,3),(145,3,3),(146,3,3),(147,3,3),(148,3,3),(149,0,3),(149,2,3),(150,0,3),(151,2,3),(152,3,3),(153,0,3),(153,1,3),(153,2,3),(154,0,3),(154,2,3),(155,3,3),(156,2,3),(159,1,3),(159,2,3),(161,3,3),(162,0,3),(162,1,3),(163,3,3),(165,0,3),(165,1,3),(166,0,3),(166,2,3),(170,3,3),(171,2,3),(172,2,3),(176,3,3),(177,0,3),(177,1,3),(178,3,3),(179,1,3),(183,3,3),(185,0,3),(185,1,3),(186,0,3),(186,2,3),(187,2,3),(188,0,3),(188,1,3),(188,2,3),(189,3,3),(190,0,3),(190,1,3),(190,2,3),(191,3,3),(192,0,3),(193,0,3),(193,2,3),(194,0,3),(194,2,3),(195,3,3),(198,2,3),(199,1,3),(199,2,3),(200,3,3),(201,0,3),(201,1,3),(201,2,3),(202,3,3),(203,0,3),(203,2,3),(205,2,3),(206,3,3),(207,0,3),(207,1,3),(211,3,3),(212,0,3),(212,2,3),(213,0,3),(214,1,3),(214,2,3),(215,1,3),(215,2,3),(216,0,3),(218,0,3),(219,2,3),(220,0,3),(220,2,3),(221,0,3),(222,3,3),(223,1,3),(224,0,3),(224,2,3),(225,0,3),(226,1,3),(226,2,3),(227,1,3),(228,0,3),(228,1,3),(230,0,3),(230,1,3),(231,3,3),(232,3,3),(233,3,3),(234,0,3),(234,1,3),(234,2,3),(235,3,3),(236,0,3),(237,3,3),(238,0,3),(238,2,3),(239,0,3),(240,3,3),(241,3,3),(242,3,3),(243,0,3),(243,1,3),(244,3,3),(245,0,3),(245,1,3),(246,0,3),(247,0,3),(247,2,3),(248,3,3),(250,3,3),(251,1,3),(252,3,3),(253,0,3),(253,1,3),(254,0,3),(255,3,3),(256,0,3),(256,1,3),(256,2,3),(257,3,3),(258,1,3),(259,0,3),(259,2,3),(260,0,3),(260,2,3),(262,1,3),(263,0,3),(263,1,3),(265,1,3),(265,2,3),(266,1,3),(266,2,3),(267,1,3),(270,0,3),(270,2,3),(271,1,3),(273,1,3),(275,1,3),(7,0,0),(30,2,0),(65,0,0),(84,1,0),(121,1,0),(121,1,2),(121,2,2),(143,0,0),(143,0,2),(157,2,0),(158,0,2),(158,2,1),(160,0,1),(172,0,2),(173,2,0),(175,1,1),(175,2,0),(175,2,1),(180,0,0),(180,2,0),(181,0,1),(208,0,2),(229,0,0),(229,1,0),(251,0,0),(251,0,1),(264,1,0),(269,0,2),(271,0,1),(272,0,1),(272,1,2),(274,1,0)]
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
  Banned.extend ban248 <|
  Banned.extend ban249 <|
  Banned.extend ban250 <|
  Banned.extend ban251 <|
  Banned.extend ban252 <|
  Banned.extend ban253 <|
  Banned.extend ban254 <|
  Banned.extend ban255 <|
  Banned.extend ban256 <|
  Banned.extend ban257 <|
  Banned.extend ban258 <|
  Banned.extend ban259 <|
  Banned.extend ban260 <|
  Banned.extend ban261 <|
  Banned.extend ban262 <|
  Banned.extend ban263 <|
  Banned.extend ban264 <|
  Banned.extend ban265 <|
  Banned.extend ban266 <|
  Banned.extend ban267 <|
  Banned.extend ban268 <|
  Banned.extend ban269 <|
  Banned.extend ban270 <|
  Banned.extend ban271 <|
  Banned.extend ban272 <|
  Banned.extend ban273 <|
  Banned.extend ban274 <|
  Banned.extend ban275 <|
  Banned.extend ban276 <|
  Banned.extend ban277 <|
  Banned.extend ban278 <|
  Banned.extend ban279 <|
  Banned.extend ban280 <|
  Banned.extend ban281 <|
  Banned.extend ban282 <|
  Banned.extend ban283 <|
  Banned.extend ban284 <|
  Banned.extend ban285 <|
  Banned.extend ban286 <|
  Banned.extend ban287 <|
  Banned.extend ban288 <|
  Banned.extend ban289 <|
  Banned.extend ban290 <|
  Banned.extend ban291 <|
  Banned.extend ban292 <|
  Banned.extend ban293 <|
  Banned.extend ban294 <|
  Banned.extend ban295 <|
  Banned.extend ban296 <|
  Banned.extend ban297 <|
  Banned.extend ban298 <|
  Banned.extend ban299 <|
  Banned.extend ban300 <|
  Banned.extend ban301 <|
  Banned.extend ban302 <|
  Banned.extend ban303 <|
  Banned.extend ban304 <|
  Banned.extend ban305 <|
  Banned.extend ban306 <|
  Banned.extend ban307 <|
  Banned.extend ban308 <|
  Banned.extend ban309 <|
  Banned.extend ban310 <|
  Banned.extend ban311 <|
  Banned.extend ban312 <|
  Banned.extend ban313 <|
  Banned.extend ban314 <|
  Banned.extend ban315 <|
  Banned.extend ban316 <|
  Banned.extend ban317 <|
  Banned.extend ban318 <|
  Banned.extend ban319 <|
  Banned.extend ban320 <|
  Banned.extend ban321 <|
  Banned.extend ban322 <|
  Banned.extend ban323 <|
  Banned.extend ban324 <|
  Banned.extend ban325 <|
  Banned.extend ban326 <|
  Banned.extend ban327 <|
  Banned.extend ban328 <|
  Banned.extend ban329 <|
  Banned.extend ban330 <|
  Banned.extend ban331 <|
  Banned.extend ban332 <|
  Banned.extend ban333 <|
  Banned.extend ban334 <|
  Banned.extend ban335 <|
  Banned.extend ban336 <|
  Banned.extend ban337 <|
  Banned.extend ban338 <|
  Banned.extend ban339 <|
  Banned.extend ban340 <|
  Banned.extend ban341 <|
  Banned.extend ban342 <|
  Banned.extend ban343 <|
  Banned.extend ban344 <|
  Banned.extend ban345 <|
  Banned.extend ban346 <|
  Banned.extend ban347 <|
  Banned.extend ban348 <|
  Banned.extend ban349 <|
  Banned.extend ban350 <|
  Banned.extend ban351 <|
  Banned.extend ban352 <|
  Banned.extend ban353 <|
  Banned.extend ban354 <|
  Banned.extend ban355 <|
  Banned.extend ban356 <|
  Banned.extend ban357 <|
  Banned.extend ban358 <|
  Banned.extend ban359 <|
  Banned.extend ban360 <|
  Banned.extend ban361 <|
  Banned.extend ban362 <|
  Banned.extend ban363 <|
  Banned.extend ban364 <|
  Banned.extend ban365 <|
  Banned.extend ban366 <|
  Banned.extend ban367 <|
  (fun _ h => False.elim (List.not_mem_nil h))

def mark (q : ℕ) (d : Fin 3) : Mark :=
  match 3*q+d.val with
  | 8 => ⟨0,⟨1,1,-3⟩,⟨-6,-5,-4⟩⟩
  | 23 => ⟨7,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 24 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 33 => ⟨1,⟨7,13,-3⟩,⟨-6,4,3⟩⟩
  | 36 => ⟨4,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 41 => ⟨5,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 51 => ⟨1,⟨2,5,3⟩,⟨-6,-1,6⟩⟩
  | 57 => ⟨0,⟨1,7,15⟩,⟨-6,1,0⟩⟩
  | 68 => ⟨6,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 70 => ⟨0,⟨1,1,3⟩,⟨-6,-5,4⟩⟩
  | 79 => ⟨2,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 83 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 89 => ⟨8,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 92 => ⟨2,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 95 => ⟨4,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 100 => ⟨5,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 104 => ⟨1,⟨7,13,3⟩,⟨-6,4,-3⟩⟩
  | 109 => ⟨4,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 116 => ⟨10,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 122 => ⟨1,⟨2,5,-3⟩,⟨-6,-1,-6⟩⟩
  | 128 => ⟨0,⟨1,7,-15⟩,⟨-6,1,0⟩⟩
  | 130 => ⟨3,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 142 => ⟨5,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 151 => ⟨6,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 159 => ⟨0,⟨7,1,-15⟩,⟨-6,-2,-3⟩⟩
  | 162 => ⟨1,⟨5,2,-3⟩,⟨-5,4,-6⟩⟩
  | 180 => ⟨1,⟨13,7,3⟩,⟨-4,5,6⟩⟩
  | 183 => ⟨4,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 192 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 196 => ⟨7,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 200 => ⟨4,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 205 => ⟨10,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 215 => ⟨3,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 217 => ⟨0,⟨7,1,15⟩,⟨-6,-2,3⟩⟩
  | 226 => ⟨1,⟨5,2,3⟩,⟨-5,4,6⟩⟩
  | 230 => ⟨2,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 238 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 242 => ⟨5,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 244 => ⟨1,⟨13,7,-3⟩,⟨-4,5,-6⟩⟩
  | 250 => ⟨4,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 253 => ⟨2,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 256 => ⟨8,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 269 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 286 => ⟨1,⟨1,1,-15⟩,⟨-5,6,0⟩⟩
  | 299 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 313 => ⟨9,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 323 => ⟨8,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 344 => ⟨1,⟨1,1,15⟩,⟨-5,6,0⟩⟩
  | 377 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 379 => ⟨1,⟨-11,-5,9⟩,⟨-6,4,-5⟩⟩
  | 398 => ⟨10,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 407 => ⟨9,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 410 => ⟨9,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 418 => ⟨7,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 430 => ⟨1,⟨-11,-5,-9⟩,⟨-6,4,5⟩⟩
  | 448 => ⟨10,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 453 => ⟨2,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 463 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 468 => ⟨2,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 477 => ⟨6,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 480 => ⟨0,⟨13,-5,9⟩,⟨-6,-5,6⟩⟩
  | 488 => ⟨9,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 494 => ⟨7,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 497 => ⟨10,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 501 => ⟨7,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 506 => ⟨8,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 513 => ⟨2,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 516 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 519 => ⟨0,⟨13,-5,-9⟩,⟨-6,-5,-6⟩⟩
  | 522 => ⟨3,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 524 => ⟨2,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 533 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 537 => ⟨5,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 540 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 542 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 545 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 548 => ⟨2,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 557 => ⟨0,⟨-1,-4,0⟩,⟨-5,1,-6⟩⟩
  | 577 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 583 => ⟨1,⟨-1,-1,6⟩,⟨-6,-1,-1⟩⟩
  | 589 => ⟨2,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 592 => ⟨8,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 597 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 610 => ⟨9,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 612 => ⟨9,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 615 => ⟨3,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 623 => ⟨1,⟨-1,-1,-6⟩,⟨-6,-1,1⟩⟩
  | 625 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 627 => ⟨7,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 630 => ⟨3,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 637 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 650 => ⟨0,⟨2,2,3⟩,⟨-6,-1,5⟩⟩
  | 651 => ⟨9,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 656 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 657 => ⟨5,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 661 => ⟨10,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 669 => ⟨2,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 673 => ⟨9,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 676 => ⟨0,⟨2,2,-3⟩,⟨-6,-1,-5⟩⟩
  | 681 => ⟨3,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 687 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 688 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 718 => ⟨8,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 742 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 755 => ⟨1,⟨-5,-11,9⟩,⟨-6,1,-2⟩⟩
  | 776 => ⟨1,⟨-5,-11,-9⟩,⟨-6,1,2⟩⟩
  | 778 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 783 => ⟨3,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 792 => ⟨0,⟨-5,13,9⟩,⟨-6,-5,4⟩⟩
  | 795 => ⟨6,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 798 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 804 => ⟨3,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 805 => ⟨2,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 807 => ⟨0,⟨-5,13,-9⟩,⟨-6,-5,-4⟩⟩
  | 811 => ⟨0,⟨-4,-1,0⟩,⟨-1,3,-6⟩⟩
  | 813 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 819 => ⟨2,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 825 => ⟨2,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | _ => ⟨0,⟨0,0,0⟩,⟨0,0,0⟩⟩

def subchecks (i : ℕ) := ∀ j : Fin 12, ∀ d e : Fin 3, Test atlas rules mark (i*12+j.val) d e
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem part0 : subchecks 0 := by unfold subchecks;decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem part1 : subchecks 1 := by unfold subchecks;decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem part2 : subchecks 2 := by unfold subchecks;decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem part3 : subchecks 3 := by unfold subchecks;decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem part4 : subchecks 4 := by unfold subchecks;decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem part5 : subchecks 5 := by unfold subchecks;decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem part6 : subchecks 6 := by unfold subchecks;decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem part7 : subchecks 7 := by unfold subchecks;decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem part8 : subchecks 8 := by unfold subchecks;decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem part9 : subchecks 9 := by unfold subchecks;decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem part10 : subchecks 10 := by unfold subchecks;decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem part11 : subchecks 11 := by unfold subchecks;decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem part12 : subchecks 12 := by unfold subchecks;decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem part13 : subchecks 13 := by unfold subchecks;decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem part14 : subchecks 14 := by unfold subchecks;decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem part15 : subchecks 15 := by unfold subchecks;decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem part16 : subchecks 16 := by unfold subchecks;decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem part17 : subchecks 17 := by unfold subchecks;decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem part18 : subchecks 18 := by unfold subchecks;decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem part19 : subchecks 19 := by unfold subchecks;decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem part20 : subchecks 20 := by unfold subchecks;decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem part21 : subchecks 21 := by unfold subchecks;decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem part22 : subchecks 22 := by unfold subchecks;decide +kernel
set_option maxHeartbeats 4000000 in
theorem parts : ∀ i : Fin 23, subchecks i.val := by
  intro i
  fin_cases i
  · exact part0
  · exact part1
  · exact part2
  · exact part3
  · exact part4
  · exact part5
  · exact part6
  · exact part7
  · exact part8
  · exact part9
  · exact part10
  · exact part11
  · exact part12
  · exact part13
  · exact part14
  · exact part15
  · exact part16
  · exact part17
  · exact part18
  · exact part19
  · exact part20
  · exact part21
  · exact part22

theorem checked : ∀ q : Fin atlas.size, ∀ d e : Fin 3, Test atlas rules mark q.val d e := by
  intro q
  have b : q.val < 276 := q.isLt
  have z := parts ⟨q.val/12,by omega⟩ ⟨q.val%12,by omega⟩
  dsimp only at z
  rw [show q.val/12*12+q.val%12=q.val by omega] at z
  exact z

theorem cone (three : Three) {n : ℕ} (hn : n%16=10) {t : ℤ} (ht : Shift t)
    (large : 25000000≤n) (sp : Split (6*(n:ℤ)-t^2)) : Cone n t :=
  Checked.cone (A:=atlas) (rs:=rules) (lab:=mark) ⟨verified,banned,checked⟩
    three hn ht large (fun _ f => initial sp f)
#print axioms cone
end Fan.Sieve.P23
end PowerEight
