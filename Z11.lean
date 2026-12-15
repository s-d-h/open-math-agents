import ZeroNum
namespace PowerEight.Fan.Lane.Weave.Num.Zed
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
def b11 : Book := ⟨11,1,1,0,fun i =>
  if i<12 then
   if i<6 then
    if i<3 then
     if i<1 then
      ⟨⟨⟨7,4,4⟩,⟨6,5,-6⟩,⟨12,-12,-1⟩⟩,1308737565,0x0⟩
     else
      if i<2 then
       ⟨⟨⟨-7,-4,-4⟩,⟨-6,-5,6⟩,⟨-12,12,1⟩⟩,1241612313,0x0⟩
      else
       ⟨⟨⟨8,6,1⟩,⟨9,-7,-3⟩,⟨3,-6,10⟩⟩,0,0x0⟩
    else
     if i<4 then
      ⟨⟨⟨-8,-6,-1⟩,⟨-9,7,3⟩,⟨-3,6,-10⟩⟩,0,0x0⟩
     else
      if i<5 then
       ⟨⟨⟨8,6,-1⟩,⟨9,-7,3⟩,⟨3,-6,-10⟩⟩,0,0x0⟩
      else
       ⟨⟨⟨-8,-6,1⟩,⟨-9,7,-3⟩,⟨-3,6,10⟩⟩,0,0x0⟩
   else
    if i<9 then
     if i<7 then
      ⟨⟨⟨5,-8,0⟩,⟨-12,-5,0⟩,⟨0,0,11⟩⟩,570560568,0x8007fe7ff001⟩
     else
      if i<8 then
       ⟨⟨⟨-5,8,0⟩,⟨12,5,0⟩,⟨0,0,-11⟩⟩,637685820,0x0⟩
      else
       ⟨⟨⟨11,0,0⟩,⟨0,7,6⟩,⟨0,12,-7⟩⟩,0,0x0⟩
    else
     if i<10 then
      ⟨⟨⟨-11,0,0⟩,⟨0,-7,-6⟩,⟨0,-12,7⟩⟩,0,0x0⟩
     else
      if i<11 then
       ⟨⟨⟨8,-6,-1⟩,⟨-9,-7,-3⟩,⟨3,6,-10⟩⟩,704675856,0x8007ff802001⟩
      else
       ⟨⟨⟨-8,6,1⟩,⟨9,7,3⟩,⟨-3,-6,10⟩⟩,771801108,0x0⟩
  else
   if i<18 then
    if i<15 then
     if i<13 then
      ⟨⟨⟨7,-4,4⟩,⟨6,-5,-6⟩,⟨12,12,-1⟩⟩,0,0x0⟩
     else
      if i<14 then
       ⟨⟨⟨-7,4,-4⟩,⟨-6,5,6⟩,⟨-12,-12,1⟩⟩,0,0x0⟩
      else
       ⟨⟨⟨11,0,0⟩,⟨0,7,-6⟩,⟨0,-12,-7⟩⟩,436502601,0x7fd7ff800001⟩
    else
     if i<16 then
      ⟨⟨⟨-11,0,0⟩,⟨0,-7,6⟩,⟨0,12,7⟩⟩,503627853,0x0⟩
     else
      if i<17 then
       ⟨⟨⟨8,-6,1⟩,⟨-9,-7,3⟩,⟨-3,-6,-10⟩⟩,1107365897,0x8007ff802001⟩
      else
       ⟨⟨⟨-8,6,-1⟩,⟨9,7,-3⟩,⟨3,6,10⟩⟩,1174491149,0x0⟩
   else
    if i<21 then
     if i<19 then
      ⟨⟨⟨5,8,0⟩,⟨12,-5,0⟩,⟨0,0,-11⟩⟩,1409511518,0x0⟩
     else
      if i<20 then
       ⟨⟨⟨-5,-8,0⟩,⟨-12,5,0⟩,⟨0,0,11⟩⟩,1342386266,0x0⟩
      else
       ⟨⟨⟨7,4,-4⟩,⟨-6,-5,-6⟩,⟨-12,12,-1⟩⟩,839192578,0x8018007ff001⟩
    else
     if i<22 then
      ⟨⟨⟨-7,-4,4⟩,⟨6,5,6⟩,⟨12,-12,1⟩⟩,906317830,0x0⟩
     else
      if i<23 then
       ⟨⟨⟨7,-4,-4⟩,⟨6,-5,6⟩,⟨-12,-12,-1⟩⟩,364592,0x8018007ff001⟩
      else
       ⟨⟨⟨-7,4,4⟩,⟨-6,5,-6⟩,⟨12,12,1⟩⟩,67489844,0x0⟩
⟩
private theorem t11_0 : Segment b11 0 1 :=
  one ⟨4,5,10⟩ (.cut 1581120) (.cut 1056832) (by decide +kernel)
private theorem t11_1 : Segment b11 1 1 :=
  one ⟨1,8,10⟩ .lost .lost (by decide +kernel)
private theorem t11_2 : Segment b11 2 1 :=
  one ⟨4,10,7⟩ .lost .lost (by decide +kernel)
private theorem t11_3 : Segment b11 3 1 :=
  one ⟨9,7,0⟩ (.fork .endAt .lost .lost) (.cut 1318976) (by decide +kernel)
private theorem t11_4 : Segment b11 4 1 :=
  one ⟨0,5,7⟩ .lost .lost (by decide +kernel)
private theorem t11_5 : Segment b11 5 1 :=
  one ⟨2,6,9⟩ (.fork .lost .lost .endAt) (.cut 1315008) (by decide +kernel)
private theorem t11_6 : Segment b11 6 1 :=
  one ⟨10,7,3⟩ .lost .lost (by decide +kernel)
private theorem t11_7 : Segment b11 7 1 :=
  one ⟨0,1,3⟩ (.fork (.cut 3711168) (.cut 3711040) .endAt) (.cut 1315072) (by decide +kernel)
private theorem t11_8 : Segment b11 8 1 :=
  one ⟨10,8,10⟩ (.fork .lost .lost .endAt) (.cut 1318976) (by decide +kernel)
private theorem t11_9 : Segment b11 9 1 :=
  one ⟨8,6,0⟩ (.cut 1581120) (.cut 1056832) (by decide +kernel)
private theorem t11_10 : Segment b11 10 1 :=
  one ⟨5,2,4⟩ (.fork (.cut 3678848) .endAt .lost) (.cut 1315072) (by decide +kernel)
private theorem t11_11 : Segment b11 11 1 :=
  one ⟨7,6,10⟩ (.fork .lost .endAt (.cut 3674752)) (.cut 1327168) (by decide +kernel)
theorem ok11 : Accepted 11 :=
  accept b11 (by decide +kernel) (join (a:=6) (b:=6) (join (a:=3) (b:=3) (join (a:=1) (b:=2) t11_0 (join (a:=1) (b:=1) t11_1 t11_2)) (join (a:=1) (b:=2) t11_3 (join (a:=1) (b:=1) t11_4 t11_5))) (join (a:=3) (b:=3) (join (a:=1) (b:=2) t11_6 (join (a:=1) (b:=1) t11_7 t11_8)) (join (a:=1) (b:=2) t11_9 (join (a:=1) (b:=1) t11_10 t11_11))))
#print axioms ok11
end PowerEight.Fan.Lane.Weave.Num.Zed
