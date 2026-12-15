import ZeroNum
namespace PowerEight.Fan.Lane.Weave.Num.Zed
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
def b31 : Book := ⟨31,0,14,0,fun i =>
  if i<32 then
   if i<16 then
    if i<8 then
     if i<4 then
      if i<2 then
       if i<1 then
        ⟨⟨⟨23,0,-12⟩,⟨0,31,0⟩,⟨36,0,23⟩⟩,0,0x0⟩
       else
        ⟨⟨⟨-23,0,12⟩,⟨0,-31,0⟩,⟨-36,0,-23⟩⟩,0,0x0⟩
      else
       if i<3 then
        ⟨⟨⟨23,16,4⟩,⟨24,-17,-12⟩,⟨12,-24,25⟩⟩,0,0x0⟩
       else
        ⟨⟨⟨-23,-16,-4⟩,⟨-24,17,12⟩,⟨-12,24,-25⟩⟩,0,0x0⟩
     else
      if i<6 then
       if i<5 then
        ⟨⟨⟨20,-6,-13⟩,⟨27,-5,15⟩,⟨15,42,-2⟩⟩,0,0x0⟩
       else
        ⟨⟨⟨-20,6,13⟩,⟨-27,5,-15⟩,⟨-15,-42,2⟩⟩,0,0x0⟩
      else
       if i<7 then
        ⟨⟨⟨13,4,16⟩,⟨-30,17,6⟩,⟨24,36,-11⟩⟩,1762427027,0x0⟩
       else
        ⟨⟨⟨-13,-4,-16⟩,⟨30,-17,-6⟩,⟨-24,-36,11⟩⟩,1829552279,0x0⟩
    else
     if i<12 then
      if i<10 then
       if i<9 then
        ⟨⟨⟨19,20,0⟩,⟨-30,19,0⟩,⟨0,0,-31⟩⟩,822677706,0x800800800001⟩
       else
        ⟨⟨⟨-19,-20,0⟩,⟨30,-19,0⟩,⟨0,0,31⟩⟩,889802958,0x0⟩
      else
       if i<11 then
        ⟨⟨⟨13,-4,-16⟩,⟨30,17,6⟩,⟨24,-36,11⟩⟩,1610911896,0x800800800002⟩
       else
        ⟨⟨⟨-13,4,16⟩,⟨-30,-17,-6⟩,⟨-24,36,-11⟩⟩,1678037148,0x0⟩
     else
      if i<14 then
       if i<13 then
        ⟨⟨⟨13,-20,8⟩,⟨6,17,18⟩,⟨48,12,-11⟩⟩,3507363881,0x0⟩
       else
        ⟨⟨⟨-13,20,-8⟩,⟨-6,-17,-18⟩,⟨-48,-12,11⟩⟩,3574489133,0x0⟩
      else
       if i<15 then
        ⟨⟨⟨28,-10,3⟩,⟨15,19,-15⟩,⟨9,30,22⟩⟩,0,0x0⟩
       else
        ⟨⟨⟨-28,10,-3⟩,⟨-15,-19,15⟩,⟨-9,-30,-22⟩⟩,0,0x0⟩
   else
    if i<24 then
     if i<20 then
      if i<18 then
       if i<17 then
        ⟨⟨⟨20,-6,13⟩,⟨-27,5,15⟩,⟨-15,-42,-2⟩⟩,1359511721,0x8017fd800001⟩
       else
        ⟨⟨⟨-20,6,-13⟩,⟨27,-5,-15⟩,⟨15,42,2⟩⟩,1426636973,0x0⟩
      else
       if i<19 then
        ⟨⟨⟨7,-24,-4⟩,⟨36,5,6⟩,⟨-12,-12,29⟩⟩,2416115818,0x800800800001⟩
       else
        ⟨⟨⟨-7,24,4⟩,⟨-36,-5,-6⟩,⟨12,12,-29⟩⟩,2483241070,0x0⟩
     else
      if i<22 then
       if i<21 then
        ⟨⟨⟨20,-18,5⟩,⟨9,-5,-21⟩,⟨39,30,2⟩⟩,0,0x0⟩
       else
        ⟨⟨⟨-20,18,-5⟩,⟨-9,5,21⟩,⟨-39,-30,-2⟩⟩,0,0x0⟩
      else
       if i<23 then
        ⟨⟨⟨28,10,-3⟩,⟨-15,19,-15⟩,⟨-9,30,22⟩⟩,973443266,0x8018007ff001⟩
       else
        ⟨⟨⟨-28,-10,3⟩,⟨15,-19,15⟩,⟨9,-30,-22⟩⟩,1040568518,0x0⟩
    else
     if i<28 then
      if i<26 then
       if i<25 then
        ⟨⟨⟨7,24,4⟩,⟨36,-5,-6⟩,⟨12,-12,29⟩⟩,84922375,0x0⟩
       else
        ⟨⟨⟨-7,-24,-4⟩,⟨-36,5,6⟩,⟨-12,12,-29⟩⟩,17797123,0x0⟩
      else
       if i<27 then
        ⟨⟨⟨13,-20,-8⟩,⟨-6,-17,18⟩,⟨48,12,11⟩⟩,571314392,0x800800800002⟩
       else
        ⟨⟨⟨-13,20,8⟩,⟨6,17,-18⟩,⟨-48,-12,-11⟩⟩,638439644,0x0⟩
     else
      if i<30 then
       if i<29 then
        ⟨⟨⟨20,-18,-5⟩,⟨-9,5,-21⟩,⟨39,30,-2⟩⟩,269189353,0x804800801001⟩
       else
        ⟨⟨⟨-20,18,5⟩,⟨9,-5,21⟩,⟨-39,-30,2⟩⟩,336314605,0x0⟩
      else
       if i<31 then
        ⟨⟨⟨23,-16,-4⟩,⟨-24,-17,-12⟩,⟨12,24,-25⟩⟩,2046853248,0x8007ff802001⟩
       else
        ⟨⟨⟨-23,16,4⟩,⟨24,17,12⟩,⟨-12,-24,25⟩⟩,2113978500,0x0⟩
  else
   if i<48 then
    if i<40 then
     if i<36 then
      if i<34 then
       if i<33 then
        ⟨⟨⟨23,16,-4⟩,⟨24,-17,12⟩,⟨12,-24,-25⟩⟩,0,0x0⟩
       else
        ⟨⟨⟨-23,-16,4⟩,⟨-24,17,-12⟩,⟨-12,24,25⟩⟩,0,0x0⟩
      else
       if i<35 then
        ⟨⟨⟨20,18,-5⟩,⟨9,5,21⟩,⟨-39,30,2⟩⟩,3120635969,0x804800801001⟩
       else
        ⟨⟨⟨-20,-18,5⟩,⟨-9,-5,-21⟩,⟨39,-30,-2⟩⟩,3187761221,0x0⟩
     else
      if i<38 then
       if i<37 then
        ⟨⟨⟨13,20,-8⟩,⟨6,-17,-18⟩,⟨48,-12,11⟩⟩,0,0x0⟩
       else
        ⟨⟨⟨-13,-20,8⟩,⟨-6,17,18⟩,⟨-48,12,-11⟩⟩,0,0x0⟩
      else
       if i<39 then
        ⟨⟨⟨7,-24,4⟩,⟨36,5,-6⟩,⟨12,12,29⟩⟩,0,0x0⟩
       else
        ⟨⟨⟨-7,24,-4⟩,⟨-36,-5,6⟩,⟨-12,-12,-29⟩⟩,0,0x0⟩
    else
     if i<44 then
      if i<42 then
       if i<41 then
        ⟨⟨⟨28,-10,-3⟩,⟨15,19,15⟩,⟨-9,-30,22⟩⟩,3221884984,0x8018007ff001⟩
       else
        ⟨⟨⟨-28,10,3⟩,⟨-15,-19,-15⟩,⟨9,30,-22⟩⟩,3289010236,0x0⟩
      else
       if i<43 then
        ⟨⟨⟨20,18,5⟩,⟨9,5,-21⟩,⟨39,-30,2⟩⟩,0,0x0⟩
       else
        ⟨⟨⟨-20,-18,-5⟩,⟨-9,-5,21⟩,⟨-39,30,-2⟩⟩,0,0x0⟩
     else
      if i<46 then
       if i<45 then
        ⟨⟨⟨7,24,-4⟩,⟨-36,5,-6⟩,⟨-12,12,29⟩⟩,3758960665,0x800800800001⟩
       else
        ⟨⟨⟨-7,-24,4⟩,⟨36,-5,6⟩,⟨12,-12,-29⟩⟩,3826085917,0x0⟩
      else
       if i<47 then
        ⟨⟨⟨20,6,13⟩,⟨27,5,-15⟩,⟨15,-42,2⟩⟩,0,0x0⟩
       else
        ⟨⟨⟨-20,-6,-13⟩,⟨-27,-5,15⟩,⟨-15,42,-2⟩⟩,0,0x0⟩
   else
    if i<56 then
     if i<52 then
      if i<50 then
       if i<49 then
        ⟨⟨⟨28,10,3⟩,⟨15,-19,-15⟩,⟨9,-30,22⟩⟩,0,0x0⟩
       else
        ⟨⟨⟨-28,-10,-3⟩,⟨-15,19,15⟩,⟨-9,30,-22⟩⟩,0,0x0⟩
      else
       if i<51 then
        ⟨⟨⟨13,20,8⟩,⟨-6,17,-18⟩,⟨-48,12,11⟩⟩,2584416354,0x800800800002⟩
       else
        ⟨⟨⟨-13,-20,-8⟩,⟨6,-17,18⟩,⟨48,-12,-11⟩⟩,2651541606,0x0⟩
     else
      if i<54 then
       if i<53 then
        ⟨⟨⟨13,4,-16⟩,⟨30,-17,6⟩,⟨24,36,11⟩⟩,0,0x0⟩
       else
        ⟨⟨⟨-13,-4,16⟩,⟨-30,17,-6⟩,⟨-24,-36,-11⟩⟩,0,0x0⟩
      else
       if i<55 then
        ⟨⟨⟨19,-20,0⟩,⟨30,19,0⟩,⟨0,0,-31⟩⟩,671195344,0x800800800001⟩
       else
        ⟨⟨⟨-19,20,0⟩,⟨-30,-19,0⟩,⟨0,0,31⟩⟩,738320596,0x0⟩
    else
     if i<60 then
      if i<58 then
       if i<57 then
        ⟨⟨⟨13,-4,16⟩,⟨-30,-17,6⟩,⟨-24,36,11⟩⟩,3657568288,0x800800800002⟩
       else
        ⟨⟨⟨-13,4,-16⟩,⟨30,17,-6⟩,⟨24,-36,-11⟩⟩,3724693540,0x0⟩
      else
       if i<59 then
        ⟨⟨⟨20,6,-13⟩,⟨27,5,15⟩,⟨-15,42,2⟩⟩,2852585554,0x7ff803800001⟩
       else
        ⟨⟨⟨-20,-6,13⟩,⟨-27,-5,-15⟩,⟨15,-42,-2⟩⟩,2919710806,0x0⟩
     else
      if i<62 then
       if i<61 then
        ⟨⟨⟨23,-16,4⟩,⟨-24,-17,12⟩,⟨-12,-24,-25⟩⟩,4060614665,0x8007ff802001⟩
       else
        ⟨⟨⟨-23,16,-4⟩,⟨24,17,-12⟩,⟨12,24,25⟩⟩,4127739917,0x0⟩
      else
       if i<63 then
        ⟨⟨⟨23,0,12⟩,⟨0,-31,0⟩,⟨36,0,-23⟩⟩,3020550222,0x0⟩
       else
        ⟨⟨⟨-23,0,-12⟩,⟨0,31,0⟩,⟨-36,0,23⟩⟩,2953424970,0x0⟩
⟩
private theorem t31_0 : Segment b31 0 1 :=
  one ⟨8,0,26⟩ .lost .lost (by decide +kernel)
private theorem t31_1 : Segment b31 1 1 :=
  one ⟨13,23,27⟩ .lost .lost (by decide +kernel)
private theorem t31_2 : Segment b31 2 1 :=
  one ⟨15,28,19⟩ .lost .lost (by decide +kernel)
private theorem t31_3 : Segment b31 3 1 :=
  one ⟨14,13,2⟩ (.cut 1056832) (.cut 1315008) (by decide +kernel)
private theorem t31_4 : Segment b31 4 1 :=
  one ⟨6,15,0⟩ (.fork (.cut 2633984) .lost (.cut 2637952)) (.cut 1318976) (by decide +kernel)
private theorem t31_5 : Segment b31 5 1 :=
  one ⟨4,14,5⟩ (.fork .lost .endAt (.cut 2646080)) (.cut 1056832) (by decide +kernel)
private theorem t31_6 : Segment b31 6 1 :=
  one ⟨27,22,21⟩ (.cut 1577152) (.cut 1839296) (by decide +kernel)
private theorem t31_7 : Segment b31 7 1 :=
  one ⟨16,13,14⟩ .lost .lost (by decide +kernel)
private theorem t31_8 : Segment b31 8 1 :=
  one ⟨27,24,3⟩ (.fork .lost .endAt .lost) (.cut 1318976) (by decide +kernel)
private theorem t31_9 : Segment b31 9 1 :=
  one ⟨3,11,17⟩ (.fork (.cut 3678272) (.cut 3674304) .lost) (.cut 1052864) (by decide +kernel)
private theorem t31_10 : Segment b31 10 1 :=
  one ⟨9,18,16⟩ .lost .lost (by decide +kernel)
private theorem t31_11 : Segment b31 11 1 :=
  one ⟨18,28,23⟩ (.fork .lost .endAt .lost) (.cut 1315072) (by decide +kernel)
private theorem t31_12 : Segment b31 12 1 :=
  one ⟨21,15,5⟩ (.cut 1318976) (.cut 1056832) (by decide +kernel)
private theorem t31_13 : Segment b31 13 1 :=
  one ⟨22,28,24⟩ (.fork .endAt (.cut 3678272) .endAt) (.cut 1327232) (by decide +kernel)
private theorem t31_14 : Segment b31 14 1 :=
  one ⟨2,27,7⟩ (.fork .endAt .lost .lost) (.cut 1315072) (by decide +kernel)
private theorem t31_15 : Segment b31 15 1 :=
  one ⟨26,16,23⟩ (.fork .lost .lost .endAt) (.cut 1315008) (by decide +kernel)
private theorem t31_16 : Segment b31 16 1 :=
  one ⟨26,15,23⟩ .lost .lost (by decide +kernel)
private theorem t31_17 : Segment b31 17 1 :=
  one ⟨2,4,24⟩ (.fork .endAt .lost .lost) (.cut 1327168) (by decide +kernel)
private theorem t31_18 : Segment b31 18 1 :=
  one ⟨22,3,24⟩ .lost .lost (by decide +kernel)
private theorem t31_19 : Segment b31 19 1 :=
  one ⟨21,15,5⟩ .lost .lost (by decide +kernel)
private theorem t31_20 : Segment b31 20 1 :=
  one ⟨18,3,23⟩ (.fork .lost .endAt .lost) (.cut 1327168) (by decide +kernel)
private theorem t31_21 : Segment b31 21 1 :=
  one ⟨9,18,16⟩ .lost .lost (by decide +kernel)
private theorem t31_22 : Segment b31 22 1 :=
  one ⟨3,20,17⟩ (.fork (.cut 2650240) .lost (.cut 2637888)) (.cut 1315008) (by decide +kernel)
private theorem t31_23 : Segment b31 23 1 :=
  one ⟨27,7,28⟩ .lost .lost (by decide +kernel)
private theorem t31_24 : Segment b31 24 1 :=
  one ⟨16,13,14⟩ .lost .lost (by decide +kernel)
private theorem t31_25 : Segment b31 25 1 :=
  one ⟨27,9,10⟩ (.fork (.cut 2650240) .endAt .lost) (.cut 1577152) (by decide +kernel)
private theorem t31_26 : Segment b31 26 1 :=
  one ⟨4,14,5⟩ .lost .lost (by decide +kernel)
private theorem t31_27 : Segment b31 27 1 :=
  one ⟨6,16,0⟩ (.fork .lost (.cut 2630016) (.cut 3678272)) (.cut 1056832) (by decide +kernel)
private theorem t31_28 : Segment b31 28 1 :=
  one ⟨14,13,29⟩ (.fork .endAt (.cut 2625792) .endAt) (.cut 1581120) (by decide +kernel)
private theorem t31_29 : Segment b31 29 1 :=
  one ⟨15,28,12⟩ (.fork .lost .endAt .lost) (.cut 1052864) (by decide +kernel)
private theorem t31_30 : Segment b31 30 1 :=
  one ⟨13,8,4⟩ (.fork .lost .lost .endAt) (.cut 1318976) (by decide +kernel)
private theorem t31_31 : Segment b31 31 1 :=
  one ⟨23,0,5⟩ (.cut 1581120) (.cut 1839296) (by decide +kernel)
theorem ok31 : Accepted 31 :=
  accept b31 (by decide +kernel) (join (a:=16) (b:=16) (join (a:=8) (b:=8) (join (a:=4) (b:=4) (join (a:=2) (b:=2) (join (a:=1) (b:=1) t31_0 t31_1) (join (a:=1) (b:=1) t31_2 t31_3)) (join (a:=2) (b:=2) (join (a:=1) (b:=1) t31_4 t31_5) (join (a:=1) (b:=1) t31_6 t31_7))) (join (a:=4) (b:=4) (join (a:=2) (b:=2) (join (a:=1) (b:=1) t31_8 t31_9) (join (a:=1) (b:=1) t31_10 t31_11)) (join (a:=2) (b:=2) (join (a:=1) (b:=1) t31_12 t31_13) (join (a:=1) (b:=1) t31_14 t31_15)))) (join (a:=8) (b:=8) (join (a:=4) (b:=4) (join (a:=2) (b:=2) (join (a:=1) (b:=1) t31_16 t31_17) (join (a:=1) (b:=1) t31_18 t31_19)) (join (a:=2) (b:=2) (join (a:=1) (b:=1) t31_20 t31_21) (join (a:=1) (b:=1) t31_22 t31_23))) (join (a:=4) (b:=4) (join (a:=2) (b:=2) (join (a:=1) (b:=1) t31_24 t31_25) (join (a:=1) (b:=1) t31_26 t31_27)) (join (a:=2) (b:=2) (join (a:=1) (b:=1) t31_28 t31_29) (join (a:=1) (b:=1) t31_30 t31_31)))))
#print axioms ok31
end PowerEight.Fan.Lane.Weave.Num.Zed
