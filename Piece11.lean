import Piece10
namespace PowerEight.Fan.Lane.Weave.Num
set_option maxRecDepth 32000
set_option maxHeartbeats 250000000
theorem node10_73228 : tree fees back forth 15 17 22365127662870639732064256 10 7573 (bag10 73228) = (11176,(bag10 75204)) :=
  by decide +kernel
theorem node10_75204 : tree fees back forth 15 17 215793258801211307685052416 10 127 (bag10 75204) = (378,(bag10 75666)) :=
  by decide +kernel
theorem node10_68208 : tree fees back forth 16 16 3022314549036572936765440 10 6580 (bag10 68208) = (28694,(bag10 75666)) :=
  forkR fees back forth (j:=15) (i:=(bag10 68210)) [192105, 242338, 4086] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 73228)) (x:=17140) (y:=11554) node10_68210
   (chain _ (t:=(bag10 75204)) (x:=11176) (y:=378) node10_73228
   (chain _ (t:=(bag10 75666)) (x:=378) (y:=0) node10_75204
   (noneLeft _ (bag10 75666)))))
theorem node10_75666 : tree fees back forth 16 16 3022314549036572936765458 18 6580 (bag10 75666) = (0,(bag10 75700)) :=
  by decide +kernel
theorem node10_75700 : tree fees back forth 16 16 3022314549036572936765451 11 6580 (bag10 75700) = (1935,(bag10 76916)) :=
  by decide +kernel
theorem node10_68138 : tree fees back forth 17 15 94447329657392904273920 10 6580 (bag10 68138) = (30629,(bag10 76916)) :=
  forkL fees back forth (j:=16) (i:=(bag10 68140)) [144, 252, 320, 586, 365] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 68174)) (x:=0) (y:=30629) node10_68140
   (chain _ (t:=(bag10 68208)) (x:=0) (y:=30629) node10_68174
   (chain _ (t:=(bag10 75666)) (x:=28694) (y:=1935) node10_68208
   (chain _ (t:=(bag10 75700)) (x:=0) (y:=1935) node10_75666
   (chain _ (t:=(bag10 76916)) (x:=1935) (y:=0) node10_75700
   (noneLeft _ (bag10 76916)))))))
theorem node10_3372 : tree fees back forth 18 14 0 10 10 (bag10 3372) = (421961,(bag10 76916)) :=
  forkR fees back forth (j:=17) (i:=(bag10 3374)) [91412, 110520, 320, 141997, 210570] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 3884)) (x:=1085) (y:=420876) node10_3374
   (chain _ (t:=(bag10 4394)) (x:=1085) (y:=419791) node10_3884
   (chain _ (t:=(bag10 59360)) (x:=358533) (y:=61258) node10_4394
   (chain _ (t:=(bag10 68138)) (x:=30629) (y:=30629) node10_59360
   (chain _ (t:=(bag10 76916)) (x:=30629) (y:=0) node10_68138
   (noneLeft _ (bag10 76916)))))))
theorem node10_76918 : tree fees back forth 17 15 122781528554610775556100 4 4437 (bag10 76918) = (0,(bag10 76952)) :=
  by decide +kernel
theorem node10_76952 : tree fees back forth 17 15 122781528554610775556103 7 4437 (bag10 76952) = (0,(bag10 76986)) :=
  by decide +kernel
theorem node10_76988 : tree fees back forth 16 16 3929008913747544817795076 4 4437 (bag10 76988) = (0,(bag10 77022)) :=
  by decide +kernel
theorem node10_77022 : tree fees back forth 16 16 3929008913747544817795079 7 4437 (bag10 77022) = (0,(bag10 77056)) :=
  by decide +kernel
theorem node10_77060 : tree fees back forth 14 18 4458518422738752396316377092 4 8897 (bag10 77060) = (0,(bag10 77094)) :=
  by decide +kernel
theorem node10_77094 : tree fees back forth 14 18 4458518422738752396316377095 7 8897 (bag10 77094) = (0,(bag10 77128)) :=
  by decide +kernel
theorem node10_77130 : tree fees back forth 13 19 142672589527640076682124066820 4 8897 (bag10 77130) = (0,(bag10 77164)) :=
  by decide +kernel
theorem node10_77164 : tree fees back forth 13 19 142672589527640076682124066823 7 8897 (bag10 77164) = (0,(bag10 77198)) :=
  by decide +kernel
theorem node10_77200 : tree fees back forth 12 20 4565522864884482453827970138116 4 8897 (bag10 77200) = (256,(bag10 77384)) :=
  by decide +kernel
theorem node10_77384 : tree fees back forth 12 20 4565522864884482453827970138119 7 8897 (bag10 77384) = (0,(bag10 77418)) :=
  by decide +kernel
theorem node10_77418 : tree fees back forth 12 20 4565522864884482453827970138112 10 8897 (bag10 77418) = (10417,(bag10 78960)) :=
  by decide +kernel
theorem node10_78960 : tree fees back forth 12 20 4565522864884482453827970138130 18 8897 (bag10 78960) = (2734,(bag10 80030)) :=
  by decide +kernel
theorem node10_80030 : tree fees back forth 12 20 4565522864884482453827970138123 11 8897 (bag10 80030) = (0,(bag10 80064)) :=
  by decide +kernel
theorem node10_77198 : tree fees back forth 13 19 142672589527640076682124066816 10 8897 (bag10 77198) = (13407,(bag10 80064)) :=
  forkL fees back forth (j:=12) (i:=(bag10 77200)) [144, 252, 320, 586, 365] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 77384)) (x:=256) (y:=13151) node10_77200
   (chain _ (t:=(bag10 77418)) (x:=0) (y:=13151) node10_77384
   (chain _ (t:=(bag10 78960)) (x:=10417) (y:=2734) node10_77418
   (chain _ (t:=(bag10 80030)) (x:=2734) (y:=0) node10_78960
   (chain _ (t:=(bag10 80064)) (x:=0) (y:=0) node10_80030
   (noneLeft _ (bag10 80064)))))))
theorem node10_80064 : tree fees back forth 13 19 142672589527640076682124066834 18 8897 (bag10 80064) = (0,(bag10 80098)) :=
  by decide +kernel
theorem node10_80098 : tree fees back forth 13 19 142672589527640076682124066827 11 8897 (bag10 80098) = (0,(bag10 80132)) :=
  by decide +kernel
theorem node10_77128 : tree fees back forth 14 18 4458518422738752396316377088 10 8897 (bag10 77128) = (13407,(bag10 80132)) :=
  forkL fees back forth (j:=13) (i:=(bag10 77130)) [144, 252, 320, 586, 365] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 77164)) (x:=0) (y:=13407) node10_77130
   (chain _ (t:=(bag10 77198)) (x:=0) (y:=13407) node10_77164
   (chain _ (t:=(bag10 80064)) (x:=13407) (y:=0) node10_77198
   (chain _ (t:=(bag10 80098)) (x:=0) (y:=0) node10_80064
   (chain _ (t:=(bag10 80132)) (x:=0) (y:=0) node10_80098
   (noneLeft _ (bag10 80132)))))))
theorem node10_80132 : tree fees back forth 14 18 4458518422738752396316377106 18 8897 (bag10 80132) = (0,(bag10 80166)) :=
  by decide +kernel
end PowerEight.Fan.Lane.Weave.Num
