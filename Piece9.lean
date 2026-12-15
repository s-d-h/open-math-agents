import Piece8
namespace PowerEight.Fan.Lane.Weave.Num
set_option maxRecDepth 32000
set_option maxHeartbeats 250000000
theorem node10_59468 : tree fees back forth 14 18 4458518422738752396316377095 7 8897 (bag10 59468) = (0,(bag10 59502)) :=
  by decide +kernel
theorem node10_59504 : tree fees back forth 13 19 142672589527640076682124066820 4 8897 (bag10 59504) = (0,(bag10 59538)) :=
  by decide +kernel
theorem node10_59538 : tree fees back forth 13 19 142672589527640076682124066823 7 8897 (bag10 59538) = (0,(bag10 59572)) :=
  by decide +kernel
theorem node10_59574 : tree fees back forth 12 20 4565522864884482453827970138116 4 8897 (bag10 59574) = (256,(bag10 59758)) :=
  by decide +kernel
theorem node10_59758 : tree fees back forth 12 20 4565522864884482453827970138119 7 8897 (bag10 59758) = (0,(bag10 59792)) :=
  by decide +kernel
theorem node10_59792 : tree fees back forth 12 20 4565522864884482453827970138112 10 8897 (bag10 59792) = (10417,(bag10 61334)) :=
  by decide +kernel
theorem node10_61334 : tree fees back forth 12 20 4565522864884482453827970138130 18 8897 (bag10 61334) = (2734,(bag10 62404)) :=
  by decide +kernel
theorem node10_62404 : tree fees back forth 12 20 4565522864884482453827970138123 11 8897 (bag10 62404) = (0,(bag10 62438)) :=
  by decide +kernel
theorem node10_59572 : tree fees back forth 13 19 142672589527640076682124066816 10 8897 (bag10 59572) = (13407,(bag10 62438)) :=
  forkL fees back forth (j:=12) (i:=(bag10 59574)) [144, 252, 320, 586, 365] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 59758)) (x:=256) (y:=13151) node10_59574
   (chain _ (t:=(bag10 59792)) (x:=0) (y:=13151) node10_59758
   (chain _ (t:=(bag10 61334)) (x:=10417) (y:=2734) node10_59792
   (chain _ (t:=(bag10 62404)) (x:=2734) (y:=0) node10_61334
   (chain _ (t:=(bag10 62438)) (x:=0) (y:=0) node10_62404
   (noneLeft _ (bag10 62438)))))))
theorem node10_62438 : tree fees back forth 13 19 142672589527640076682124066834 18 8897 (bag10 62438) = (0,(bag10 62472)) :=
  by decide +kernel
theorem node10_62472 : tree fees back forth 13 19 142672589527640076682124066827 11 8897 (bag10 62472) = (0,(bag10 62506)) :=
  by decide +kernel
theorem node10_59502 : tree fees back forth 14 18 4458518422738752396316377088 10 8897 (bag10 59502) = (13407,(bag10 62506)) :=
  forkL fees back forth (j:=13) (i:=(bag10 59504)) [144, 252, 320, 586, 365] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 59538)) (x:=0) (y:=13407) node10_59504
   (chain _ (t:=(bag10 59572)) (x:=0) (y:=13407) node10_59538
   (chain _ (t:=(bag10 62438)) (x:=13407) (y:=0) node10_59572
   (chain _ (t:=(bag10 62472)) (x:=0) (y:=0) node10_62438
   (chain _ (t:=(bag10 62506)) (x:=0) (y:=0) node10_62472
   (noneLeft _ (bag10 62506)))))))
theorem node10_62506 : tree fees back forth 14 18 4458518422738752396316377106 18 8897 (bag10 62506) = (0,(bag10 62540)) :=
  by decide +kernel
theorem node10_62540 : tree fees back forth 14 18 4458518422738752396316377099 11 8897 (bag10 62540) = (3733,(bag10 64450)) :=
  by decide +kernel
theorem node10_59432 : tree fees back forth 15 17 139328700710586012384886784 10 8897 (bag10 59432) = (17140,(bag10 64450)) :=
  forkL fees back forth (j:=14) (i:=(bag10 59434)) [144, 252, 320, 586, 365] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 59468)) (x:=0) (y:=17140) node10_59434
   (chain _ (t:=(bag10 59502)) (x:=0) (y:=17140) node10_59468
   (chain _ (t:=(bag10 62506)) (x:=13407) (y:=3733) node10_59502
   (chain _ (t:=(bag10 62540)) (x:=0) (y:=3733) node10_62506
   (chain _ (t:=(bag10 64450)) (x:=3733) (y:=0) node10_62540
   (noneLeft _ (bag10 64450)))))))
theorem node10_64450 : tree fees back forth 15 17 13600415470664578215444480 10 4468 (bag10 64450) = (11176,(bag10 66426)) :=
  by decide +kernel
end PowerEight.Fan.Lane.Weave.Num
