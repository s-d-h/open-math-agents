import Piece5
namespace PowerEight.Fan.Lane.Weave.Num
set_option maxRecDepth 32000
set_option maxHeartbeats 250000000
theorem node10_39480 : tree fees back forth 12 20 2951249053656346575359512150016 10 6003 (bag10 39480) = (10417,(bag10 41022)) :=
  by decide +kernel
theorem node10_41022 : tree fees back forth 12 20 2951249053656346575359512150034 18 6003 (bag10 41022) = (0,(bag10 41056)) :=
  by decide +kernel
theorem node10_41056 : tree fees back forth 12 20 2951249053656346575359512150027 11 6003 (bag10 41056) = (2734,(bag10 42126)) :=
  by decide +kernel
theorem node10_39260 : tree fees back forth 13 19 92226532926760830479984754688 10 6003 (bag10 39260) = (13407,(bag10 42126)) :=
  forkL fees back forth (j:=12) (i:=(bag10 39262)) [144, 252, 320, 586, 365] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 39296)) (x:=0) (y:=13407) node10_39262
   (chain _ (t:=(bag10 39480)) (x:=256) (y:=13151) node10_39296
   (chain _ (t:=(bag10 41022)) (x:=10417) (y:=2734) node10_39480
   (chain _ (t:=(bag10 41056)) (x:=0) (y:=2734) node10_41022
   (chain _ (t:=(bag10 42126)) (x:=2734) (y:=0) node10_41056
   (noneLeft _ (bag10 42126)))))))
theorem node10_42126 : tree fees back forth 13 19 22901890726779535085633798144 10 7573 (bag10 42126) = (9172,(bag10 44192)) :=
  by decide +kernel
theorem node10_44192 : tree fees back forth 13 19 220972297012440379069493673984 10 127 (bag10 44192) = (256,(bag10 44376)) :=
  by decide +kernel
theorem node10_39258 : tree fees back forth 14 18 3094850098213450687247810560 10 6580 (bag10 39258) = (22835,(bag10 44376)) :=
  forkR fees back forth (j:=13) (i:=(bag10 39260)) [192105, 242338, 4086] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 42126)) (x:=13407) (y:=9428) node10_39260
   (chain _ (t:=(bag10 44192)) (x:=9172) (y:=256) node10_42126
   (chain _ (t:=(bag10 44376)) (x:=256) (y:=0) node10_44192
   (noneLeft _ (bag10 44376)))))
theorem node10_44376 : tree fees back forth 14 18 3094850098213450687247810578 18 6580 (bag10 44376) = (0,(bag10 44410)) :=
  by decide +kernel
theorem node10_44410 : tree fees back forth 14 18 3094850098213450687247810571 11 6580 (bag10 44410) = (0,(bag10 44444)) :=
  by decide +kernel
theorem node10_39188 : tree fees back forth 15 17 96714065569170333976494080 10 6580 (bag10 39188) = (22835,(bag10 44444)) :=
  forkL fees back forth (j:=14) (i:=(bag10 39190)) [144, 252, 320, 586, 365] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 39224)) (x:=0) (y:=22835) node10_39190
   (chain _ (t:=(bag10 39258)) (x:=0) (y:=22835) node10_39224
   (chain _ (t:=(bag10 44376)) (x:=22835) (y:=0) node10_39258
   (chain _ (t:=(bag10 44410)) (x:=0) (y:=0) node10_44376
   (chain _ (t:=(bag10 44444)) (x:=0) (y:=0) node10_44410
   (noneLeft _ (bag10 44444)))))))
theorem node10_5140 : tree fees back forth 16 16 0 10 10 (bag10 5140) = (298975,(bag10 44444)) :=
  forkR fees back forth (j:=15) (i:=(bag10 5142)) [91412, 110520, 320, 141997, 210570] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 5466)) (x:=538) (y:=298437) node10_5142
   (chain _ (t:=(bag10 5790)) (x:=538) (y:=297899) node10_5466
   (chain _ (t:=(bag10 33932)) (x:=252229) (y:=45670) node10_5790
   (chain _ (t:=(bag10 39188)) (x:=22835) (y:=22835) node10_33932
   (chain _ (t:=(bag10 44444)) (x:=22835) (y:=0) node10_39188
   (noneLeft _ (bag10 44444)))))))
theorem node10_44448 : tree fees back forth 14 18 4458518422738752396316377092 4 8897 (bag10 44448) = (0,(bag10 44482)) :=
  by decide +kernel
theorem node10_44482 : tree fees back forth 14 18 4458518422738752396316377095 7 8897 (bag10 44482) = (0,(bag10 44516)) :=
  by decide +kernel
theorem node10_44518 : tree fees back forth 13 19 142672589527640076682124066820 4 8897 (bag10 44518) = (0,(bag10 44552)) :=
  by decide +kernel
theorem node10_44552 : tree fees back forth 13 19 142672589527640076682124066823 7 8897 (bag10 44552) = (0,(bag10 44586)) :=
  by decide +kernel
theorem node10_44588 : tree fees back forth 12 20 4565522864884482453827970138116 4 8897 (bag10 44588) = (256,(bag10 44772)) :=
  by decide +kernel
theorem node10_44772 : tree fees back forth 12 20 4565522864884482453827970138119 7 8897 (bag10 44772) = (0,(bag10 44806)) :=
  by decide +kernel
theorem node10_44806 : tree fees back forth 12 20 4565522864884482453827970138112 10 8897 (bag10 44806) = (10417,(bag10 46348)) :=
  by decide +kernel
end PowerEight.Fan.Lane.Weave.Num
