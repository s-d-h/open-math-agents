import Piece2
namespace PowerEight.Fan.Lane.Weave.Num
set_option maxRecDepth 32000
set_option maxHeartbeats 250000000
theorem node10_20790 : tree fees back forth 12 20 3169126500570573503741758013440 10 6580 (bag10 20790) = (14990,(bag10 22140)) :=
  by decide +kernel
theorem node10_22140 : tree fees back forth 12 20 3169126500570573503741758013458 18 6580 (bag10 22140) = (3495,(bag10 23662)) :=
  by decide +kernel
theorem node10_23662 : tree fees back forth 12 20 3169126500570573503741758013451 11 6580 (bag10 23662) = (0,(bag10 23696)) :=
  by decide +kernel
theorem node10_20720 : tree fees back forth 13 19 99035203142830421991929937920 10 6580 (bag10 20720) = (18485,(bag10 23696)) :=
  forkL fees back forth (j:=12) (i:=(bag10 20722)) [144, 252, 320, 586, 365] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 20756)) (x:=0) (y:=18485) node10_20722
   (chain _ (t:=(bag10 20790)) (x:=0) (y:=18485) node10_20756
   (chain _ (t:=(bag10 22140)) (x:=14990) (y:=3495) node10_20790
   (chain _ (t:=(bag10 23662)) (x:=3495) (y:=0) node10_22140
   (chain _ (t:=(bag10 23696)) (x:=0) (y:=0) node10_23662
   (noneLeft _ (bag10 23696)))))))
theorem node10_6160 : tree fees back forth 14 18 0 10 10 (bag10 6160) = (205567,(bag10 23696)) :=
  forkR fees back forth (j:=13) (i:=(bag10 6162)) [91412, 110520, 320, 141997, 210570] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 6346)) (x:=355) (y:=205212) node10_6162
   (chain _ (t:=(bag10 6530)) (x:=355) (y:=204857) node10_6346
   (chain _ (t:=(bag10 17744)) (x:=167887) (y:=36970) node10_6530
   (chain _ (t:=(bag10 20720)) (x:=18485) (y:=18485) node10_17744
   (chain _ (t:=(bag10 23696)) (x:=18485) (y:=0) node10_20720
   (noneLeft _ (bag10 23696)))))))
theorem node10_23700 : tree fees back forth 12 20 4565522864884482453827970138116 4 8897 (bag10 23700) = (256,(bag10 23884)) :=
  by decide +kernel
theorem node10_23884 : tree fees back forth 12 20 4565522864884482453827970138119 7 8897 (bag10 23884) = (0,(bag10 23918)) :=
  by decide +kernel
theorem node10_23918 : tree fees back forth 12 20 4565522864884482453827970138112 10 8897 (bag10 23918) = (10417,(bag10 25460)) :=
  by decide +kernel
theorem node10_25460 : tree fees back forth 12 20 4565522864884482453827970138130 18 8897 (bag10 25460) = (2734,(bag10 26530)) :=
  by decide +kernel
theorem node10_26530 : tree fees back forth 12 20 4565522864884482453827970138123 11 8897 (bag10 26530) = (0,(bag10 26564)) :=
  by decide +kernel
theorem node10_23698 : tree fees back forth 13 19 142672589527640076682124066816 10 8897 (bag10 23698) = (13407,(bag10 26564)) :=
  forkL fees back forth (j:=12) (i:=(bag10 23700)) [144, 252, 320, 586, 365] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 23884)) (x:=256) (y:=13151) node10_23700
   (chain _ (t:=(bag10 23918)) (x:=0) (y:=13151) node10_23884
   (chain _ (t:=(bag10 25460)) (x:=10417) (y:=2734) node10_23918
   (chain _ (t:=(bag10 26530)) (x:=2734) (y:=0) node10_25460
   (chain _ (t:=(bag10 26564)) (x:=0) (y:=0) node10_26530
   (noneLeft _ (bag10 26564)))))))
end PowerEight.Fan.Lane.Weave.Num
