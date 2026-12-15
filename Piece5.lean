import Piece4
namespace PowerEight.Fan.Lane.Weave.Num
set_option maxRecDepth 32000
set_option maxHeartbeats 250000000
theorem node10_33748 : tree fees back forth 13 19 220972297012440379069493673984 10 127 (bag10 33748) = (256,(bag10 33932)) :=
  by decide +kernel
theorem node10_28814 : tree fees back forth 14 18 3094850098213450687247810560 10 6580 (bag10 28814) = (22835,(bag10 33932)) :=
  forkR fees back forth (j:=13) (i:=(bag10 28816)) [192105, 242338, 4086] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 31682)) (x:=13407) (y:=9428) node10_28816
   (chain _ (t:=(bag10 33748)) (x:=9172) (y:=256) node10_31682
   (chain _ (t:=(bag10 33932)) (x:=256) (y:=0) node10_33748
   (noneLeft _ (bag10 33932)))))
theorem node10_5790 : tree fees back forth 15 17 0 10 10 (bag10 5790) = (252229,(bag10 33932)) :=
  forkR fees back forth (j:=14) (i:=(bag10 5792)) [91412, 110520, 320, 141997, 210570] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 5976)) (x:=496) (y:=251733) node10_5792
   (chain _ (t:=(bag10 6160)) (x:=496) (y:=251237) node10_5976
   (chain _ (t:=(bag10 23696)) (x:=205567) (y:=45670) node10_6160
   (chain _ (t:=(bag10 28814)) (x:=22835) (y:=22835) node10_23696
   (chain _ (t:=(bag10 33932)) (x:=22835) (y:=0) node10_28814
   (noneLeft _ (bag10 33932)))))))
theorem node10_33934 : tree fees back forth 14 18 4023305127677485893422153732 4 4437 (bag10 33934) = (0,(bag10 33968)) :=
  by decide +kernel
theorem node10_33968 : tree fees back forth 14 18 4023305127677485893422153735 7 4437 (bag10 33968) = (0,(bag10 34002)) :=
  by decide +kernel
theorem node10_34006 : tree fees back forth 12 20 4565522864884482453827970138116 4 8897 (bag10 34006) = (256,(bag10 34190)) :=
  by decide +kernel
theorem node10_34190 : tree fees back forth 12 20 4565522864884482453827970138119 7 8897 (bag10 34190) = (0,(bag10 34224)) :=
  by decide +kernel
theorem node10_34224 : tree fees back forth 12 20 4565522864884482453827970138112 10 8897 (bag10 34224) = (10417,(bag10 35766)) :=
  by decide +kernel
theorem node10_35766 : tree fees back forth 12 20 4565522864884482453827970138130 18 8897 (bag10 35766) = (2734,(bag10 36836)) :=
  by decide +kernel
theorem node10_36836 : tree fees back forth 12 20 4565522864884482453827970138123 11 8897 (bag10 36836) = (0,(bag10 36870)) :=
  by decide +kernel
theorem node10_34004 : tree fees back forth 13 19 142672589527640076682124066816 10 8897 (bag10 34004) = (13407,(bag10 36870)) :=
  forkL fees back forth (j:=12) (i:=(bag10 34006)) [144, 252, 320, 586, 365] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 34190)) (x:=256) (y:=13151) node10_34006
   (chain _ (t:=(bag10 34224)) (x:=0) (y:=13151) node10_34190
   (chain _ (t:=(bag10 35766)) (x:=10417) (y:=2734) node10_34224
   (chain _ (t:=(bag10 36836)) (x:=2734) (y:=0) node10_35766
   (chain _ (t:=(bag10 36870)) (x:=0) (y:=0) node10_36836
   (noneLeft _ (bag10 36870)))))))
theorem node10_36870 : tree fees back forth 13 19 13926825441960528092615147520 10 4468 (bag10 36870) = (9172,(bag10 38936)) :=
  by decide +kernel
theorem node10_38936 : tree fees back forth 13 19 251611312984753540873246998528 10 7896 (bag10 38936) = (256,(bag10 39120)) :=
  by decide +kernel
theorem node10_34002 : tree fees back forth 14 18 4023305127677485893422153728 10 4437 (bag10 34002) = (22835,(bag10 39120)) :=
  forkR fees back forth (j:=13) (i:=(bag10 34004)) [284718, 142977, 252697] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 36870)) (x:=13407) (y:=9428) node10_34004
   (chain _ (t:=(bag10 38936)) (x:=9172) (y:=256) node10_36870
   (chain _ (t:=(bag10 39120)) (x:=256) (y:=0) node10_38936
   (noneLeft _ (bag10 39120)))))
theorem node10_39120 : tree fees back forth 14 18 4023305127677485893422153746 18 4437 (bag10 39120) = (0,(bag10 39154)) :=
  by decide +kernel
theorem node10_39154 : tree fees back forth 14 18 4023305127677485893422153739 11 4437 (bag10 39154) = (0,(bag10 39188)) :=
  by decide +kernel
theorem node10_33932 : tree fees back forth 15 17 125728285239921434169442304 10 4437 (bag10 33932) = (22835,(bag10 39188)) :=
  forkL fees back forth (j:=14) (i:=(bag10 33934)) [144, 252, 320, 586, 365] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 33968)) (x:=0) (y:=22835) node10_33934
   (chain _ (t:=(bag10 34002)) (x:=0) (y:=22835) node10_33968
   (chain _ (t:=(bag10 39120)) (x:=22835) (y:=0) node10_34002
   (chain _ (t:=(bag10 39154)) (x:=0) (y:=0) node10_39120
   (chain _ (t:=(bag10 39188)) (x:=0) (y:=0) node10_39154
   (noneLeft _ (bag10 39188)))))))
theorem node10_39190 : tree fees back forth 14 18 3094850098213450687247810564 4 6580 (bag10 39190) = (0,(bag10 39224)) :=
  by decide +kernel
theorem node10_39224 : tree fees back forth 14 18 3094850098213450687247810567 7 6580 (bag10 39224) = (0,(bag10 39258)) :=
  by decide +kernel
theorem node10_39262 : tree fees back forth 12 20 2951249053656346575359512150020 4 6003 (bag10 39262) = (0,(bag10 39296)) :=
  by decide +kernel
theorem node10_39296 : tree fees back forth 12 20 2951249053656346575359512150023 7 6003 (bag10 39296) = (256,(bag10 39480)) :=
  by decide +kernel
end PowerEight.Fan.Lane.Weave.Num
