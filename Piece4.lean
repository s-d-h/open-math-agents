import Piece3
namespace PowerEight.Fan.Lane.Weave.Num
set_option maxRecDepth 32000
set_option maxHeartbeats 250000000
theorem node10_26564 : tree fees back forth 13 19 13926825441960528092615147520 10 4468 (bag10 26564) = (9172,(bag10 28630)) :=
  by decide +kernel
theorem node10_28630 : tree fees back forth 13 19 251611312984753540873246998528 10 7896 (bag10 28630) = (256,(bag10 28814)) :=
  by decide +kernel
theorem node10_23696 : tree fees back forth 14 18 4023305127677485893422153728 10 4437 (bag10 23696) = (22835,(bag10 28814)) :=
  forkR fees back forth (j:=13) (i:=(bag10 23698)) [284718, 142977, 252697] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 26564)) (x:=13407) (y:=9428) node10_23698
   (chain _ (t:=(bag10 28630)) (x:=9172) (y:=256) node10_26564
   (chain _ (t:=(bag10 28814)) (x:=256) (y:=0) node10_28630
   (noneLeft _ (bag10 28814)))))
theorem node10_28818 : tree fees back forth 12 20 2951249053656346575359512150020 4 6003 (bag10 28818) = (0,(bag10 28852)) :=
  by decide +kernel
theorem node10_28852 : tree fees back forth 12 20 2951249053656346575359512150023 7 6003 (bag10 28852) = (256,(bag10 29036)) :=
  by decide +kernel
theorem node10_29036 : tree fees back forth 12 20 2951249053656346575359512150016 10 6003 (bag10 29036) = (10417,(bag10 30578)) :=
  by decide +kernel
theorem node10_30578 : tree fees back forth 12 20 2951249053656346575359512150034 18 6003 (bag10 30578) = (0,(bag10 30612)) :=
  by decide +kernel
theorem node10_30612 : tree fees back forth 12 20 2951249053656346575359512150027 11 6003 (bag10 30612) = (2734,(bag10 31682)) :=
  by decide +kernel
theorem node10_28816 : tree fees back forth 13 19 92226532926760830479984754688 10 6003 (bag10 28816) = (13407,(bag10 31682)) :=
  forkL fees back forth (j:=12) (i:=(bag10 28818)) [144, 252, 320, 586, 365] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 28852)) (x:=0) (y:=13407) node10_28818
   (chain _ (t:=(bag10 29036)) (x:=256) (y:=13151) node10_28852
   (chain _ (t:=(bag10 30578)) (x:=10417) (y:=2734) node10_29036
   (chain _ (t:=(bag10 30612)) (x:=0) (y:=2734) node10_30578
   (chain _ (t:=(bag10 31682)) (x:=2734) (y:=0) node10_30612
   (noneLeft _ (bag10 31682)))))))
theorem node10_31682 : tree fees back forth 13 19 22901890726779535085633798144 10 7573 (bag10 31682) = (9172,(bag10 33748)) :=
  by decide +kernel
end PowerEight.Fan.Lane.Weave.Num
