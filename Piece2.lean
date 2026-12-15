import Piece1
namespace PowerEight.Fan.Lane.Weave.Num
set_option maxRecDepth 32000
set_option maxHeartbeats 250000000
theorem node10_13920 : tree fees back forth 11 21 131835662423735857755657133359104 10 4437 (bag10 13920) = (13888,(bag10 14482)) :=
  by decide +kernel
theorem node10_14482 : tree fees back forth 11 21 101412048018258352119736256430080 10 6580 (bag10 14482) = (13888,(bag10 15044)) :=
  by decide +kernel
theorem node10_6900 : tree fees back forth 12 20 0 10 10 (bag10 6900) = (137197,(bag10 15044)) :=
  forkR fees back forth (j:=11) (i:=(bag10 6902)) [91412, 110520, 320, 141997, 210570] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 7086)) (x:=355) (y:=136842) node10_6902
   (chain _ (t:=(bag10 7270)) (x:=355) (y:=136487) node10_7086
   (chain _ (t:=(bag10 13920)) (x:=108711) (y:=27776) node10_7270
   (chain _ (t:=(bag10 14482)) (x:=13888) (y:=13888) node10_13920
   (chain _ (t:=(bag10 15044)) (x:=13888) (y:=0) node10_14482
   (noneLeft _ (bag10 15044)))))))
theorem node10_15044 : tree fees back forth 12 20 4119864450741745554864285417472 10 4437 (bag10 15044) = (14990,(bag10 16394)) :=
  by decide +kernel
theorem node10_16394 : tree fees back forth 12 20 3169126500570573503741758013440 10 6580 (bag10 16394) = (14990,(bag10 17744)) :=
  by decide +kernel
theorem node10_6530 : tree fees back forth 13 19 0 10 10 (bag10 6530) = (167887,(bag10 17744)) :=
  forkR fees back forth (j:=12) (i:=(bag10 6532)) [91412, 110520, 320, 141997, 210570] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 6716)) (x:=355) (y:=167532) node10_6532
   (chain _ (t:=(bag10 6900)) (x:=355) (y:=167177) node10_6716
   (chain _ (t:=(bag10 15044)) (x:=137197) (y:=29980) node10_6900
   (chain _ (t:=(bag10 16394)) (x:=14990) (y:=14990) node10_15044
   (chain _ (t:=(bag10 17744)) (x:=14990) (y:=0) node10_16394
   (noneLeft _ (bag10 17744)))))))
theorem node10_17746 : tree fees back forth 12 20 4119864450741745554864285417476 4 4437 (bag10 17746) = (0,(bag10 17780)) :=
  by decide +kernel
theorem node10_17780 : tree fees back forth 12 20 4119864450741745554864285417479 7 4437 (bag10 17780) = (0,(bag10 17814)) :=
  by decide +kernel
theorem node10_17814 : tree fees back forth 12 20 4119864450741745554864285417472 10 4437 (bag10 17814) = (14990,(bag10 19164)) :=
  by decide +kernel
theorem node10_19164 : tree fees back forth 12 20 4119864450741745554864285417490 18 4437 (bag10 19164) = (0,(bag10 19198)) :=
  by decide +kernel
theorem node10_19198 : tree fees back forth 12 20 4119864450741745554864285417483 11 4437 (bag10 19198) = (3495,(bag10 20720)) :=
  by decide +kernel
theorem node10_17744 : tree fees back forth 13 19 128745764085679548589508919296 10 4437 (bag10 17744) = (18485,(bag10 20720)) :=
  forkL fees back forth (j:=12) (i:=(bag10 17746)) [144, 252, 320, 586, 365] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 17780)) (x:=0) (y:=18485) node10_17746
   (chain _ (t:=(bag10 17814)) (x:=0) (y:=18485) node10_17780
   (chain _ (t:=(bag10 19164)) (x:=14990) (y:=3495) node10_17814
   (chain _ (t:=(bag10 19198)) (x:=0) (y:=3495) node10_19164
   (chain _ (t:=(bag10 20720)) (x:=3495) (y:=0) node10_19198
   (noneLeft _ (bag10 20720)))))))
theorem node10_20722 : tree fees back forth 12 20 3169126500570573503741758013444 4 6580 (bag10 20722) = (0,(bag10 20756)) :=
  by decide +kernel
theorem node10_20756 : tree fees back forth 12 20 3169126500570573503741758013447 7 6580 (bag10 20756) = (0,(bag10 20790)) :=
  by decide +kernel
end PowerEight.Fan.Lane.Weave.Num
