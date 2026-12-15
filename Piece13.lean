import Piece12
namespace PowerEight.Fan.Lane.Weave.Num
set_option maxRecDepth 32000
set_option maxHeartbeats 250000000
theorem node10_85766 : tree fees back forth 16 16 4354021897205812887027730 18 8897 (bag10 85766) = (3493,(bag10 88240)) :=
  by decide +kernel
theorem node10_88240 : tree fees back forth 16 16 425012983458268069232658 18 4468 (bag10 88240) = (3464,(bag10 90184)) :=
  by decide +kernel
theorem node10_90184 : tree fees back forth 16 16 7678567901146043117469714 18 7896 (bag10 90184) = (0,(bag10 90218)) :=
  by decide +kernel
theorem node10_85764 : tree fees back forth 17 15 122781528554610775556114 18 4437 (bag10 85764) = (6957,(bag10 90218)) :=
  forkR fees back forth (j:=16) (i:=(bag10 85766)) [284718, 142977, 252697] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 88240)) (x:=3493) (y:=3464) node10_85766
   (chain _ (t:=(bag10 90184)) (x:=3464) (y:=0) node10_88240
   (chain _ (t:=(bag10 90218)) (x:=0) (y:=0) node10_90184
   (noneLeft _ (bag10 90218)))))
theorem node10_90218 : tree fees back forth 17 15 122781528554610775556107 11 4437 (bag10 90218) = (0,(bag10 90252)) :=
  by decide +kernel
theorem node10_76916 : tree fees back forth 18 14 3836922767331586736128 10 4437 (bag10 76916) = (37586,(bag10 90252)) :=
  forkL fees back forth (j:=17) (i:=(bag10 76918)) [144, 252, 320, 586, 365] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 76952)) (x:=0) (y:=37586) node10_76918
   (chain _ (t:=(bag10 76986)) (x:=0) (y:=37586) node10_76952
   (chain _ (t:=(bag10 85764)) (x:=30629) (y:=6957) node10_76986
   (chain _ (t:=(bag10 90218)) (x:=6957) (y:=0) node10_85764
   (chain _ (t:=(bag10 90252)) (x:=0) (y:=0) node10_90218
   (noneLeft _ (bag10 90252)))))))
theorem node10_90254 : tree fees back forth 17 15 94447329657392904273924 4 6580 (bag10 90254) = (0,(bag10 90288)) :=
  by decide +kernel
theorem node10_90288 : tree fees back forth 17 15 94447329657392904273927 7 6580 (bag10 90288) = (0,(bag10 90322)) :=
  by decide +kernel
theorem node10_90324 : tree fees back forth 16 16 3022314549036572936765444 4 6580 (bag10 90324) = (0,(bag10 90358)) :=
  by decide +kernel
theorem node10_90358 : tree fees back forth 16 16 3022314549036572936765447 7 6580 (bag10 90358) = (0,(bag10 90392)) :=
  by decide +kernel
theorem node10_90396 : tree fees back forth 14 18 2882079153961275952499523588 4 6003 (bag10 90396) = (0,(bag10 90430)) :=
  by decide +kernel
theorem node10_90430 : tree fees back forth 14 18 2882079153961275952499523591 7 6003 (bag10 90430) = (0,(bag10 90464)) :=
  by decide +kernel
theorem node10_90466 : tree fees back forth 13 19 92226532926760830479984754692 4 6003 (bag10 90466) = (0,(bag10 90500)) :=
  by decide +kernel
theorem node10_90500 : tree fees back forth 13 19 92226532926760830479984754695 7 6003 (bag10 90500) = (0,(bag10 90534)) :=
  by decide +kernel
theorem node10_90536 : tree fees back forth 12 20 2951249053656346575359512150020 4 6003 (bag10 90536) = (0,(bag10 90570)) :=
  by decide +kernel
theorem node10_90570 : tree fees back forth 12 20 2951249053656346575359512150023 7 6003 (bag10 90570) = (256,(bag10 90754)) :=
  by decide +kernel
theorem node10_90754 : tree fees back forth 12 20 2951249053656346575359512150016 10 6003 (bag10 90754) = (10417,(bag10 92296)) :=
  by decide +kernel
theorem node10_92296 : tree fees back forth 12 20 2951249053656346575359512150034 18 6003 (bag10 92296) = (0,(bag10 92330)) :=
  by decide +kernel
end PowerEight.Fan.Lane.Weave.Num
