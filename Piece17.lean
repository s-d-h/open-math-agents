import Piece16
namespace PowerEight.Fan.Lane.Weave.Num
set_option maxRecDepth 32000
set_option maxHeartbeats 250000000
theorem node10_113234 : tree fees back forth 15 17 246139185820131647828263283 439 9965 (bag10 113234) = (1621,(bag10 114146)) :=
  by decide +kernel
theorem node10_114146 : tree fees back forth 15 17 139753713694044280454119795 439 667 (bag10 114146) = (3848,(bag10 115406)) :=
  by decide +kernel
theorem node10_112798 : tree fees back forth 16 16 4354021897205812887028083 439 8897 (bag10 112798) = (6215,(bag10 115406)) :=
  forkR fees back forth (j:=15) (i:=(bag10 112800)) [209185, 318905, 21358] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 113234)) (x:=746) (y:=5469) node10_112800
   (chain _ (t:=(bag10 114146)) (x:=1621) (y:=3848) node10_113234
   (chain _ (t:=(bag10 115406)) (x:=3848) (y:=0) node10_114146
   (noneLeft _ (bag10 115406)))))
theorem node10_115406 : tree fees back forth 16 16 4354021897205812887028072 362 8897 (bag10 115406) = (2664,(bag10 116760)) :=
  by decide +kernel
theorem node10_116760 : tree fees back forth 16 16 4354021897205812887028079 466 8897 (bag10 116760) = (0,(bag10 116794)) :=
  by decide +kernel
theorem node10_112796 : tree fees back forth 17 15 136063184287681652719627 11 8897 (bag10 112796) = (8879,(bag10 116794)) :=
  forkL fees back forth (j:=16) (i:=(bag10 112798)) [14062, 11585, 14941] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 115406)) (x:=6215) (y:=2664) node10_112798
   (chain _ (t:=(bag10 116760)) (x:=2664) (y:=0) node10_115406
   (chain _ (t:=(bag10 116794)) (x:=0) (y:=0) node10_116760
   (noneLeft _ (bag10 116794)))))
theorem node10_103590 : tree fees back forth 18 14 4251974508990051647488 10 8897 (bag10 103590) = (31764,(bag10 116794)) :=
  forkL fees back forth (j:=17) (i:=(bag10 103592)) [144, 252, 320, 586, 365] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 103626)) (x:=0) (y:=31764) node10_103592
   (chain _ (t:=(bag10 104138)) (x:=625) (y:=31139) node10_103626
   (chain _ (t:=(bag10 112762)) (x:=22260) (y:=8879) node10_104138
   (chain _ (t:=(bag10 112796)) (x:=0) (y:=8879) node10_112762
   (chain _ (t:=(bag10 116794)) (x:=8879) (y:=0) node10_112796
   (noneLeft _ (bag10 116794)))))))
theorem node10_116796 : tree fees back forth 17 15 13281655733070877163524 4 4468 (bag10 116796) = (0,(bag10 116830)) :=
  by decide +kernel
theorem node10_116830 : tree fees back forth 17 15 13281655733070877163527 7 4468 (bag10 116830) = (0,(bag10 116864)) :=
  by decide +kernel
theorem node10_116866 : tree fees back forth 16 16 425012983458268069232644 4 4468 (bag10 116866) = (0,(bag10 116900)) :=
  by decide +kernel
theorem node10_116900 : tree fees back forth 16 16 425012983458268069232647 7 4468 (bag10 116900) = (0,(bag10 116934)) :=
  by decide +kernel
theorem node10_116934 : tree fees back forth 16 16 425012983458268069232640 10 4468 (bag10 116934) = (11176,(bag10 119048)) :=
  by decide +kernel
end PowerEight.Fan.Lane.Weave.Num
