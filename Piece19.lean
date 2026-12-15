import Piece18
namespace PowerEight.Fan.Lane.Weave.Num
set_option maxRecDepth 32000
set_option maxHeartbeats 250000000
theorem node10_124944 : tree fees back forth 12 20 2951249053656346575359512150016 10 6003 (bag10 124944) = (10417,(bag10 126486)) :=
  by decide +kernel
theorem node10_126486 : tree fees back forth 12 20 2951249053656346575359512150034 18 6003 (bag10 126486) = (0,(bag10 126520)) :=
  by decide +kernel
theorem node10_126520 : tree fees back forth 12 20 2951249053656346575359512150027 11 6003 (bag10 126520) = (2734,(bag10 127590)) :=
  by decide +kernel
theorem node10_124724 : tree fees back forth 13 19 92226532926760830479984754688 10 6003 (bag10 124724) = (13407,(bag10 127590)) :=
  forkL fees back forth (j:=12) (i:=(bag10 124726)) [144, 252, 320, 586, 365] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 124760)) (x:=0) (y:=13407) node10_124726
   (chain _ (t:=(bag10 124944)) (x:=256) (y:=13151) node10_124760
   (chain _ (t:=(bag10 126486)) (x:=10417) (y:=2734) node10_124944
   (chain _ (t:=(bag10 126520)) (x:=0) (y:=2734) node10_126486
   (chain _ (t:=(bag10 127590)) (x:=2734) (y:=0) node10_126520
   (noneLeft _ (bag10 127590)))))))
theorem node10_127590 : tree fees back forth 13 19 92226532926760830479984754706 18 6003 (bag10 127590) = (0,(bag10 127624)) :=
  by decide +kernel
theorem node10_127624 : tree fees back forth 13 19 92226532926760830479984754699 11 6003 (bag10 127624) = (0,(bag10 127658)) :=
  by decide +kernel
theorem node10_124654 : tree fees back forth 14 18 2882079153961275952499523584 10 6003 (bag10 124654) = (13407,(bag10 127658)) :=
  forkL fees back forth (j:=13) (i:=(bag10 124656)) [144, 252, 320, 586, 365] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 124690)) (x:=0) (y:=13407) node10_124656
   (chain _ (t:=(bag10 124724)) (x:=0) (y:=13407) node10_124690
   (chain _ (t:=(bag10 127590)) (x:=13407) (y:=0) node10_124724
   (chain _ (t:=(bag10 127624)) (x:=0) (y:=0) node10_127590
   (chain _ (t:=(bag10 127658)) (x:=0) (y:=0) node10_127624
   (noneLeft _ (bag10 127658)))))))
theorem node10_127658 : tree fees back forth 14 18 2882079153961275952499523602 18 6003 (bag10 127658) = (3733,(bag10 129568)) :=
  by decide +kernel
theorem node10_129568 : tree fees back forth 14 18 2882079153961275952499523595 11 6003 (bag10 129568) = (0,(bag10 129602)) :=
  by decide +kernel
theorem node10_124584 : tree fees back forth 15 17 90064973561289873515610112 10 6003 (bag10 124584) = (17140,(bag10 129602)) :=
  forkL fees back forth (j:=14) (i:=(bag10 124586)) [144, 252, 320, 586, 365] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 124620)) (x:=0) (y:=17140) node10_124586
   (chain _ (t:=(bag10 124654)) (x:=0) (y:=17140) node10_124620
   (chain _ (t:=(bag10 127658)) (x:=13407) (y:=3733) node10_124654
   (chain _ (t:=(bag10 129568)) (x:=3733) (y:=0) node10_127658
   (chain _ (t:=(bag10 129602)) (x:=0) (y:=0) node10_129568
   (noneLeft _ (bag10 129602)))))))
theorem node10_129602 : tree fees back forth 15 17 90064973561289873515610130 18 6003 (bag10 129602) = (0,(bag10 129636)) :=
  by decide +kernel
theorem node10_129636 : tree fees back forth 15 17 90064973561289873515610123 11 6003 (bag10 129636) = (1627,(bag10 130560)) :=
  by decide +kernel
theorem node10_124514 : tree fees back forth 16 16 2814530423790308547362816 10 6003 (bag10 124514) = (18767,(bag10 130560)) :=
  forkL fees back forth (j:=15) (i:=(bag10 124516)) [144, 252, 320, 586, 365] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 124550)) (x:=0) (y:=18767) node10_124516
   (chain _ (t:=(bag10 124584)) (x:=0) (y:=18767) node10_124550
   (chain _ (t:=(bag10 129602)) (x:=17140) (y:=1627) node10_124584
   (chain _ (t:=(bag10 129636)) (x:=0) (y:=1627) node10_129602
   (chain _ (t:=(bag10 130560)) (x:=1627) (y:=0) node10_129636
   (noneLeft _ (bag10 130560)))))))
theorem node10_130560 : tree fees back forth 16 16 2814530423790308547362834 18 6003 (bag10 130560) = (0,(bag10 130594)) :=
  by decide +kernel
end PowerEight.Fan.Lane.Weave.Num
