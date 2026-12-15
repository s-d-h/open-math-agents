import Piece17
namespace PowerEight.Fan.Lane.Weave.Num
set_option maxRecDepth 32000
set_option maxHeartbeats 250000000
theorem node10_119048 : tree fees back forth 16 16 425012983458268069232658 18 4468 (bag10 119048) = (3464,(bag10 120992)) :=
  by decide +kernel
theorem node10_120992 : tree fees back forth 16 16 425012983458268069232651 11 4468 (bag10 120992) = (0,(bag10 121026)) :=
  by decide +kernel
theorem node10_116864 : tree fees back forth 17 15 13281655733070877163520 10 4468 (bag10 116864) = (14640,(bag10 121026)) :=
  forkL fees back forth (j:=16) (i:=(bag10 116866)) [144, 252, 320, 586, 365] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 116900)) (x:=0) (y:=14640) node10_116866
   (chain _ (t:=(bag10 116934)) (x:=0) (y:=14640) node10_116900
   (chain _ (t:=(bag10 119048)) (x:=11176) (y:=3464) node10_116934
   (chain _ (t:=(bag10 120992)) (x:=3464) (y:=0) node10_119048
   (chain _ (t:=(bag10 121026)) (x:=0) (y:=0) node10_120992
   (noneLeft _ (bag10 121026)))))))
theorem node10_121026 : tree fees back forth 17 15 13281655733070877163538 18 4468 (bag10 121026) = (0,(bag10 121060)) :=
  by decide +kernel
theorem node10_121060 : tree fees back forth 17 15 13281655733070877163531 11 4468 (bag10 121060) = (4161,(bag10 123592)) :=
  by decide +kernel
theorem node10_116794 : tree fees back forth 18 14 415051741658464911360 10 4468 (bag10 116794) = (18801,(bag10 123592)) :=
  forkL fees back forth (j:=17) (i:=(bag10 116796)) [144, 252, 320, 586, 365] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 116830)) (x:=0) (y:=18801) node10_116796
   (chain _ (t:=(bag10 116864)) (x:=0) (y:=18801) node10_116830
   (chain _ (t:=(bag10 121026)) (x:=14640) (y:=4161) node10_116864
   (chain _ (t:=(bag10 121060)) (x:=0) (y:=4161) node10_121026
   (chain _ (t:=(bag10 123592)) (x:=4161) (y:=0) node10_121060
   (noneLeft _ (bag10 123592)))))))
theorem node10_123592 : tree fees back forth 18 14 7498601465962932731904 10 7896 (bag10 123592) = (980,(bag10 123964)) :=
  by decide +kernel
theorem node10_103588 : tree fees back forth 19 13 119903836479112085504 10 4437 (bag10 103588) = (51545,(bag10 123964)) :=
  forkR fees back forth (j:=18) (i:=(bag10 103590)) [284718, 142977, 252697] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 116794)) (x:=31764) (y:=19781) node10_103590
   (chain _ (t:=(bag10 123592)) (x:=18801) (y:=980) node10_116794
   (chain _ (t:=(bag10 123964)) (x:=980) (y:=0) node10_123592
   (noneLeft _ (bag10 123964)))))
theorem node10_123968 : tree fees back forth 17 15 87954075743447142105092 4 6003 (bag10 123968) = (655,(bag10 124410)) :=
  by decide +kernel
theorem node10_124410 : tree fees back forth 17 15 87954075743447142105095 7 6003 (bag10 124410) = (0,(bag10 124444)) :=
  by decide +kernel
theorem node10_124446 : tree fees back forth 16 16 2814530423790308547362820 4 6003 (bag10 124446) = (0,(bag10 124480)) :=
  by decide +kernel
theorem node10_124480 : tree fees back forth 16 16 2814530423790308547362823 7 6003 (bag10 124480) = (0,(bag10 124514)) :=
  by decide +kernel
theorem node10_124516 : tree fees back forth 15 17 90064973561289873515610116 4 6003 (bag10 124516) = (0,(bag10 124550)) :=
  by decide +kernel
theorem node10_124550 : tree fees back forth 15 17 90064973561289873515610119 7 6003 (bag10 124550) = (0,(bag10 124584)) :=
  by decide +kernel
theorem node10_124586 : tree fees back forth 14 18 2882079153961275952499523588 4 6003 (bag10 124586) = (0,(bag10 124620)) :=
  by decide +kernel
theorem node10_124620 : tree fees back forth 14 18 2882079153961275952499523591 7 6003 (bag10 124620) = (0,(bag10 124654)) :=
  by decide +kernel
theorem node10_124656 : tree fees back forth 13 19 92226532926760830479984754692 4 6003 (bag10 124656) = (0,(bag10 124690)) :=
  by decide +kernel
theorem node10_124690 : tree fees back forth 13 19 92226532926760830479984754695 7 6003 (bag10 124690) = (0,(bag10 124724)) :=
  by decide +kernel
theorem node10_124726 : tree fees back forth 12 20 2951249053656346575359512150020 4 6003 (bag10 124726) = (0,(bag10 124760)) :=
  by decide +kernel
theorem node10_124760 : tree fees back forth 12 20 2951249053656346575359512150023 7 6003 (bag10 124760) = (256,(bag10 124944)) :=
  by decide +kernel
end PowerEight.Fan.Lane.Weave.Num
