import Piece19
namespace PowerEight.Fan.Lane.Weave.Num
set_option maxRecDepth 32000
set_option maxHeartbeats 250000000
theorem node10_130594 : tree fees back forth 16 16 2814530423790308547362827 11 6003 (bag10 130594) = (3493,(bag10 133068)) :=
  by decide +kernel
theorem node10_124444 : tree fees back forth 17 15 87954075743447142105088 10 6003 (bag10 124444) = (22260,(bag10 133068)) :=
  forkL fees back forth (j:=16) (i:=(bag10 124446)) [144, 252, 320, 586, 365] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 124480)) (x:=0) (y:=22260) node10_124446
   (chain _ (t:=(bag10 124514)) (x:=0) (y:=22260) node10_124480
   (chain _ (t:=(bag10 130560)) (x:=18767) (y:=3493) node10_124514
   (chain _ (t:=(bag10 130594)) (x:=0) (y:=3493) node10_130560
   (chain _ (t:=(bag10 133068)) (x:=3493) (y:=0) node10_130594
   (noneLeft _ (bag10 133068)))))))
theorem node10_133072 : tree fees back forth 15 17 22157343537624375342662218 587 167 (bag10 133072) = (746,(bag10 133506)) :=
  by decide +kernel
theorem node10_133506 : tree fees back forth 15 17 215585474675965043295650378 587 3006 (bag10 133506) = (1621,(bag10 134418)) :=
  by decide +kernel
theorem node10_134418 : tree fees back forth 15 17 89857189436043609126208074 587 8879 (bag10 134418) = (3848,(bag10 135678)) :=
  by decide +kernel
theorem node10_133070 : tree fees back forth 16 16 2814530423790308547363402 587 6003 (bag10 133070) = (6215,(bag10 135678)) :=
  forkR fees back forth (j:=15) (i:=(bag10 133072)) [5346, 96214, 284137] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 133506)) (x:=746) (y:=5469) node10_133072
   (chain _ (t:=(bag10 134418)) (x:=1621) (y:=3848) node10_133506
   (chain _ (t:=(bag10 135678)) (x:=3848) (y:=0) node10_134418
   (noneLeft _ (bag10 135678)))))
theorem node10_135678 : tree fees back forth 16 16 2814530423790308547363408 594 6003 (bag10 135678) = (2664,(bag10 137032)) :=
  by decide +kernel
theorem node10_137032 : tree fees back forth 16 16 2814530423790308547363412 609 6003 (bag10 137032) = (0,(bag10 137066)) :=
  by decide +kernel
theorem node10_133068 : tree fees back forth 17 15 87954075743447142105106 18 6003 (bag10 133068) = (8879,(bag10 137066)) :=
  forkL fees back forth (j:=16) (i:=(bag10 133070)) [18793, 19010, 19506] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 135678)) (x:=6215) (y:=2664) node10_133070
   (chain _ (t:=(bag10 137032)) (x:=2664) (y:=0) node10_135678
   (chain _ (t:=(bag10 137066)) (x:=0) (y:=0) node10_137032
   (noneLeft _ (bag10 137066)))))
theorem node10_137066 : tree fees back forth 17 15 87954075743447142105099 11 6003 (bag10 137066) = (0,(bag10 137100)) :=
  by decide +kernel
theorem node10_123966 : tree fees back forth 18 14 2748564866982723190784 10 6003 (bag10 123966) = (31794,(bag10 137100)) :=
  forkL fees back forth (j:=17) (i:=(bag10 123968)) [144, 252, 320, 586, 365] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 124410)) (x:=655) (y:=31139) node10_123968
   (chain _ (t:=(bag10 124444)) (x:=0) (y:=31139) node10_124410
   (chain _ (t:=(bag10 133068)) (x:=22260) (y:=8879) node10_124444
   (chain _ (t:=(bag10 137066)) (x:=8879) (y:=0) node10_133068
   (chain _ (t:=(bag10 137100)) (x:=0) (y:=0) node10_137066
   (noneLeft _ (bag10 137100)))))))
theorem node10_137102 : tree fees back forth 17 15 21840944983272109113348 4 7573 (bag10 137102) = (0,(bag10 137136)) :=
  by decide +kernel
theorem node10_137136 : tree fees back forth 17 15 21840944983272109113351 7 7573 (bag10 137136) = (0,(bag10 137170)) :=
  by decide +kernel
theorem node10_137172 : tree fees back forth 16 16 698910239464707491627012 4 7573 (bag10 137172) = (0,(bag10 137206)) :=
  by decide +kernel
theorem node10_137206 : tree fees back forth 16 16 698910239464707491627015 7 7573 (bag10 137206) = (0,(bag10 137240)) :=
  by decide +kernel
end PowerEight.Fan.Lane.Weave.Num
