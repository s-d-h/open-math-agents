import Piece13
namespace PowerEight.Fan.Lane.Weave.Num
set_option maxRecDepth 32000
set_option maxHeartbeats 250000000
theorem node10_92330 : tree fees back forth 12 20 2951249053656346575359512150027 11 6003 (bag10 92330) = (2734,(bag10 93400)) :=
  by decide +kernel
theorem node10_90534 : tree fees back forth 13 19 92226532926760830479984754688 10 6003 (bag10 90534) = (13407,(bag10 93400)) :=
  forkL fees back forth (j:=12) (i:=(bag10 90536)) [144, 252, 320, 586, 365] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 90570)) (x:=0) (y:=13407) node10_90536
   (chain _ (t:=(bag10 90754)) (x:=256) (y:=13151) node10_90570
   (chain _ (t:=(bag10 92296)) (x:=10417) (y:=2734) node10_90754
   (chain _ (t:=(bag10 92330)) (x:=0) (y:=2734) node10_92296
   (chain _ (t:=(bag10 93400)) (x:=2734) (y:=0) node10_92330
   (noneLeft _ (bag10 93400)))))))
theorem node10_93400 : tree fees back forth 13 19 92226532926760830479984754706 18 6003 (bag10 93400) = (0,(bag10 93434)) :=
  by decide +kernel
theorem node10_93434 : tree fees back forth 13 19 92226532926760830479984754699 11 6003 (bag10 93434) = (0,(bag10 93468)) :=
  by decide +kernel
theorem node10_90464 : tree fees back forth 14 18 2882079153961275952499523584 10 6003 (bag10 90464) = (13407,(bag10 93468)) :=
  forkL fees back forth (j:=13) (i:=(bag10 90466)) [144, 252, 320, 586, 365] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 90500)) (x:=0) (y:=13407) node10_90466
   (chain _ (t:=(bag10 90534)) (x:=0) (y:=13407) node10_90500
   (chain _ (t:=(bag10 93400)) (x:=13407) (y:=0) node10_90534
   (chain _ (t:=(bag10 93434)) (x:=0) (y:=0) node10_93400
   (chain _ (t:=(bag10 93468)) (x:=0) (y:=0) node10_93434
   (noneLeft _ (bag10 93468)))))))
theorem node10_93468 : tree fees back forth 14 18 2882079153961275952499523602 18 6003 (bag10 93468) = (3733,(bag10 95378)) :=
  by decide +kernel
theorem node10_95378 : tree fees back forth 14 18 2882079153961275952499523595 11 6003 (bag10 95378) = (0,(bag10 95412)) :=
  by decide +kernel
theorem node10_90394 : tree fees back forth 15 17 90064973561289873515610112 10 6003 (bag10 90394) = (17140,(bag10 95412)) :=
  forkL fees back forth (j:=14) (i:=(bag10 90396)) [144, 252, 320, 586, 365] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 90430)) (x:=0) (y:=17140) node10_90396
   (chain _ (t:=(bag10 90464)) (x:=0) (y:=17140) node10_90430
   (chain _ (t:=(bag10 93468)) (x:=13407) (y:=3733) node10_90464
   (chain _ (t:=(bag10 95378)) (x:=3733) (y:=0) node10_93468
   (chain _ (t:=(bag10 95412)) (x:=0) (y:=0) node10_95378
   (noneLeft _ (bag10 95412)))))))
theorem node10_95412 : tree fees back forth 15 17 22365127662870639732064256 10 7573 (bag10 95412) = (11176,(bag10 97388)) :=
  by decide +kernel
theorem node10_97388 : tree fees back forth 15 17 215793258801211307685052416 10 127 (bag10 97388) = (378,(bag10 97850)) :=
  by decide +kernel
theorem node10_90392 : tree fees back forth 16 16 3022314549036572936765440 10 6580 (bag10 90392) = (28694,(bag10 97850)) :=
  forkR fees back forth (j:=15) (i:=(bag10 90394)) [192105, 242338, 4086] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 95412)) (x:=17140) (y:=11554) node10_90394
   (chain _ (t:=(bag10 97388)) (x:=11176) (y:=378) node10_95412
   (chain _ (t:=(bag10 97850)) (x:=378) (y:=0) node10_97388
   (noneLeft _ (bag10 97850)))))
theorem node10_97850 : tree fees back forth 16 16 3022314549036572936765458 18 6580 (bag10 97850) = (0,(bag10 97884)) :=
  by decide +kernel
theorem node10_97884 : tree fees back forth 16 16 3022314549036572936765451 11 6580 (bag10 97884) = (1935,(bag10 99100)) :=
  by decide +kernel
theorem node10_90322 : tree fees back forth 17 15 94447329657392904273920 10 6580 (bag10 90322) = (30629,(bag10 99100)) :=
  forkL fees back forth (j:=16) (i:=(bag10 90324)) [144, 252, 320, 586, 365] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 90358)) (x:=0) (y:=30629) node10_90324
   (chain _ (t:=(bag10 90392)) (x:=0) (y:=30629) node10_90358
   (chain _ (t:=(bag10 97850)) (x:=28694) (y:=1935) node10_90392
   (chain _ (t:=(bag10 97884)) (x:=0) (y:=1935) node10_97850
   (chain _ (t:=(bag10 99100)) (x:=1935) (y:=0) node10_97884
   (noneLeft _ (bag10 99100)))))))
theorem node10_99100 : tree fees back forth 17 15 94447329657392904273938 18 6580 (bag10 99100) = (0,(bag10 99134)) :=
  by decide +kernel
end PowerEight.Fan.Lane.Weave.Num
