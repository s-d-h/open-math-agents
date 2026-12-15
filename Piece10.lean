import Piece9
namespace PowerEight.Fan.Lane.Weave.Num
set_option maxRecDepth 32000
set_option maxHeartbeats 250000000
theorem node10_66426 : tree fees back forth 15 17 245714172836673379759030272 10 7896 (bag10 66426) = (378,(bag10 66888)) :=
  by decide +kernel
theorem node10_59430 : tree fees back forth 16 16 3929008913747544817795072 10 4437 (bag10 59430) = (28694,(bag10 66888)) :=
  forkR fees back forth (j:=15) (i:=(bag10 59432)) [284718, 142977, 252697] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 64450)) (x:=17140) (y:=11554) node10_59432
   (chain _ (t:=(bag10 66426)) (x:=11176) (y:=378) node10_64450
   (chain _ (t:=(bag10 66888)) (x:=378) (y:=0) node10_66426
   (noneLeft _ (bag10 66888)))))
theorem node10_66888 : tree fees back forth 16 16 3929008913747544817795090 18 4437 (bag10 66888) = (1935,(bag10 68104)) :=
  by decide +kernel
theorem node10_68104 : tree fees back forth 16 16 3929008913747544817795083 11 4437 (bag10 68104) = (0,(bag10 68138)) :=
  by decide +kernel
theorem node10_59360 : tree fees back forth 17 15 122781528554610775556096 10 4437 (bag10 59360) = (30629,(bag10 68138)) :=
  forkL fees back forth (j:=16) (i:=(bag10 59362)) [144, 252, 320, 586, 365] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 59396)) (x:=0) (y:=30629) node10_59362
   (chain _ (t:=(bag10 59430)) (x:=0) (y:=30629) node10_59396
   (chain _ (t:=(bag10 66888)) (x:=28694) (y:=1935) node10_59430
   (chain _ (t:=(bag10 68104)) (x:=1935) (y:=0) node10_66888
   (chain _ (t:=(bag10 68138)) (x:=0) (y:=0) node10_68104
   (noneLeft _ (bag10 68138)))))))
theorem node10_68140 : tree fees back forth 16 16 3022314549036572936765444 4 6580 (bag10 68140) = (0,(bag10 68174)) :=
  by decide +kernel
theorem node10_68174 : tree fees back forth 16 16 3022314549036572936765447 7 6580 (bag10 68174) = (0,(bag10 68208)) :=
  by decide +kernel
theorem node10_68212 : tree fees back forth 14 18 2882079153961275952499523588 4 6003 (bag10 68212) = (0,(bag10 68246)) :=
  by decide +kernel
theorem node10_68246 : tree fees back forth 14 18 2882079153961275952499523591 7 6003 (bag10 68246) = (0,(bag10 68280)) :=
  by decide +kernel
theorem node10_68282 : tree fees back forth 13 19 92226532926760830479984754692 4 6003 (bag10 68282) = (0,(bag10 68316)) :=
  by decide +kernel
theorem node10_68316 : tree fees back forth 13 19 92226532926760830479984754695 7 6003 (bag10 68316) = (0,(bag10 68350)) :=
  by decide +kernel
theorem node10_68352 : tree fees back forth 12 20 2951249053656346575359512150020 4 6003 (bag10 68352) = (0,(bag10 68386)) :=
  by decide +kernel
theorem node10_68386 : tree fees back forth 12 20 2951249053656346575359512150023 7 6003 (bag10 68386) = (256,(bag10 68570)) :=
  by decide +kernel
theorem node10_68570 : tree fees back forth 12 20 2951249053656346575359512150016 10 6003 (bag10 68570) = (10417,(bag10 70112)) :=
  by decide +kernel
theorem node10_70112 : tree fees back forth 12 20 2951249053656346575359512150034 18 6003 (bag10 70112) = (0,(bag10 70146)) :=
  by decide +kernel
theorem node10_70146 : tree fees back forth 12 20 2951249053656346575359512150027 11 6003 (bag10 70146) = (2734,(bag10 71216)) :=
  by decide +kernel
theorem node10_68350 : tree fees back forth 13 19 92226532926760830479984754688 10 6003 (bag10 68350) = (13407,(bag10 71216)) :=
  forkL fees back forth (j:=12) (i:=(bag10 68352)) [144, 252, 320, 586, 365] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 68386)) (x:=0) (y:=13407) node10_68352
   (chain _ (t:=(bag10 68570)) (x:=256) (y:=13151) node10_68386
   (chain _ (t:=(bag10 70112)) (x:=10417) (y:=2734) node10_68570
   (chain _ (t:=(bag10 70146)) (x:=0) (y:=2734) node10_70112
   (chain _ (t:=(bag10 71216)) (x:=2734) (y:=0) node10_70146
   (noneLeft _ (bag10 71216)))))))
theorem node10_71216 : tree fees back forth 13 19 92226532926760830479984754706 18 6003 (bag10 71216) = (0,(bag10 71250)) :=
  by decide +kernel
theorem node10_71250 : tree fees back forth 13 19 92226532926760830479984754699 11 6003 (bag10 71250) = (0,(bag10 71284)) :=
  by decide +kernel
theorem node10_68280 : tree fees back forth 14 18 2882079153961275952499523584 10 6003 (bag10 68280) = (13407,(bag10 71284)) :=
  forkL fees back forth (j:=13) (i:=(bag10 68282)) [144, 252, 320, 586, 365] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 68316)) (x:=0) (y:=13407) node10_68282
   (chain _ (t:=(bag10 68350)) (x:=0) (y:=13407) node10_68316
   (chain _ (t:=(bag10 71216)) (x:=13407) (y:=0) node10_68350
   (chain _ (t:=(bag10 71250)) (x:=0) (y:=0) node10_71216
   (chain _ (t:=(bag10 71284)) (x:=0) (y:=0) node10_71250
   (noneLeft _ (bag10 71284)))))))
theorem node10_71284 : tree fees back forth 14 18 2882079153961275952499523602 18 6003 (bag10 71284) = (3733,(bag10 73194)) :=
  by decide +kernel
theorem node10_73194 : tree fees back forth 14 18 2882079153961275952499523595 11 6003 (bag10 73194) = (0,(bag10 73228)) :=
  by decide +kernel
theorem node10_68210 : tree fees back forth 15 17 90064973561289873515610112 10 6003 (bag10 68210) = (17140,(bag10 73228)) :=
  forkL fees back forth (j:=14) (i:=(bag10 68212)) [144, 252, 320, 586, 365] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 68246)) (x:=0) (y:=17140) node10_68212
   (chain _ (t:=(bag10 68280)) (x:=0) (y:=17140) node10_68246
   (chain _ (t:=(bag10 71284)) (x:=13407) (y:=3733) node10_68280
   (chain _ (t:=(bag10 73194)) (x:=3733) (y:=0) node10_71284
   (chain _ (t:=(bag10 73228)) (x:=0) (y:=0) node10_73194
   (noneLeft _ (bag10 73228)))))))
end PowerEight.Fan.Lane.Weave.Num
