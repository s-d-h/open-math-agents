import Piece6
namespace PowerEight.Fan.Lane.Weave.Num
set_option maxRecDepth 32000
set_option maxHeartbeats 250000000
theorem node10_46348 : tree fees back forth 12 20 4565522864884482453827970138130 18 8897 (bag10 46348) = (2734,(bag10 47418)) :=
  by decide +kernel
theorem node10_47418 : tree fees back forth 12 20 4565522864884482453827970138123 11 8897 (bag10 47418) = (0,(bag10 47452)) :=
  by decide +kernel
theorem node10_44586 : tree fees back forth 13 19 142672589527640076682124066816 10 8897 (bag10 44586) = (13407,(bag10 47452)) :=
  forkL fees back forth (j:=12) (i:=(bag10 44588)) [144, 252, 320, 586, 365] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 44772)) (x:=256) (y:=13151) node10_44588
   (chain _ (t:=(bag10 44806)) (x:=0) (y:=13151) node10_44772
   (chain _ (t:=(bag10 46348)) (x:=10417) (y:=2734) node10_44806
   (chain _ (t:=(bag10 47418)) (x:=2734) (y:=0) node10_46348
   (chain _ (t:=(bag10 47452)) (x:=0) (y:=0) node10_47418
   (noneLeft _ (bag10 47452)))))))
theorem node10_47452 : tree fees back forth 13 19 142672589527640076682124066834 18 8897 (bag10 47452) = (0,(bag10 47486)) :=
  by decide +kernel
theorem node10_47486 : tree fees back forth 13 19 142672589527640076682124066827 11 8897 (bag10 47486) = (0,(bag10 47520)) :=
  by decide +kernel
theorem node10_44516 : tree fees back forth 14 18 4458518422738752396316377088 10 8897 (bag10 44516) = (13407,(bag10 47520)) :=
  forkL fees back forth (j:=13) (i:=(bag10 44518)) [144, 252, 320, 586, 365] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 44552)) (x:=0) (y:=13407) node10_44518
   (chain _ (t:=(bag10 44586)) (x:=0) (y:=13407) node10_44552
   (chain _ (t:=(bag10 47452)) (x:=13407) (y:=0) node10_44586
   (chain _ (t:=(bag10 47486)) (x:=0) (y:=0) node10_47452
   (chain _ (t:=(bag10 47520)) (x:=0) (y:=0) node10_47486
   (noneLeft _ (bag10 47520)))))))
theorem node10_47520 : tree fees back forth 14 18 4458518422738752396316377106 18 8897 (bag10 47520) = (0,(bag10 47554)) :=
  by decide +kernel
theorem node10_47554 : tree fees back forth 14 18 4458518422738752396316377099 11 8897 (bag10 47554) = (3733,(bag10 49464)) :=
  by decide +kernel
theorem node10_44446 : tree fees back forth 15 17 139328700710586012384886784 10 8897 (bag10 44446) = (17140,(bag10 49464)) :=
  forkL fees back forth (j:=14) (i:=(bag10 44448)) [144, 252, 320, 586, 365] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 44482)) (x:=0) (y:=17140) node10_44448
   (chain _ (t:=(bag10 44516)) (x:=0) (y:=17140) node10_44482
   (chain _ (t:=(bag10 47520)) (x:=13407) (y:=3733) node10_44516
   (chain _ (t:=(bag10 47554)) (x:=0) (y:=3733) node10_47520
   (chain _ (t:=(bag10 49464)) (x:=3733) (y:=0) node10_47554
   (noneLeft _ (bag10 49464)))))))
theorem node10_49464 : tree fees back forth 15 17 13600415470664578215444480 10 4468 (bag10 49464) = (11176,(bag10 51440)) :=
  by decide +kernel
theorem node10_51440 : tree fees back forth 15 17 245714172836673379759030272 10 7896 (bag10 51440) = (378,(bag10 51902)) :=
  by decide +kernel
theorem node10_44444 : tree fees back forth 16 16 3929008913747544817795072 10 4437 (bag10 44444) = (28694,(bag10 51902)) :=
  forkR fees back forth (j:=15) (i:=(bag10 44446)) [284718, 142977, 252697] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 49464)) (x:=17140) (y:=11554) node10_44446
   (chain _ (t:=(bag10 51440)) (x:=11176) (y:=378) node10_49464
   (chain _ (t:=(bag10 51902)) (x:=378) (y:=0) node10_51440
   (noneLeft _ (bag10 51902)))))
theorem node10_51906 : tree fees back forth 14 18 2882079153961275952499523588 4 6003 (bag10 51906) = (0,(bag10 51940)) :=
  by decide +kernel
theorem node10_51940 : tree fees back forth 14 18 2882079153961275952499523591 7 6003 (bag10 51940) = (0,(bag10 51974)) :=
  by decide +kernel
theorem node10_51976 : tree fees back forth 13 19 92226532926760830479984754692 4 6003 (bag10 51976) = (0,(bag10 52010)) :=
  by decide +kernel
theorem node10_52010 : tree fees back forth 13 19 92226532926760830479984754695 7 6003 (bag10 52010) = (0,(bag10 52044)) :=
  by decide +kernel
theorem node10_52046 : tree fees back forth 12 20 2951249053656346575359512150020 4 6003 (bag10 52046) = (0,(bag10 52080)) :=
  by decide +kernel
theorem node10_52080 : tree fees back forth 12 20 2951249053656346575359512150023 7 6003 (bag10 52080) = (256,(bag10 52264)) :=
  by decide +kernel
end PowerEight.Fan.Lane.Weave.Num
