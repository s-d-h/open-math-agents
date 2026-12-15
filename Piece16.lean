import Piece15
namespace PowerEight.Fan.Lane.Weave.Num
set_option maxRecDepth 32000
set_option maxHeartbeats 250000000
theorem node10_106180 : tree fees back forth 12 20 4565522864884482453827970138130 18 8897 (bag10 106180) = (2734,(bag10 107250)) :=
  by decide +kernel
theorem node10_107250 : tree fees back forth 12 20 4565522864884482453827970138123 11 8897 (bag10 107250) = (0,(bag10 107284)) :=
  by decide +kernel
theorem node10_104418 : tree fees back forth 13 19 142672589527640076682124066816 10 8897 (bag10 104418) = (13407,(bag10 107284)) :=
  forkL fees back forth (j:=12) (i:=(bag10 104420)) [144, 252, 320, 586, 365] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 104604)) (x:=256) (y:=13151) node10_104420
   (chain _ (t:=(bag10 104638)) (x:=0) (y:=13151) node10_104604
   (chain _ (t:=(bag10 106180)) (x:=10417) (y:=2734) node10_104638
   (chain _ (t:=(bag10 107250)) (x:=2734) (y:=0) node10_106180
   (chain _ (t:=(bag10 107284)) (x:=0) (y:=0) node10_107250
   (noneLeft _ (bag10 107284)))))))
theorem node10_107284 : tree fees back forth 13 19 142672589527640076682124066834 18 8897 (bag10 107284) = (0,(bag10 107318)) :=
  by decide +kernel
theorem node10_107318 : tree fees back forth 13 19 142672589527640076682124066827 11 8897 (bag10 107318) = (0,(bag10 107352)) :=
  by decide +kernel
theorem node10_104348 : tree fees back forth 14 18 4458518422738752396316377088 10 8897 (bag10 104348) = (13407,(bag10 107352)) :=
  forkL fees back forth (j:=13) (i:=(bag10 104350)) [144, 252, 320, 586, 365] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 104384)) (x:=0) (y:=13407) node10_104350
   (chain _ (t:=(bag10 104418)) (x:=0) (y:=13407) node10_104384
   (chain _ (t:=(bag10 107284)) (x:=13407) (y:=0) node10_104418
   (chain _ (t:=(bag10 107318)) (x:=0) (y:=0) node10_107284
   (chain _ (t:=(bag10 107352)) (x:=0) (y:=0) node10_107318
   (noneLeft _ (bag10 107352)))))))
theorem node10_107352 : tree fees back forth 14 18 4458518422738752396316377106 18 8897 (bag10 107352) = (0,(bag10 107386)) :=
  by decide +kernel
theorem node10_107386 : tree fees back forth 14 18 4458518422738752396316377099 11 8897 (bag10 107386) = (3733,(bag10 109296)) :=
  by decide +kernel
theorem node10_104278 : tree fees back forth 15 17 139328700710586012384886784 10 8897 (bag10 104278) = (17140,(bag10 109296)) :=
  forkL fees back forth (j:=14) (i:=(bag10 104280)) [144, 252, 320, 586, 365] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 104314)) (x:=0) (y:=17140) node10_104280
   (chain _ (t:=(bag10 104348)) (x:=0) (y:=17140) node10_104314
   (chain _ (t:=(bag10 107352)) (x:=13407) (y:=3733) node10_104348
   (chain _ (t:=(bag10 107386)) (x:=0) (y:=3733) node10_107352
   (chain _ (t:=(bag10 109296)) (x:=3733) (y:=0) node10_107386
   (noneLeft _ (bag10 109296)))))))
theorem node10_109296 : tree fees back forth 15 17 139328700710586012384886802 18 8897 (bag10 109296) = (1627,(bag10 110220)) :=
  by decide +kernel
theorem node10_110220 : tree fees back forth 15 17 139328700710586012384886795 11 8897 (bag10 110220) = (0,(bag10 110254)) :=
  by decide +kernel
theorem node10_104208 : tree fees back forth 16 16 4354021897205812887027712 10 8897 (bag10 104208) = (18767,(bag10 110254)) :=
  forkL fees back forth (j:=15) (i:=(bag10 104210)) [144, 252, 320, 586, 365] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 104244)) (x:=0) (y:=18767) node10_104210
   (chain _ (t:=(bag10 104278)) (x:=0) (y:=18767) node10_104244
   (chain _ (t:=(bag10 109296)) (x:=17140) (y:=1627) node10_104278
   (chain _ (t:=(bag10 110220)) (x:=1627) (y:=0) node10_109296
   (chain _ (t:=(bag10 110254)) (x:=0) (y:=0) node10_110220
   (noneLeft _ (bag10 110254)))))))
theorem node10_110254 : tree fees back forth 16 16 4354021897205812887027730 18 8897 (bag10 110254) = (3493,(bag10 112728)) :=
  by decide +kernel
theorem node10_112728 : tree fees back forth 16 16 4354021897205812887027723 11 8897 (bag10 112728) = (0,(bag10 112762)) :=
  by decide +kernel
theorem node10_104138 : tree fees back forth 17 15 136063184287681652719616 10 8897 (bag10 104138) = (22260,(bag10 112762)) :=
  forkL fees back forth (j:=16) (i:=(bag10 104140)) [144, 252, 320, 586, 365] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 104174)) (x:=0) (y:=22260) node10_104140
   (chain _ (t:=(bag10 104208)) (x:=0) (y:=22260) node10_104174
   (chain _ (t:=(bag10 110254)) (x:=18767) (y:=3493) node10_104208
   (chain _ (t:=(bag10 112728)) (x:=3493) (y:=0) node10_110254
   (chain _ (t:=(bag10 112762)) (x:=0) (y:=0) node10_112728
   (noneLeft _ (bag10 112762)))))))
theorem node10_112762 : tree fees back forth 17 15 136063184287681652719634 18 8897 (bag10 112762) = (0,(bag10 112796)) :=
  by decide +kernel
theorem node10_112800 : tree fees back forth 15 17 14025428454122846284677491 439 6537 (bag10 112800) = (746,(bag10 113234)) :=
  by decide +kernel
end PowerEight.Fan.Lane.Weave.Num
