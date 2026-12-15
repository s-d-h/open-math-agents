import Piece14
namespace PowerEight.Fan.Lane.Weave.Num
set_option maxRecDepth 32000
set_option maxHeartbeats 250000000
theorem node10_99136 : tree fees back forth 16 16 2814530423790308547362827 11 6003 (bag10 99136) = (3493,(bag10 101610)) :=
  by decide +kernel
theorem node10_101610 : tree fees back forth 16 16 698910239464707491627019 11 7573 (bag10 101610) = (3464,(bag10 103554)) :=
  by decide +kernel
theorem node10_103554 : tree fees back forth 16 16 6743539337537853365157899 11 127 (bag10 103554) = (0,(bag10 103588)) :=
  by decide +kernel
theorem node10_99134 : tree fees back forth 17 15 94447329657392904273931 11 6580 (bag10 99134) = (6957,(bag10 103588)) :=
  forkR fees back forth (j:=16) (i:=(bag10 99136)) [192105, 242338, 4086] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 101610)) (x:=3493) (y:=3464) node10_99136
   (chain _ (t:=(bag10 103554)) (x:=3464) (y:=0) node10_101610
   (chain _ (t:=(bag10 103588)) (x:=0) (y:=0) node10_103554
   (noneLeft _ (bag10 103588)))))
theorem node10_90252 : tree fees back forth 18 14 2951479051793528258560 10 6580 (bag10 90252) = (37586,(bag10 103588)) :=
  forkL fees back forth (j:=17) (i:=(bag10 90254)) [144, 252, 320, 586, 365] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 90288)) (x:=0) (y:=37586) node10_90254
   (chain _ (t:=(bag10 90322)) (x:=0) (y:=37586) node10_90288
   (chain _ (t:=(bag10 99100)) (x:=30629) (y:=6957) node10_90322
   (chain _ (t:=(bag10 99134)) (x:=0) (y:=6957) node10_99100
   (chain _ (t:=(bag10 103588)) (x:=6957) (y:=0) node10_99134
   (noneLeft _ (bag10 103588)))))))
theorem node10_2074 : tree fees back forth 19 13 0 10 10 (bag10 2074) = (499303,(bag10 103588)) :=
  forkR fees back forth (j:=18) (i:=(bag10 2076)) [91412, 110520, 320, 141997, 210570] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 2724)) (x:=1085) (y:=498218) node10_2076
   (chain _ (t:=(bag10 3372)) (x:=1085) (y:=497133) node10_2724
   (chain _ (t:=(bag10 76916)) (x:=421961) (y:=75172) node10_3372
   (chain _ (t:=(bag10 90252)) (x:=37586) (y:=37586) node10_76916
   (chain _ (t:=(bag10 103588)) (x:=37586) (y:=0) node10_90252
   (noneLeft _ (bag10 103588)))))))
theorem node10_103592 : tree fees back forth 17 15 136063184287681652719620 4 8897 (bag10 103592) = (0,(bag10 103626)) :=
  by decide +kernel
theorem node10_103626 : tree fees back forth 17 15 136063184287681652719623 7 8897 (bag10 103626) = (625,(bag10 104138)) :=
  by decide +kernel
theorem node10_104140 : tree fees back forth 16 16 4354021897205812887027716 4 8897 (bag10 104140) = (0,(bag10 104174)) :=
  by decide +kernel
theorem node10_104174 : tree fees back forth 16 16 4354021897205812887027719 7 8897 (bag10 104174) = (0,(bag10 104208)) :=
  by decide +kernel
theorem node10_104210 : tree fees back forth 15 17 139328700710586012384886788 4 8897 (bag10 104210) = (0,(bag10 104244)) :=
  by decide +kernel
theorem node10_104244 : tree fees back forth 15 17 139328700710586012384886791 7 8897 (bag10 104244) = (0,(bag10 104278)) :=
  by decide +kernel
theorem node10_104280 : tree fees back forth 14 18 4458518422738752396316377092 4 8897 (bag10 104280) = (0,(bag10 104314)) :=
  by decide +kernel
theorem node10_104314 : tree fees back forth 14 18 4458518422738752396316377095 7 8897 (bag10 104314) = (0,(bag10 104348)) :=
  by decide +kernel
theorem node10_104350 : tree fees back forth 13 19 142672589527640076682124066820 4 8897 (bag10 104350) = (0,(bag10 104384)) :=
  by decide +kernel
theorem node10_104384 : tree fees back forth 13 19 142672589527640076682124066823 7 8897 (bag10 104384) = (0,(bag10 104418)) :=
  by decide +kernel
theorem node10_104420 : tree fees back forth 12 20 4565522864884482453827970138116 4 8897 (bag10 104420) = (256,(bag10 104604)) :=
  by decide +kernel
theorem node10_104604 : tree fees back forth 12 20 4565522864884482453827970138119 7 8897 (bag10 104604) = (0,(bag10 104638)) :=
  by decide +kernel
theorem node10_104638 : tree fees back forth 12 20 4565522864884482453827970138112 10 8897 (bag10 104638) = (10417,(bag10 106180)) :=
  by decide +kernel
end PowerEight.Fan.Lane.Weave.Num
