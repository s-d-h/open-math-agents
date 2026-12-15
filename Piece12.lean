import Piece11
namespace PowerEight.Fan.Lane.Weave.Num
set_option maxRecDepth 32000
set_option maxHeartbeats 250000000
theorem node10_80166 : tree fees back forth 14 18 4458518422738752396316377099 11 8897 (bag10 80166) = (3733,(bag10 82076)) :=
  by decide +kernel
theorem node10_77058 : tree fees back forth 15 17 139328700710586012384886784 10 8897 (bag10 77058) = (17140,(bag10 82076)) :=
  forkL fees back forth (j:=14) (i:=(bag10 77060)) [144, 252, 320, 586, 365] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 77094)) (x:=0) (y:=17140) node10_77060
   (chain _ (t:=(bag10 77128)) (x:=0) (y:=17140) node10_77094
   (chain _ (t:=(bag10 80132)) (x:=13407) (y:=3733) node10_77128
   (chain _ (t:=(bag10 80166)) (x:=0) (y:=3733) node10_80132
   (chain _ (t:=(bag10 82076)) (x:=3733) (y:=0) node10_80166
   (noneLeft _ (bag10 82076)))))))
theorem node10_82076 : tree fees back forth 15 17 13600415470664578215444480 10 4468 (bag10 82076) = (11176,(bag10 84052)) :=
  by decide +kernel
theorem node10_84052 : tree fees back forth 15 17 245714172836673379759030272 10 7896 (bag10 84052) = (378,(bag10 84514)) :=
  by decide +kernel
theorem node10_77056 : tree fees back forth 16 16 3929008913747544817795072 10 4437 (bag10 77056) = (28694,(bag10 84514)) :=
  forkR fees back forth (j:=15) (i:=(bag10 77058)) [284718, 142977, 252697] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 82076)) (x:=17140) (y:=11554) node10_77058
   (chain _ (t:=(bag10 84052)) (x:=11176) (y:=378) node10_82076
   (chain _ (t:=(bag10 84514)) (x:=378) (y:=0) node10_84052
   (noneLeft _ (bag10 84514)))))
theorem node10_84514 : tree fees back forth 16 16 3929008913747544817795090 18 4437 (bag10 84514) = (1935,(bag10 85730)) :=
  by decide +kernel
theorem node10_85730 : tree fees back forth 16 16 3929008913747544817795083 11 4437 (bag10 85730) = (0,(bag10 85764)) :=
  by decide +kernel
theorem node10_76986 : tree fees back forth 17 15 122781528554610775556096 10 4437 (bag10 76986) = (30629,(bag10 85764)) :=
  forkL fees back forth (j:=16) (i:=(bag10 76988)) [144, 252, 320, 586, 365] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 77022)) (x:=0) (y:=30629) node10_76988
   (chain _ (t:=(bag10 77056)) (x:=0) (y:=30629) node10_77022
   (chain _ (t:=(bag10 84514)) (x:=28694) (y:=1935) node10_77056
   (chain _ (t:=(bag10 85730)) (x:=1935) (y:=0) node10_84514
   (chain _ (t:=(bag10 85764)) (x:=0) (y:=0) node10_85730
   (noneLeft _ (bag10 85764)))))))
end PowerEight.Fan.Lane.Weave.Num
