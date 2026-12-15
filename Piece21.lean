import Piece20
namespace PowerEight.Fan.Lane.Weave.Num
set_option maxRecDepth 32000
set_option maxHeartbeats 250000000
theorem node10_137240 : tree fees back forth 16 16 698910239464707491627008 10 7573 (bag10 137240) = (11176,(bag10 139354)) :=
  by decide +kernel
theorem node10_139354 : tree fees back forth 16 16 698910239464707491627026 18 7573 (bag10 139354) = (0,(bag10 139388)) :=
  by decide +kernel
theorem node10_139388 : tree fees back forth 16 16 698910239464707491627019 11 7573 (bag10 139388) = (3464,(bag10 141332)) :=
  by decide +kernel
theorem node10_137170 : tree fees back forth 17 15 21840944983272109113344 10 7573 (bag10 137170) = (14640,(bag10 141332)) :=
  forkL fees back forth (j:=16) (i:=(bag10 137172)) [144, 252, 320, 586, 365] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 137206)) (x:=0) (y:=14640) node10_137172
   (chain _ (t:=(bag10 137240)) (x:=0) (y:=14640) node10_137206
   (chain _ (t:=(bag10 139354)) (x:=11176) (y:=3464) node10_137240
   (chain _ (t:=(bag10 139388)) (x:=0) (y:=3464) node10_139354
   (chain _ (t:=(bag10 141332)) (x:=3464) (y:=0) node10_139388
   (noneLeft _ (bag10 141332)))))))
theorem node10_141332 : tree fees back forth 17 15 21840944983272109113362 18 7573 (bag10 141332) = (4161,(bag10 143864)) :=
  by decide +kernel
theorem node10_143864 : tree fees back forth 17 15 21840944983272109113355 11 7573 (bag10 143864) = (0,(bag10 143898)) :=
  by decide +kernel
theorem node10_137100 : tree fees back forth 18 14 682529530727253409792 10 7573 (bag10 137100) = (18801,(bag10 143898)) :=
  forkL fees back forth (j:=17) (i:=(bag10 137102)) [144, 252, 320, 586, 365] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 137136)) (x:=0) (y:=18801) node10_137102
   (chain _ (t:=(bag10 137170)) (x:=0) (y:=18801) node10_137136
   (chain _ (t:=(bag10 141332)) (x:=14640) (y:=4161) node10_137170
   (chain _ (t:=(bag10 143864)) (x:=4161) (y:=0) node10_141332
   (chain _ (t:=(bag10 143898)) (x:=0) (y:=0) node10_143864
   (noneLeft _ (bag10 143898)))))))
theorem node10_143898 : tree fees back forth 18 14 6585487634314309926912 10 127 (bag10 143898) = (980,(bag10 144270)) :=
  by decide +kernel
theorem node10_123964 : tree fees back forth 19 13 92233720368547758080 10 6580 (bag10 123964) = (51575,(bag10 144270)) :=
  forkR fees back forth (j:=18) (i:=(bag10 123966)) [192105, 242338, 4086] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 137100)) (x:=31794) (y:=19781) node10_123966
   (chain _ (t:=(bag10 143898)) (x:=18801) (y:=980) node10_137100
   (chain _ (t:=(bag10 144270)) (x:=980) (y:=0) node10_143898
   (noneLeft _ (bag10 144270)))))
theorem node10_0 : tree fees back forth 20 12 0 10 10 (bag10 0) = (607843,(bag10 144270)) :=
  forkR fees back forth (j:=19) (i:=(bag10 2)) [91412, 110520, 320, 141997, 210570] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 1038)) (x:=2710) (y:=605133) node10_2
   (chain _ (t:=(bag10 2074)) (x:=2710) (y:=602423) node10_1038
   (chain _ (t:=(bag10 103588)) (x:=499303) (y:=103120) node10_2074
   (chain _ (t:=(bag10 123964)) (x:=51545) (y:=51575) node10_103588
   (chain _ (t:=(bag10 144270)) (x:=51575) (y:=0) node10_123964
   (noneLeft _ (bag10 144270)))))))
end PowerEight.Fan.Lane.Weave.Num
