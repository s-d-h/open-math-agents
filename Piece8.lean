import Piece7
namespace PowerEight.Fan.Lane.Weave.Num
set_option maxRecDepth 32000
set_option maxHeartbeats 250000000
theorem node10_52264 : tree fees back forth 12 20 2951249053656346575359512150016 10 6003 (bag10 52264) = (10417,(bag10 53806)) :=
  by decide +kernel
theorem node10_53806 : tree fees back forth 12 20 2951249053656346575359512150034 18 6003 (bag10 53806) = (0,(bag10 53840)) :=
  by decide +kernel
theorem node10_53840 : tree fees back forth 12 20 2951249053656346575359512150027 11 6003 (bag10 53840) = (2734,(bag10 54910)) :=
  by decide +kernel
theorem node10_52044 : tree fees back forth 13 19 92226532926760830479984754688 10 6003 (bag10 52044) = (13407,(bag10 54910)) :=
  forkL fees back forth (j:=12) (i:=(bag10 52046)) [144, 252, 320, 586, 365] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 52080)) (x:=0) (y:=13407) node10_52046
   (chain _ (t:=(bag10 52264)) (x:=256) (y:=13151) node10_52080
   (chain _ (t:=(bag10 53806)) (x:=10417) (y:=2734) node10_52264
   (chain _ (t:=(bag10 53840)) (x:=0) (y:=2734) node10_53806
   (chain _ (t:=(bag10 54910)) (x:=2734) (y:=0) node10_53840
   (noneLeft _ (bag10 54910)))))))
theorem node10_54910 : tree fees back forth 13 19 92226532926760830479984754706 18 6003 (bag10 54910) = (0,(bag10 54944)) :=
  by decide +kernel
theorem node10_54944 : tree fees back forth 13 19 92226532926760830479984754699 11 6003 (bag10 54944) = (0,(bag10 54978)) :=
  by decide +kernel
theorem node10_51974 : tree fees back forth 14 18 2882079153961275952499523584 10 6003 (bag10 51974) = (13407,(bag10 54978)) :=
  forkL fees back forth (j:=13) (i:=(bag10 51976)) [144, 252, 320, 586, 365] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 52010)) (x:=0) (y:=13407) node10_51976
   (chain _ (t:=(bag10 52044)) (x:=0) (y:=13407) node10_52010
   (chain _ (t:=(bag10 54910)) (x:=13407) (y:=0) node10_52044
   (chain _ (t:=(bag10 54944)) (x:=0) (y:=0) node10_54910
   (chain _ (t:=(bag10 54978)) (x:=0) (y:=0) node10_54944
   (noneLeft _ (bag10 54978)))))))
theorem node10_54978 : tree fees back forth 14 18 2882079153961275952499523602 18 6003 (bag10 54978) = (3733,(bag10 56888)) :=
  by decide +kernel
theorem node10_56888 : tree fees back forth 14 18 2882079153961275952499523595 11 6003 (bag10 56888) = (0,(bag10 56922)) :=
  by decide +kernel
theorem node10_51904 : tree fees back forth 15 17 90064973561289873515610112 10 6003 (bag10 51904) = (17140,(bag10 56922)) :=
  forkL fees back forth (j:=14) (i:=(bag10 51906)) [144, 252, 320, 586, 365] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 51940)) (x:=0) (y:=17140) node10_51906
   (chain _ (t:=(bag10 51974)) (x:=0) (y:=17140) node10_51940
   (chain _ (t:=(bag10 54978)) (x:=13407) (y:=3733) node10_51974
   (chain _ (t:=(bag10 56888)) (x:=3733) (y:=0) node10_54978
   (chain _ (t:=(bag10 56922)) (x:=0) (y:=0) node10_56888
   (noneLeft _ (bag10 56922)))))))
theorem node10_56922 : tree fees back forth 15 17 22365127662870639732064256 10 7573 (bag10 56922) = (11176,(bag10 58898)) :=
  by decide +kernel
theorem node10_58898 : tree fees back forth 15 17 215793258801211307685052416 10 127 (bag10 58898) = (378,(bag10 59360)) :=
  by decide +kernel
theorem node10_51902 : tree fees back forth 16 16 3022314549036572936765440 10 6580 (bag10 51902) = (28694,(bag10 59360)) :=
  forkR fees back forth (j:=15) (i:=(bag10 51904)) [192105, 242338, 4086] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 56922)) (x:=17140) (y:=11554) node10_51904
   (chain _ (t:=(bag10 58898)) (x:=11176) (y:=378) node10_56922
   (chain _ (t:=(bag10 59360)) (x:=378) (y:=0) node10_58898
   (noneLeft _ (bag10 59360)))))
theorem node10_4394 : tree fees back forth 17 15 0 10 10 (bag10 4394) = (358533,(bag10 59360)) :=
  forkR fees back forth (j:=16) (i:=(bag10 4396)) [91412, 110520, 320, 141997, 210570] (by decide +kernel) (by decide +kernel) (by decide +kernel)
   (chain _ (t:=(bag10 4768)) (x:=1085) (y:=357448) node10_4396
   (chain _ (t:=(bag10 5140)) (x:=1085) (y:=356363) node10_4768
   (chain _ (t:=(bag10 44444)) (x:=298975) (y:=57388) node10_5140
   (chain _ (t:=(bag10 51902)) (x:=28694) (y:=28694) node10_44444
   (chain _ (t:=(bag10 59360)) (x:=28694) (y:=0) node10_51902
   (noneLeft _ (bag10 59360)))))))
theorem node10_59362 : tree fees back forth 16 16 3929008913747544817795076 4 4437 (bag10 59362) = (0,(bag10 59396)) :=
  by decide +kernel
theorem node10_59396 : tree fees back forth 16 16 3929008913747544817795079 7 4437 (bag10 59396) = (0,(bag10 59430)) :=
  by decide +kernel
theorem node10_59434 : tree fees back forth 14 18 4458518422738752396316377092 4 8897 (bag10 59434) = (0,(bag10 59468)) :=
  by decide +kernel
end PowerEight.Fan.Lane.Weave.Num
