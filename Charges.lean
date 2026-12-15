import Tracks
namespace PowerEight.Fan.Lane.Weave.Num
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
theorem haveCharges_0 : Slice (fees.valid) 0 80 := verified (by decide +kernel)
theorem haveCharges_80 : Slice (fees.valid) 80 80 := verified (by decide +kernel)
theorem haveCharges_160 : Slice (fees.valid) 160 80 := verified (by decide +kernel)
theorem haveCharges_240 : Slice (fees.valid) 240 80 := verified (by decide +kernel)
theorem haveCharges_320 : Slice (fees.valid) 320 80 := verified (by decide +kernel)
theorem haveCharges_400 : Slice (fees.valid) 400 80 := verified (by decide +kernel)
theorem haveCharges_480 : Slice (fees.valid) 480 80 := verified (by decide +kernel)
theorem haveCharges_560 : Slice (fees.valid) 560 80 := verified (by decide +kernel)
theorem haveCharges_640 : Slice (fees.valid) 640 80 := verified (by decide +kernel)
theorem haveCharges_720 : Slice (fees.valid) 720 80 := verified (by decide +kernel)
theorem haveCharges_800 : Slice (fees.valid) 800 80 := verified (by decide +kernel)
theorem haveCharges_880 : Slice (fees.valid) 880 80 := verified (by decide +kernel)
theorem haveCharges_960 : Slice (fees.valid) 960 80 := verified (by decide +kernel)
theorem haveCharges_1040 : Slice (fees.valid) 1040 80 := verified (by decide +kernel)
theorem haveCharges_1120 : Slice (fees.valid) 1120 80 := verified (by decide +kernel)
theorem haveCharges_1200 : Slice (fees.valid) 1200 80 := verified (by decide +kernel)
theorem haveCharges_1280 : Slice (fees.valid) 1280 50 := verified (by decide +kernel)
theorem haveCharges : Slice (fees.valid) 0 1330 := (paste (paste (paste (paste haveCharges_0 haveCharges_80) (paste haveCharges_160 haveCharges_240)) (paste (paste haveCharges_320 haveCharges_400) (paste haveCharges_480 haveCharges_560))) (paste (paste (paste haveCharges_640 haveCharges_720) (paste haveCharges_800 haveCharges_880)) (paste (paste haveCharges_960 haveCharges_1040) (paste haveCharges_1120 (paste haveCharges_1200 haveCharges_1280)))))
end PowerEight.Fan.Lane.Weave.Num
