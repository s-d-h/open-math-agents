import Crown
import Charges
import Ports
import Back
import Forth
import PrimeSet
import Surveys
import QuarryLink

namespace PowerEight.Fan.Arc
open Mirror FanPrime Lane.Weave Lane.Weave.Num

theorem route : Checked arc12 fees back forth := by
  intro m t H
  have h0 : H.Fits arc0 0 := H.seed seedArc
  have h1 : H.Fits arc1 1 := H.hop h0 (by decide) leap0
  have h2 : H.Fits arc2 2 := H.hop h1 (by decide) leap1
  have h3 : H.Fits arc3 3 := H.hop h2 (by decide) leap2
  have h4 : H.Fits arc4 4 := H.hop h3 (by decide) leap3
  have h5 : H.Fits arc5 5 := H.hop h4 (by decide) leap4
  have h6 : H.Fits arc6 6 := H.hop h5 (by decide) leap5
  have h7 : H.Fits arc7 7 := H.hop h6 (by decide) leap6
  have h8 : H.Fits arc8 8 := H.hop h7 (by decide) leap7
  have h9 : H.Fits arc9 9 := H.hop h8 (by decide) leap8
  have h10 : H.Fits arc10 10 := H.hop h9 (by decide) leap9
  have h11 : H.Fits arc11 11 := H.hop h10 (by decide) leap10
  have h12 : H.Fits arc12 12 := H.hop h11 (by decide) leap11
  have h13 : H.Fits arc13 13 := H.hop h12 (by decide) leap12
  exact MapOK.check h12 h13 (by decide) (by decide)
    ⟨haveCharges,haveBack⟩ ⟨haveCharges,haveForth⟩ havePorts

theorem short : ShortGoal := Quarry.short_goal Quarry.clear11 Quarry.clear14

theorem combine (bill : Bill arc12 back forth fees 0 10301 34331717) : PowerEight.Target :=
  FanPrime.reduce all_tables short (long_goal route bill)
#print axioms route
#print axioms short
#print axioms combine
end PowerEight.Fan.Arc
