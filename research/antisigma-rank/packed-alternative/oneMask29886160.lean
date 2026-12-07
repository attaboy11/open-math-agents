import ProbeMask
set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
theorem closes : AntisigmaReview.oneMask 29886160 = true := by decide +kernel
#print axioms closes
