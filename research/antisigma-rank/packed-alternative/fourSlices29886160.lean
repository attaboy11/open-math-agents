import WindowSlices
import ProbeMask
set_option maxRecDepth 20000
set_option maxHeartbeats 800000
open AntisigmaPacked.WindowSlices
-- A full-size synthetic packed Nat and one million-lane interior window.
def four : Bool :=
  let S := AntisigmaReview.uniform 29886160
  let f := sliceMask S 1048577 1048576
  f 1 == 0 && f 2 == 0 && f 3 == 0 && f 4 == 0
theorem closes : four = true := by decide +kernel
#print axioms closes
