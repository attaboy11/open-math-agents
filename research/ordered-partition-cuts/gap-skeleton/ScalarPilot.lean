import Rank32Distinct
namespace OrderedPartition.Gaps.Rank32
set_option maxRecDepth 5000 in
set_option maxHeartbeats 15000 in
theorem first_eight :
    ((occupiedPatterns.take 8).map classValue).sum =
      2078320243997550829267215/1213729716033831337 := by decide +kernel
#print axioms first_eight
end OrderedPartition.Gaps.Rank32
