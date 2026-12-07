import ScalarChunks
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open OrderedPartition.Gaps.Rank32
namespace R32Scalar
theorem val_0 : chunkValue 0 64 = ((199414659836331817184782440 : ℚ) / 1213729716033831337) := by decide +kernel
#print axioms val_0
end R32Scalar
