import LocalAudit
namespace AntisigmaCensus
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem high_sample : block 4 29886100 6 = true := by decide +kernel
#print axioms high_sample
end AntisigmaCensus
