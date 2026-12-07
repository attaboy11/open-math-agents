import PackedFast
set_option maxRecDepth 200000 in
set_option maxHeartbeats 6000000 in
theorem packedCheck8000000 : PackedAntisigma.fastCheck 8000000 12 = true := by decide +kernel
#print axioms packedCheck8000000
