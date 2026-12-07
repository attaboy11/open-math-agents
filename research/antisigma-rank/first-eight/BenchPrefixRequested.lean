import LocalMask
set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
theorem antisigma_prefix_16120 :
    LocalCompute.blockMaskTest 1 16120 127 7
      ((1 <<< (32*0+31))+(1 <<< (32*4+31))+(1 <<< (32*8584+31))+(1 <<< (32*16118+31)))
      0 0 0 = true := by decide +kernel
#print axioms antisigma_prefix_16120
