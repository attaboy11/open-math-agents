import LowProduct
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem closes : LowProduct.mulLow ((1 <<< 956357280)-1) ((1 <<< 956357280)-1) 956357280 = 1 := by decide +kernel
#print axioms closes
