import Finite
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000
theorem row7 : row 7 = true := by decide +kernel
#print axioms row7
