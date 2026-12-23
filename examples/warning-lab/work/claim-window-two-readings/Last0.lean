import Bands

/- A large finite theorem with no supplied table of roots.
   The kernel computes all 16 branches from their low four bits. -/
namespace Window.Samples
open Window.K Window.Warning Window.Warning.Lift
set_option exponentiation.threshold 1200000
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

theorem final0 : 2^1048572 ≤ climb 4 0 19 := by decide +kernel
theorem final1 : 2^1048572 ≤ climb 4 1 19 := by decide +kernel
theorem final2 : 2^1048572 ≤ climb 4 2 19 := by decide +kernel
theorem final3 : 2^1048572 ≤ climb 4 3 19 := by decide +kernel

end Window.Samples
