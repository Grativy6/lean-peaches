import Bands

/- A large finite theorem with no supplied table of roots.
   The kernel computes all 16 branches from their low four bits. -/
namespace Window.Samples
open Window.K Window.Warning Window.Warning.Lift
set_option exponentiation.threshold 1200000
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

theorem final4 : 2^1048572 ≤ climb 4 4 19 := by decide +kernel
theorem final5 : 2^1048572 ≤ climb 4 5 19 := by decide +kernel
theorem final6 : 2^1048572 ≤ climb 4 6 19 := by decide +kernel
theorem final7 : 2^1048572 ≤ climb 4 7 19 := by decide +kernel

end Window.Samples
