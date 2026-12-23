import Bands

/- A large finite theorem with no supplied table of roots.
   The kernel computes all 16 branches from their low four bits. -/
namespace Window.Samples
open Window.K Window.Warning Window.Warning.Lift
set_option exponentiation.threshold 1200000
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

theorem final8 : 2^1048572 ≤ climb 4 8 19 := by decide +kernel
theorem final9 : 2^1048572 ≤ climb 4 9 19 := by decide +kernel
theorem final10 : 2^1048572 ≤ climb 4 10 19 := by decide +kernel
theorem final11 : 2^1048572 ≤ climb 4 11 19 := by decide +kernel

end Window.Samples
