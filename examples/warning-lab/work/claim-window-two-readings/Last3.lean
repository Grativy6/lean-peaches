import Bands

/- A large finite theorem with no supplied table of roots.
   The kernel computes all 16 branches from their low four bits. -/
namespace Window.Samples
open Window.K Window.Warning Window.Warning.Lift
set_option exponentiation.threshold 1200000
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

theorem final12 : 2^1048572 ≤ climb 4 12 19 := by decide +kernel
theorem final13 : 2^1048572 ≤ climb 4 13 19 := by decide +kernel
theorem final14 : 2^1048572 ≤ climb 4 14 19 := by decide +kernel
theorem final15 : 2^1048572 ≤ climb 4 15 19 := by decide +kernel


end Window.Samples
