import SixteenScreen
namespace Window.Witness
set_option maxHeartbeats 18000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 1200000

theorem proof12 : Check 12 := by decide +kernel
theorem proof13 : Check 13 := by decide +kernel
theorem proof14 : Check 14 := by decide +kernel
theorem proof15 : Check 15 := by decide +kernel

end Window.Witness
