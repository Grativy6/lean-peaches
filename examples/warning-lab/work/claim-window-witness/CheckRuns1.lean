import SixteenScreen
namespace Window.Witness
set_option maxHeartbeats 18000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 1200000

theorem proof4 : Check 4 := by decide +kernel
theorem proof5 : Check 5 := by decide +kernel
theorem proof6 : Check 6 := by decide +kernel
theorem proof7 : Check 7 := by decide +kernel

end Window.Witness
