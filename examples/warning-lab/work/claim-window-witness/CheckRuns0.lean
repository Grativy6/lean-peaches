import SixteenScreen
namespace Window.Witness
set_option maxHeartbeats 18000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 1200000

theorem proof0 : Check 0 := by decide +kernel
theorem proof1 : Check 1 := by decide +kernel
theorem proof2 : Check 2 := by decide +kernel
theorem proof3 : Check 3 := by decide +kernel

end Window.Witness
