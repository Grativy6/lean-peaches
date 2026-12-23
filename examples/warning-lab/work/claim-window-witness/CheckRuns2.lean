import SixteenScreen
namespace Window.Witness
set_option maxHeartbeats 18000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 1200000

theorem proof8 : Check 8 := by decide +kernel
theorem proof9 : Check 9 := by decide +kernel
theorem proof10 : Check 10 := by decide +kernel
theorem proof11 : Check 11 := by decide +kernel

end Window.Witness
