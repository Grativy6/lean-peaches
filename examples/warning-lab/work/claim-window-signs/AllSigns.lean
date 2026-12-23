import Survivors
noncomputable section
namespace Window.Signs
open Window.K Window.Warning Window.Inside Finset

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem block0 : group 0 715=true := by decide +kernel
theorem block1 : group 715 715=true := by decide +kernel
theorem block2 : group 1430 715=true := by decide +kernel
theorem block3 : group 2145 715=true := by decide +kernel
theorem block4 : group 2860 715=true := by decide +kernel
theorem block5 : group 3575 715=true := by decide +kernel
theorem block6 : group 4290 715=true := by decide +kernel
theorem block7 : group 5005 715=true := by decide +kernel
theorem block8 : group 5720 715=true := by decide +kernel

theorem every {r : ℕ} (hr : r<6435) : check r=true := by
  by_cases a0 : r < 715
  · exact group_spec block0 (by omega) a0
  by_cases a1 : r < 1430
  · exact group_spec block1 (by omega) a1
  by_cases a2 : r < 2145
  · exact group_spec block2 (by omega) a2
  by_cases a3 : r < 2860
  · exact group_spec block3 (by omega) a3
  by_cases a4 : r < 3575
  · exact group_spec block4 (by omega) a4
  by_cases a5 : r < 4290
  · exact group_spec block5 (by omega) a5
  by_cases a6 : r < 5005
  · exact group_spec block6 (by omega) a6
  by_cases a7 : r < 5720
  · exact group_spec block7 (by omega) a7
  exact group_spec block8 (by omega) hr

end Window.Signs
