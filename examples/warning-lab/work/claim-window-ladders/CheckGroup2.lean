import Orchard18

namespace Window.Rung
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 1200000

theorem branch12 : Reviewed ⟨26,3,6⟩ := by decide +kernel
theorem branch13 : Reviewed ⟨11,0,0⟩ := by decide +kernel
theorem branch14 : Reviewed ⟨12,0,0⟩ := by decide +kernel
theorem branch15 : Reviewed ⟨13,2,4⟩ := by decide +kernel
theorem branch16 : Reviewed ⟨14,1,2⟩ := by decide +kernel
theorem branch17 : Reviewed ⟨15,0,0⟩ := by decide +kernel

end Window.Rung
