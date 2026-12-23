import Orchard18

namespace Window.Rung
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 1200000

theorem branch0 : Reviewed ⟨0,0,0⟩ := by decide +kernel
theorem branch1 : Reviewed ⟨17,1,2⟩ := by decide +kernel
theorem branch2 : Reviewed ⟨18,2,4⟩ := by decide +kernel
theorem branch3 : Reviewed ⟨3,0,0⟩ := by decide +kernel
theorem branch4 : Reviewed ⟨4,0,0⟩ := by decide +kernel
theorem branch5 : Reviewed ⟨37,6,12⟩ := by decide +kernel

end Window.Rung
