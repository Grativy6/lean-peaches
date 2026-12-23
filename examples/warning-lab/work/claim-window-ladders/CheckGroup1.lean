import Orchard18

namespace Window.Rung
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 1200000

theorem branch6 : Reviewed ⟨933,6,12⟩ := by decide +kernel
theorem branch7 : Reviewed ⟨6,1,2⟩ := by decide +kernel
theorem branch8 : Reviewed ⟨7,0,0⟩ := by decide +kernel
theorem branch9 : Reviewed ⟨8,0,0⟩ := by decide +kernel
theorem branch10 : Reviewed ⟨9,1,2⟩ := by decide +kernel
theorem branch11 : Reviewed ⟨10,3,6⟩ := by decide +kernel

end Window.Rung
