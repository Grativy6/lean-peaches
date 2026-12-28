import Meters04
import Lifting
noncomputable section
namespace Window.Exponents
open Window.K Window.Warning Window.Inside Finset

set_option exponentiation.threshold 2000000
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem anchor : Tight 720720 := by
  exact tight safeSet0 (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

end Window.Exponents
