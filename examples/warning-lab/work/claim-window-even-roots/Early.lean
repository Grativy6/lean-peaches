import Allowance
import FindAll
namespace Window.EvenRoot
open Window.Samples
set_option maxRecDepth 16000
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 2048

theorem sign18 : signBit 9=true := by decide +kernel
theorem sign20 : signBit 10=true := by decide +kernel
theorem start18 : size 9 64 + 18 ≤ 2^200 := by decide +kernel
theorem start20 : size 10 64 + 20 ≤ 2^216 := by decide +kernel
theorem early18 : above 18 (2^200)=[] := by decide +kernel
theorem early20 : above 20 (2^216)=[] := by decide +kernel

end Window.EvenRoot
