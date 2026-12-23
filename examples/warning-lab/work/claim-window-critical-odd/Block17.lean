import OutsideTable
namespace Window.Block
open Window.K Window.Warning

set_option maxRecDepth 3000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 300000
set_option Elab.async false

theorem check17 : segment 0 17 / radix 17 < segment 0 17 % radix 17 := by
  decide +kernel

end Window.Block
