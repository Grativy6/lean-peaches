import OddAddress
import Translated

namespace Window.Address
open Window.Scale
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000

theorem grid16 : (List.range (2^3)).all (test 8 3 30)=true := by decide +kernel
theorem grid20 : (List.range (2^1)).all (test 10 1 27)=true := by decide +kernel

theorem resolves16 : Resolves 8 3 30 := from_test (by decide) row16 grid16
theorem resolves20 : Resolves 10 1 27 := from_test (by decide) row20 grid20

end Window.Address
