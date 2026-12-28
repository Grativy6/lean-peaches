import Double

namespace Plate
open Dial Fence Shell Sector Direction Sieve Race Horizon Shift Weave Echo Double
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {n m i j k a b c d p q u v x y r s h : Int}

theorem third : display 3 5=display 3 18 := by decide +kernel
theorem fourth : display 4 8=display 4 21 := by decide +kernel
theorem through (m : Int) (h : 0<m) : Block 377 m ↔ 87≤m := all377 h
theorem drift (m : Int) (h : 0<m) : Block 17 m ↔ 5≤m := all17 h
theorem from_one (m : Int) (h : 0<m) : SafeThrough 17 m ↔ 3≤m := tiny h
theorem coarser : SafeThrough 24 5 := contrary.1
theorem finer : ¬ SafeThrough 24 6 := contrary.2
theorem projected : points 28=12 := by decide +kernel
theorem scaled : unscaled 7 28=true := scale_echo.1
theorem phase : unscaled 7 21=false := scale_echo.2
theorem middle : tally routes49 (7,0)=2 := by decide +kernel
theorem mixed_prime : tally routes91 (1,9)=2 := by decide +kernel
theorem split : mul seven (star seven)=(7,0) := by decide +kernel
theorem difference : fib 22=17711 := by decide +kernel
theorem changed : display 10000 7921=(3,3167) := by decide +kernel
end Plate
