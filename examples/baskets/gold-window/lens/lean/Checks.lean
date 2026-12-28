import Lower

namespace Checks
open Dial Fence Shell Sector Direction Sieve Race Horizon Shift Weave Echo Double Plate Rays Fine Lower
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {n m i j k a b c d p q u v x y r s h : Int}

theorem insufficient : ¬Works 16 := by rw [Rays.minimum];decide
theorem sufficient : Works 17 := (Rays.minimum _).mpr (by decide)
theorem cost (m : Int) : (∀ i,m≤i → SafeThrough 4184 i) ↔ 1538≤m := threshold
theorem aliases : tag (2^16) 51 205=tag (2^16) 52 209 := by decide +kernel
theorem split : tag (2^17) 51 205≠tag (2^17) 52 209 := by decide +kernel
theorem exact_minimum : SafeThrough 4184 963 := Lower.minimum.1
theorem short : ¬SafeThrough 4184 962 := earlier (by decide) (by decide)
theorem last : display 1537 1=display 1537 4182 := agree.mp last_failure
theorem stable : SafeThrough 4184 1538 := tail (by decide)
end Checks
