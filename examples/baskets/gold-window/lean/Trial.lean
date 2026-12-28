import Race

namespace Trial
open Dial Fence Shell Sector Direction Sieve Race
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {n m i j k a b c d p q u v x y r s h : Int}

theorem first : display 1000 3=(1,-125) := by decide +kernel
theorem repeat_one : display 1000 4184=(1,-125) := by decide +kernel
theorem no_points : points 4184=0 := by decide +kernel
theorem occupied_first : display 1000 151=(4,61) := by decide +kernel
theorem occupied_again : display 1000 4332=(4,61) := by decide +kernel
theorem different : points 151=12 ∧ points 4332=18 := by decide +kernel
theorem equal_first : display 1000 268=(2,201) := by decide +kernel
theorem equal_again : display 1000 4449=(2,201) := by decide +kernel
theorem same_size : points 268=12 ∧ points 4449=12 := by decide +kernel
theorem apart : unscaled 268 4449=false := by decide +kernel
theorem original : display 1000 3025=(3,-317) := by decide +kernel
theorem hidden : display 1000 20736=(3,-317) := by decide +kernel
theorem shells : rows 3025=[55] ∧ rows 20736=[144] := by decide +kernel
theorem share_one : unscaled 3844 10609=false := by decide +kernel
theorem empty_prime : points 17=0 := by decide +kernel
end Trial
