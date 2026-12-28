import JoinedMask
namespace EarlySignal
open Window.EvenRoot
set_option maxHeartbeats 4000000
theorem reading18_1 : Report (word 9 1 (digits 9 25)) 26 183432127 0 := by
  rw [←((exact_test _ _ _).mp pass18_1).1]
  apply observe (j:=4) (by decide)
  decide +kernel
end EarlySignal
