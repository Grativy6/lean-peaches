import JoinedMask
namespace EarlySignal
open Window.EvenRoot
set_option maxHeartbeats 4000000
theorem reading18_0 : Report (word 9 0 (digits 9 25)) 30 48946543 0 := by
  rw [←((exact_test _ _ _).mp pass18_0).1]
  apply observe (j:=4) (by decide)
  decide +kernel
end EarlySignal
