import JoinedMask
namespace EarlySignal
open Window.EvenRoot
set_option maxHeartbeats 4000000
theorem reading20_1 : Report (word 10 1 (digits 10 25)) 27 60971821 1 := by
  rw [←((exact_test _ _ _).mp pass20_1).1]
  apply observe (j:=4) (by decide)
  decide +kernel
end EarlySignal
