import JoinedMask
namespace EarlySignal
open Window.EvenRoot
set_option maxHeartbeats 4000000
theorem reading20_0 : Report (word 10 0 (digits 10 25)) 32 147848581 1 := by
  rw [←((exact_test _ _ _).mp pass20_0).1]
  apply observe (j:=5) (by decide)
  decide +kernel
end EarlySignal
