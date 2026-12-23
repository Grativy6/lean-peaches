import Words
namespace Window.EvenRoot
open Window.Turn
set_option maxHeartbeats 2200000

theorem pass20_0 : exactWord 10 0 25=true := by decide +kernel

theorem one_at_32 : ones (readWord 10 0 25) 5 = 1 <<< 147848581 := by decide +kernel

end Window.EvenRoot
