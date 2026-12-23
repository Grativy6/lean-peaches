import LaterLabels

namespace Window.Missing
open Window.K Window.Warning Window.Address Window.Turn Window.EvenRoot
set_option maxHeartbeats 15000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048

theorem positions :
    Scale.free 7=10 ∧ Scale.free 23=27 := by decide +kernel

theorem cost46 : Window.EvenRoot.size 23 0+46≤(2:ℤ)^1024 := by decide +kernel

end Window.Missing
