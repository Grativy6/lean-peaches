import SmallGate

namespace Window.Samples
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 1200000

theorem pc4 : PairCheck 4 := by decide +kernel
theorem pc5 : PairCheck 5 := by decide +kernel
theorem pc6 : PairCheck 6 := by decide +kernel
theorem pc7 : PairCheck 7 := by decide +kernel

end Window.Samples
