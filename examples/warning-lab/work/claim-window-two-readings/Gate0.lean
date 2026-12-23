import SmallGate

namespace Window.Samples
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 1200000

theorem pc0 : PairCheck 0 := by decide +kernel
theorem pc1 : PairCheck 1 := by decide +kernel
theorem pc2 : PairCheck 2 := by decide +kernel
theorem pc3 : PairCheck 3 := by decide +kernel

end Window.Samples
