import SmallGate

namespace Window.Samples
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 1200000

theorem pc12 : PairCheck 12 := by decide +kernel
theorem pc13 : PairCheck 13 := by decide +kernel
theorem pc14 : PairCheck 14 := by decide +kernel
theorem pc15 : PairCheck 15 := by decide +kernel

end Window.Samples
