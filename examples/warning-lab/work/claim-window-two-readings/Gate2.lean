import SmallGate

namespace Window.Samples
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 1200000

theorem pc8 : PairCheck 8 := by decide +kernel
theorem pc9 : PairCheck 9 := by decide +kernel
theorem pc10 : PairCheck 10 := by decide +kernel
theorem pc11 : PairCheck 11 := by decide +kernel

end Window.Samples
