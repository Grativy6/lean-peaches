import TurnResults

namespace ExtraRun
open Window.Turn

def tail (j : ℕ) := if j=0 then 85457 else 20105

set_option maxHeartbeats 1600000 in
theorem low_even : root 0 (precision 28) % 2^18 = tail 0 := by
  rw [←((word_iff 0 28).mp stream0).1]
  decide +kernel

set_option maxHeartbeats 1600000 in
theorem low_odd : root 1 (precision 28) % 2^18 = tail 1 := by
  rw [←((word_iff 1 28).mp stream1).1]
  decide +kernel

theorem last {j : ℕ} (small : j<2) :
    root j (precision 28) % 2^18 = tail j := by
  interval_cases j
  · exact low_even
  · exact low_odd

end ExtraRun
