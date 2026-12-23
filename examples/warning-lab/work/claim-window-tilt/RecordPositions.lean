import RunRecord
namespace Window.Turn

set_option maxHeartbeats 1200000

theorem only_even : blocks (newton (seed 0) 28) mask0=1 <<< 55081218 := by
  decide +kernel

theorem only_odd : blocks (newton (seed 1) 28) mask1=1 <<< 57787263 := by
  decide +kernel

theorem even_record : UniqueLongest (root 0 (precision 28)) 27 55081218 := by
  rw [←widths.1,←((word_iff _ _).mp stream0).1]
  exact single only_even

theorem odd_record : UniqueLongest (root 1 (precision 28)) 28 57787263 := by
  have h := single only_odd
  rw [widths.2,((word_iff _ _).mp stream1).1] at h
  exact h

end Window.Turn
