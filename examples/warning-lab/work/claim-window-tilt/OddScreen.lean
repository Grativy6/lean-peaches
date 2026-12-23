import TwoStreamsHere
namespace Window.Turn

-- The kernel checks both sides of the square and the full word mask.
set_option maxHeartbeats 1200000 in
theorem stream1 : verifyWord 1 28=true := by decide +kernel

end Window.Turn
