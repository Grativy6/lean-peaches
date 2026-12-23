import Certified
namespace Window.Roots
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem roots110 : Certificate 110 32 108 := by decide +kernel

end Window.Roots
