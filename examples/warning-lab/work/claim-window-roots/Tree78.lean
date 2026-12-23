import Certified
namespace Window.Roots
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem roots78 : Certificate 78 32 76 := by decide +kernel

end Window.Roots
