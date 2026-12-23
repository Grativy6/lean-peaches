import Certified
namespace Window.Roots
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem roots91 : Certificate 91 32 89 := by decide +kernel

end Window.Roots
