import Certified
namespace Window.Roots
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem roots123 : Certificate 123 32 121 := by decide +kernel

end Window.Roots
