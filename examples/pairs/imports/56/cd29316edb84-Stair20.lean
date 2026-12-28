import Panels20
namespace Twenty
open Window.Address
set_option maxHeartbeats 24000000
set_option maxRecDepth 32000
set_option Elab.async false

theorem test_first : tested first 0=true := by decide +kernel
theorem test_middle : tested middle 1=true := by decide +kernel
theorem test_five : tested five 11=true := by decide +kernel

theorem all_seven (d N : Nat) (D : 6≤d) : good d N first := ready test_first d N D
theorem all_six (d N : Nat) (D : 7≤d) : good d N middle := ready test_middle d N D
theorem all_five (d N : Nat) (D : 17≤d) : good d N five := ready test_five d N D

end Twenty
