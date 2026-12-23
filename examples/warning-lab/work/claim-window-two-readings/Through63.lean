import Batches

/- Fresh evaluations of the two-sample search. No previously checked
   list is substituted. The run count stays unbounded. -/
namespace Window.Samples
open Window.Warning Window.K
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

private theorem row31_0 : group 31 0 := by decide +kernel
private theorem row31_1 : group 31 1 := by decide +kernel
private theorem row31_2 : group 31 2 := by decide +kernel
private theorem row31_3 : group 31 3 := by decide +kernel
theorem empty63 : later 31 = [] :=
  gather 31 (by decide) row31_0 row31_1 row31_2 row31_3

end Window.Samples
