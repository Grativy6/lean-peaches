import Batches

/- Fresh evaluations of the two-sample search. No previously checked
   list is substituted. The run count stays unbounded. -/
namespace Window.Samples
open Window.Warning Window.K
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

private theorem row27_0 : group 27 0 := by decide +kernel
private theorem row27_1 : group 27 1 := by decide +kernel
private theorem row27_2 : group 27 2 := by decide +kernel
private theorem row27_3 : group 27 3 := by decide +kernel
theorem empty55 : later 27 = [] :=
  gather 27 (by decide) row27_0 row27_1 row27_2 row27_3

private theorem row28_0 : group 28 0 := by decide +kernel
private theorem row28_1 : group 28 1 := by decide +kernel
private theorem row28_2 : group 28 2 := by decide +kernel
private theorem row28_3 : group 28 3 := by decide +kernel
theorem empty57 : later 28 = [] :=
  gather 28 (by decide) row28_0 row28_1 row28_2 row28_3

private theorem row29_0 : group 29 0 := by decide +kernel
private theorem row29_1 : group 29 1 := by decide +kernel
private theorem row29_2 : group 29 2 := by decide +kernel
private theorem row29_3 : group 29 3 := by decide +kernel
theorem empty59 : later 29 = [] :=
  gather 29 (by decide) row29_0 row29_1 row29_2 row29_3

private theorem row30_0 : group 30 0 := by decide +kernel
private theorem row30_1 : group 30 1 := by decide +kernel
private theorem row30_2 : group 30 2 := by decide +kernel
private theorem row30_3 : group 30 3 := by decide +kernel
theorem empty61 : later 30 = [] :=
  gather 30 (by decide) row30_0 row30_1 row30_2 row30_3

end Window.Samples
