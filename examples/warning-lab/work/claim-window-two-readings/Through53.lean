import Batches

/- Fresh evaluations of the two-sample search. No previously checked
   list is substituted. The run count stays unbounded. -/
namespace Window.Samples
open Window.Warning Window.K
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

private theorem row21_0 : group 21 0 := by decide +kernel
private theorem row21_1 : group 21 1 := by decide +kernel
private theorem row21_2 : group 21 2 := by decide +kernel
private theorem row21_3 : group 21 3 := by decide +kernel
theorem empty43 : later 21 = [] :=
  gather 21 (by decide) row21_0 row21_1 row21_2 row21_3

private theorem row22_0 : group 22 0 := by decide +kernel
private theorem row22_1 : group 22 1 := by decide +kernel
private theorem row22_2 : group 22 2 := by decide +kernel
private theorem row22_3 : group 22 3 := by decide +kernel
theorem empty45 : later 22 = [] :=
  gather 22 (by decide) row22_0 row22_1 row22_2 row22_3

private theorem row23_0 : group 23 0 := by decide +kernel
private theorem row23_1 : group 23 1 := by decide +kernel
private theorem row23_2 : group 23 2 := by decide +kernel
private theorem row23_3 : group 23 3 := by decide +kernel
theorem empty47 : later 23 = [] :=
  gather 23 (by decide) row23_0 row23_1 row23_2 row23_3

private theorem row24_0 : group 24 0 := by decide +kernel
private theorem row24_1 : group 24 1 := by decide +kernel
private theorem row24_2 : group 24 2 := by decide +kernel
private theorem row24_3 : group 24 3 := by decide +kernel
theorem empty49 : later 24 = [] :=
  gather 24 (by decide) row24_0 row24_1 row24_2 row24_3

private theorem row25_0 : group 25 0 := by decide +kernel
private theorem row25_1 : group 25 1 := by decide +kernel
private theorem row25_2 : group 25 2 := by decide +kernel
private theorem row25_3 : group 25 3 := by decide +kernel
theorem empty51 : later 25 = [] :=
  gather 25 (by decide) row25_0 row25_1 row25_2 row25_3

private theorem row26_0 : group 26 0 := by decide +kernel
private theorem row26_1 : group 26 1 := by decide +kernel
private theorem row26_2 : group 26 2 := by decide +kernel
private theorem row26_3 : group 26 3 := by decide +kernel
theorem empty53 : later 26 = [] :=
  gather 26 (by decide) row26_0 row26_1 row26_2 row26_3

end Window.Samples
