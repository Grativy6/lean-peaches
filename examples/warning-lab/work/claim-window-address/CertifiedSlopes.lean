import LiftingRule

namespace Window.Address
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000

theorem lift16 : From 16 4 0 0 :=
  stable (by decide) (by decide) (by decide +kernel)
theorem lift18 : From 18 4 5 6 :=
  borderline (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lift20 : From 20 4 4 5 :=
  borderline (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem slow18 : Regular 18 4 6 6 37 := (regular_iff _ _ _ _ _).mpr (by decide +kernel)
theorem linked20 : Regular 20 4 5 5 18 := (regular_iff _ _ _ _ _).mpr (by decide +kernel)
theorem simple16 : Regular 16 4 0 0 8 := (regular_iff _ _ _ _ _).mpr (by decide +kernel)
theorem near18 : Regular 18 4 5 6 37 := (regular_iff _ _ _ _ _).mpr (by decide +kernel)
theorem near20 : Regular 20 4 4 5 18 := (regular_iff _ _ _ _ _).mpr (by decide +kernel)

end Window.Address
