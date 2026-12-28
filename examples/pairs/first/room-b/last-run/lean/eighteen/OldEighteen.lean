import Anchor16
import Meters20
noncomputable section
namespace Window.Exponents
open Window.K Window.Warning Window.Inside Finset

set_option exponentiation.threshold 2000000
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem by_stage {m k v : ℕ} {s : List Meter}
    (first : Tight m) (positive : 0<m) (factor : 0<k)
    (ok : Safe 16 s) (dest : m*k=v)
    (div : aligned (m*k) s=true) (new : adds m k s=true) :
    Tight v := by
  subst v
  exact lift first positive factor ok div new

theorem stage1 : Tight 1441440 := by
  exact by_stage anchor (k:=2) (by decide) (by decide)
    safeSet1 (by decide) (by decide +kernel) (by decide +kernel)

theorem stage2 : Tight 4324320 := by
  exact by_stage stage1 (k:=3) (by decide) (by decide)
    safeSet2 (by decide) (by decide +kernel) (by decide +kernel)

theorem stage3 : Tight 21621600 := by
  exact by_stage stage2 (k:=5) (by decide) (by decide)
    safeSet3 (by decide) (by decide +kernel) (by decide +kernel)

theorem stage4 : Tight 367567200 := by
  exact by_stage stage3 (k:=17) (by decide) (by decide)
    safeSet4 (by decide) (by decide +kernel) (by decide +kernel)

theorem stage5 : Tight 6983776800 := by
  exact by_stage stage4 (k:=19) (by decide) (by decide)
    safeSet5 (by decide) (by decide +kernel) (by decide +kernel)

theorem stage6 : Tight 160626866400 := by
  exact by_stage stage5 (k:=23) (by decide) (by decide)
    safeSet6 (by decide) (by decide +kernel) (by decide +kernel)

theorem stage7 : Tight 4658179125600 := by
  exact by_stage stage6 (k:=29) (by decide) (by decide)
    safeSet7 (by decide) (by decide +kernel) (by decide +kernel)

theorem stage8 : Tight 144403552893600 := by
  exact by_stage stage7 (k:=31) (by decide) (by decide)
    safeSet8 (by decide) (by decide +kernel) (by decide +kernel)

theorem sixteen_period : Nat.lcmUpto 16=720720 := constants.1
theorem thirty_two_period : Nat.lcmUpto 32=144403552893600 := by decide +kernel

theorem full : Tight (Nat.lcmUpto 32) := by rw [thirty_two_period];exact stage8

end Window.Exponents
