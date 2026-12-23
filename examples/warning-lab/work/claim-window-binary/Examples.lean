import AnyJump

/- An odd and even exception, a large jump and a small stopping test. -/
namespace Window.Binary
open Window.Warning
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem two_controls :
    jump 2 6 = 26 ∧ jump 2 26 = 90 ∧ jump 2 90 = 90 := by decide +kernel

theorem three_controls : jump 3 8 = 23 ∧ jump 3 23 = 23 := by decide +kernel

theorem fourteen_step : jump 14 30 = 134217757 := by decide +kernel

theorem sixteen_step : jump 16 34 = 2881672198 := by
  rw [agree 4 34 (by decide)]
  decide +kernel

theorem after_thirteen (n : Nat) (lo : 28 ≤ n) : ¬Extra n 13 :=
  stop_odd 6 28 (by decide) (by decide) (by decide +kernel) n lo

end Window.Binary
