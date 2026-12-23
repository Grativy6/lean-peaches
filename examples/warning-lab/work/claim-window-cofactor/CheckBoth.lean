import SmallScreen
noncomputable section
namespace Window.Cofactor
open Window.K Window.Warning Window.Inside Finset

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem proof0 : verify 0 429=true := by decide +kernel
theorem proof1 : verify 429 429=true := by decide +kernel
theorem proof2 : verify 858 429=true := by decide +kernel
theorem proof3 : verify 1287 429=true := by decide +kernel
theorem proof4 : verify 1716 429=true := by decide +kernel
theorem proof5 : verify 2145 429=true := by decide +kernel
theorem proof6 : verify 2574 429=true := by decide +kernel
theorem proof7 : verify 3003 429=true := by decide +kernel
theorem proof8 : verify 3432 429=true := by decide +kernel
theorem proof9 : verify 3861 429=true := by decide +kernel
theorem proof10 : verify 4290 429=true := by decide +kernel
theorem proof11 : verify 4719 429=true := by decide +kernel
theorem proof12 : verify 5148 429=true := by decide +kernel
theorem proof13 : verify 5577 429=true := by decide +kernel
theorem proof14 : verify 6006 429=true := by decide +kernel

theorem covered {r : ℕ} (small : r<6435) :
    test 0 r=true ∧ test 1 r=true := by
  by_cases g0 : r < 429
  · exact part_spec proof0 (by omega) g0
  by_cases g1 : r < 858
  · exact part_spec proof1 (by omega) g1
  by_cases g2 : r < 1287
  · exact part_spec proof2 (by omega) g2
  by_cases g3 : r < 1716
  · exact part_spec proof3 (by omega) g3
  by_cases g4 : r < 2145
  · exact part_spec proof4 (by omega) g4
  by_cases g5 : r < 2574
  · exact part_spec proof5 (by omega) g5
  by_cases g6 : r < 3003
  · exact part_spec proof6 (by omega) g6
  by_cases g7 : r < 3432
  · exact part_spec proof7 (by omega) g7
  by_cases g8 : r < 3861
  · exact part_spec proof8 (by omega) g8
  by_cases g9 : r < 4290
  · exact part_spec proof9 (by omega) g9
  by_cases g10 : r < 4719
  · exact part_spec proof10 (by omega) g10
  by_cases g11 : r < 5148
  · exact part_spec proof11 (by omega) g11
  by_cases g12 : r < 5577
  · exact part_spec proof12 (by omega) g12
  by_cases g13 : r < 6006
  · exact part_spec proof13 (by omega) g13
  exact part_spec proof14 (by omega) small

end Window.Cofactor
