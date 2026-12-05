import clients.GridCover
import clients.TurnLimits

/-! # Strict descent for the moving pair at every positive cutoff

The same-window conclusion is sharp at H = 2. The first cutoff still admits
a strict improvement when the turn pays for a larger window. -/

namespace CleanPeaches.PrimeTurn
open MovingPair

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem first_windows : ∀ n : Fin 64, 2 ≤ n.val → n.val ≠ 4 →
    2*(n.val+4) ≤ (base n.val).window n.val ∧
      (base n.val).window n.val < (n.val+3)*(n.val+4) := by decide +kernel

/-- The fixed-window signed gradient of the original row never vanishes at H ≥ 2. -/
theorem signal_from_two {H : ℕ} (hH : 2 ≤ H) : cross H ((base H).window H) ≠ 0 := by
  by_cases four : H = 4
  · subst H
    rw [show (base 4).window 4 = 15 by decide +kernel]
    have : Fact (Nat.Prime 13) := ⟨by decide⟩
    have h := cross_norm (H := 4) (W := 15) (p := 13) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    intro zero
    rw [zero,padicNorm.zero] at h
    norm_num at h
  have band : 2*(H+4) ≤ (base H).window H ∧ (base H).window H < (H+3)*(H+4) := by
    by_cases high : 64 ≤ H
    · exact TurnGrid.actual_band_from_64 high
    · exact first_windows ⟨H,by omega⟩ hH four
  exact cross_ne_zero (by omega) band.1 band.2

private theorem slack_from_two {H : ℕ} (hH : 2 ≤ H) :
    (base H).amplitude^2 < ((base H).window H : ℚ) := by
  by_cases large : 4 ≤ H
  · exact window_slack large
  · interval_cases H <;> decide +kernel

/-- At every cutoff H ≥ 2, arbitrarily small nonzero rational turns in the original two
labels strictly improve the true finite bill, keep its original window and preserve the prefix. -/
theorem every_cutoff {H : ℕ} (hH : 2 ≤ H) {ε : ℚ} (radius : 0 < ε) :
    ∃ a : ℚ, 0 < |a| ∧ |a| ≤ ε ∧ |a| ≤ halfStep H ∧ (row H a).FitsThrough H ∧
      (row H a).window H = (base H).window H ∧ (row H a).bill H < (base H).bill H :=
  tiny_descent_of (slack_from_two hH) (signal_from_two hH) radius

/-- At one the bill's ceiling is exact. Every nonzero turn enlarges its window. -/
theorem first_window_grows {a : ℚ} (ha : a ≠ 0) : (base 1).window 1 < (row 1 a).window 1 := by
  have paid : (9 : ℚ) < (row 1 a).amplitude^2 := by
    rw [turn_amplitude,show (base 1).amplitude = 3 by decide +kernel]
    norm_num
    nlinarith only [abs_pos.mpr ha,sq_nonneg |a|]
  have upper : (row 1 a).amplitude^2 ≤ ((row 1 a).window 1 : ℚ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  rw [show (base 1).window 1 = 9 by decide +kernel]
  exact_mod_cast paid.trans_le upper

/-- Including H = 1, some turn always lowers the finite bill in its own window. -/
theorem every_positive {H : ℕ} (hH : 0 < H) :
    ∃ a : ℚ, 0 < |a| ∧ (row H a).FitsThrough H ∧ (row H a).bill H < (base H).bill H := by
  by_cases high : 2 ≤ H
  · obtain ⟨a,hn,_,_,fit,_,better⟩ := every_cutoff high (by decide : (0 : ℚ) < 1)
    exact ⟨a,hn,fit,better⟩
  · have eq : H = 1 := by omega
    subst H
    exact ⟨-(1/8),by norm_num,fits 1 (-(1/8)),by decide +kernel⟩

end CleanPeaches.PrimeTurn
