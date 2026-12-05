import clients.EveryCutoff
import clients.SignedWorksheet

open CleanPeaches MovingPair PrimeTurn

example (H : ℕ) (positive : 2 ≤ H) (ε : ℚ) (radius : 0 < ε) :
    ∃ a : ℚ, a ≠ 0 ∧ |a| ≤ ε ∧ (row H a).FitsThrough H ∧
      (row H a).window H = (base H).window H ∧ (row H a).bill H < (base H).bill H := by
  obtain ⟨a,nonzero,small,_,fit,window,better⟩ := every_cutoff positive radius
  exact ⟨a,abs_pos.mp nonzero,small,fit,window,better⟩

set_option maxRecDepth 10000 in
example : 167 ∣ (cross 15 169).den := by
  have : Fact (Nat.Prime 167) := ⟨by decide⟩
  have h := cross_norm (H := 15) (W := 169) (p := 167)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact IsolatedPrime.dvd_den (p := 167) (x := cross 15 169)
    ((by decide : (1 : ℚ) < 167).trans_eq h.symm)

set_option maxRecDepth 10000 in
example : (SignedWorksheet.forecast 15).mean = 175/858 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
example : cross 15 169 < 0 := by decide +kernel

#print axioms CleanPeaches.PrimeTurn.every_cutoff
#print axioms CleanPeaches.PrimeTurn.every_positive
#print axioms CleanPeaches.PrimeTurn.first_window_grows
#print axioms CleanPeaches.PrimeTurn.same_power
#print axioms CleanPeaches.SignedWorksheet.after_head
#print axioms CleanPeaches.Turn.period_mean
#print axioms CleanPeaches.SignedWorksheet.whole_difference
