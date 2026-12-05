import clients.PaidWindow
import clients.DyadicGrowth
import clients.WindowInvestment

open CleanPeaches Finset ResidueRow MovingPair PaidWindow

/- The original two moving labels also pay their 26 extra cells at seventeen. -/
set_option maxRecDepth 20000 in
example :
    let old := base 17
    let next := MovingPair.row 17 (1/40)
    old.window 17 = 145 ∧ next.window 17 = 171 ∧
    16/10000 < old.bill 17-through next 145 ∧
    7/10000 < extra next 145 171 ∧ extra next 145 171 < 8/10000 ∧ next.bill 17 < old.bill 17 := by
  decide +kernel

/- The larger, multi-label turn pays all 147 new cells. Intervals here are
outward bounds on three distinct exact rationals. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
example :
    let old := base 17
    let next := dyadic 17
    let saving := old.bill 17-through next 145
    let cost := extra next 145 292
    let net := old.bill 17-next.bill 17
    old.window 17 = 145 ∧ next.window 17 = 292 ∧
    13844/1000000 < saving ∧ saving < 13845/1000000 ∧
    2074/1000000 < cost ∧ cost < 2075/1000000 ∧
    11769/1000000 < net ∧ net < 11770/1000000 ∧
    (next.bill 17)^2 < (old.bill 17)^2 ∧ (old.bill 17)^2 < 18 := by decide +kernel

/- A single two-label transfer buys one cell, with a positive net receipt. -/
example :
    let old := base 3
    let next := switched 3 (1/6)
    old.window 3 = 14 ∧ next.window 3 = 15 ∧
    old.bill 3-through next 14 = 701/78624 ∧ extra next 14 15 = 1/8640 ∧
    old.bill 3-next.bill 3 = 6919/786240 := by decide +kernel

/- Counting the new cells can reverse the decision. -/
example :
    let old := base 7
    let next := switched 7 (3/64)
    old.window 7 = 37 ∧ next.window 7 = 39 ∧
    through next 37 < old.bill 7 ∧ old.bill 7 < next.bill 7 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
theorem three_whole_energy : (dyadic 3).energy + 1/100 < (base 3).energy := by
  have head := energy_lower (H := 3) (by decide) 1000000000 1024 (by decide)
  have counted : gainUnits (gain 3) 1000000000 1024 = 36484998 := by decide +kernel
  rw [counted] at head
  norm_num at head
  linarith only [head]

#print axioms CleanPeaches.PaidWindow.dyadic_ledger
#print axioms CleanPeaches.PaidWindow.fitted_band
#print axioms CleanPeaches.PaidWindow.midpoint_discount
#print axioms CleanPeaches.PaidWindow.window_growth
#print axioms CleanPeaches.PaidWindow.always_expands
#print axioms CleanPeaches.PaidWindow.square_with_tail
#print axioms CleanPeaches.PaidWindow.nonvanishing_of_late_square
#print axioms CleanPeaches.WindowInvestment.rate_at_cutoff
#print axioms three_whole_energy
