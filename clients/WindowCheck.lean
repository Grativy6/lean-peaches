import clients.GrowthBarrier
import clients.AnchorTransfer
import clients.EveryCutoff

open CleanPeaches MovingPair PrefixRigidity ResidueRow

example {H : ℕ} (hH : 0 < H) (r : ResidueRow) (fit : r.FitsThrough H)
    (same : r.window H = (base H).window H) : (base H).bill H-r.bill H < 4 := by
  simpa only [same,sub_self,zero_add,mul_one] using MinimumWindow.saving_lt_window hH fit

example {H : ℕ} (hH : 0 < H) (r : ResidueRow) (fit : r.FitsThrough H)
    (same : r.amplitude = (base H).amplitude) (k : ℕ) : r.coeff k = (base H).coeff k :=
  unique_minimum hH fit same k

set_option maxRecDepth 12000 in
example :
    let a : ℚ := 1/210
    let old := base 7
    let cheap := AnchorTransfer.moved 7 a
    let other := AnchorTransfer.moved 7 (-a)
    cheap.amplitude-old.amplitude = 1/210 ∧ other.amplitude-old.amplitude = 17/210 ∧
    old.value 8-cheap.value 8 = 4/105 ∧ other.value 8-old.value 8 = 4/105 ∧
    cheap.window 7 = 37 ∧ old.window 7 = 37 ∧ other.window 7 = 38 ∧
    cheap.bill 7 < old.bill 7 ∧ old.bill 7 < other.bill 7 := by decide +kernel

-- At five the lower amplitude price gives the worse finite bill.
example :
    let cheap := AnchorTransfer.moved 5 (1/60)
    let other := AnchorTransfer.moved 5 (-(1/60))
    cheap.amplitude-(base 5).amplitude = 1/60 ∧
    other.amplitude-(base 5).amplitude = 13/60 ∧
    (base 5).bill 5 < cheap.bill 5 ∧ other.bill 5 < (base 5).bill 5 := by decide +kernel

#print axioms CleanPeaches.PrefixRigidity.forced
#print axioms CleanPeaches.PrefixRigidity.excess_price
#print axioms CleanPeaches.PrefixRigidity.unique_minimum
#print axioms CleanPeaches.AnchorTransfer.optimal_funded
#print axioms CleanPeaches.MinimumWindow.saving_lt_window
#print axioms CleanPeaches.MinimumWindow.rates
#print axioms CleanPeaches.MinimumWindow.vanishing_of_meanAbs
