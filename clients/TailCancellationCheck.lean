import clients.MertensEnvelope
import clients.DyadicRates

open Finset CleanPeaches CleanPeaches.MovingPair CleanPeaches.PaidWindow
open CleanPeaches.TailCancellation CleanPeaches.MertensEnvelope

namespace TailCancellationCheck

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
theorem signs_at_seventeen :
    ((Ioc 34 292).filter (fun k ↦ err 17 k*err 34 k < 0)).card = 91 ∧
    ((Ioc 34 292).filter (fun k ↦ 0 < err 17 k*err 34 k)).card = 167 ∧
    err 17 37 = 5868/85085 ∧ err 34 37 = -302679716/2865149859 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
theorem tighter_budget :
    (dyadic 17).window 17 = 292 ∧
    (dyadic 17).bill 17 < 23/1000 ∧ 23/1000 < aligned 17 292 ∧
    2475/1000000 < credit 17 292 ∧ credit 17 292 < 2476/1000000 ∧
    9/1000 < mismatch 17 292 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
theorem full_aligned_below_one : (∑' i, (alignedCell 17 i : ℝ)) < 1 := by
  have pair : (base 17).amplitude + (base 34).amplitude ≤ 36 := by decide +kernel
  have cap (k : ℕ) : magnitude 17 k ≤ 18 := by
    have short := (base 17).amplitude_bounds k
    have long := (base 34).amplitude_bounds k
    change (|1-(base 17).value k| + |1-(base 34).value k|)/2 ≤ 18
    linarith only [pair,short,long]
  have head : aligned 17 384 < 1/10 := by decide +kernel
  have tail := aligned_tail 17 384 cap
  have measured : (aligned 17 384 : ℝ) < 1/10 := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_lt (K:=ℝ)).mpr head
  norm_num at tail
  linarith only [measured,tail]

example (k : ℕ) (pos : 0 < k) : err 17 k =
    ∑ j ∈ Ioc 0 (k/18), (mertens (k/j) + drift 17) := lap_reading 17 k pos

#print axioms CleanPeaches.TailCancellation.square_iff
#print axioms CleanPeaches.TailCancellation.best_and_worst
#print axioms CleanPeaches.TailCancellation.prime_step
#print axioms CleanPeaches.TailCancellation.adjacent_floor
#print axioms CleanPeaches.TailCancellation.whole_le_aligned
#print axioms CleanPeaches.MertensEnvelope.lap_reading
#print axioms CleanPeaches.MertensEnvelope.signed_caps
#print axioms CleanPeaches.MertensEnvelope.block_bound
#print axioms CleanPeaches.MertensEnvelope.two_caps
#print axioms CleanPeaches.DyadicRates.doubling_classes
#print axioms signs_at_seventeen
#print axioms tighter_budget
#print axioms full_aligned_below_one

end TailCancellationCheck
