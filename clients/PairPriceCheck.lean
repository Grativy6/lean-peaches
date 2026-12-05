import clients.ResiduePairMoment

open CleanPeaches.ResiduePairMoment
open Finset

example : meanSquare 10 11 = 37/2 := by decide +kernel
example : meanSquare 10 12 = 62/3 := by decide +kernel
example : meanSquare 4 6 = 14/3 := by decide +kernel
example : meanSquare 7 7 = 0 := by decide +kernel
example : meanSquare 1 1 = 0 := by decide +kernel
example : (∑ k ∈ range 12, squareAt 4 6 k) = 56 := by decide +kernel
example : (∑ k ∈ range 110, squareAt 10 11 k) = 2035 := by
  change (∑ k ∈ range (Nat.lcm 10 11), squareAt 10 11 k) = _
  rw [period_sum (by decide) (by decide)]
  decide +kernel

example : |(∑' i : ℕ, (weightedAt 10 11 (11000+i) : ℝ)) - (37/22000)| ≤ 37/2200200 := by
  have bound := (weighted_tail (a := 10) (b := 11) (K := 11000)
    (by decide) (by decide) (by decide)).2
  have pm : meanSquare 10 11 = 37/2 := by decide +kernel
  rw [pm, show Nat.lcm 10 11 = 110 by decide] at bound
  norm_num at bound ⊢
  exact bound

#print axioms CleanPeaches.ResiduePairMoment.period_sum
#print axioms CleanPeaches.PeriodicTail.enclosure
#print axioms CleanPeaches.ResiduePairMoment.weighted_tail
