module

import CleanPeaches
import New.Reduction.ShortAndEnough
import New.Spanning.Frames.StandardLevel
import Mathlib.Tactic

/-- The precise public entry and the declarations read by the ordinary endpoint. -/
example : _root_.RiemannHypothesis := CleanPeaches.riemannHypothesis

#check CleanPeaches.rh_iff_right
#check CleanPeaches.primeClassBound
#check CleanPeaches.zeta_right_of_primeClassBound
#check New.Floors.IntegralPlace.IsLargeLatticeData.groupMeasure_boxSet_le
#check New.Data.enough_forms
#check New.eventually_primeRemainder_le_mul_rpow
#check CleanPeaches.riemannHypothesis

/-- Reflection of a polynomial around 1/2 permits two distinct off-line roots. -/
example : (∀ z : ℚ, ((1-z)-1/4)*((1-z)-3/4) = (z-1/4)*(z-3/4)) ∧
    ((1/4 : ℚ)-1/4)*(1/4-3/4) = 0 ∧ ((3/4 : ℚ)-1/4)*(3/4-3/4) = 0 ∧
      (1/4 : ℚ) ≠ 1/2 ∧ (3/4 : ℚ) ≠ 1/2 := by
  refine ⟨fun z ↦ by ring, ?_⟩
  norm_num

example : 9239 % 8 = 7 ∧ Nat.Coprime 9239 18480 ∧ 8 ∣ 18480 := by decide

#print axioms CleanPeaches.riemannHypothesis
#print axioms CleanPeaches.rh_iff_right
