module

public import CleanPeaches.FibreIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Tactic.NormNum

/-! Two points separate equality of mass, equality of indicators and translation invariance. -/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace CleanPeaches.FibreCheck

def lamp (on w : ZMod 2) : ℝ≥0∞ := if w = on then 1 else 0

def evenWeights : Measure (ZMod 2) := Measure.dirac 0 + Measure.dirac 1

def unequalWeights : Measure (ZMod 2) := Measure.dirac 0 + (2 : ℝ≥0∞) • Measure.dirac 1

theorem matched_point (w : ZMod 2) : lamp 0 w = lamp 1 (w + 1) := by
  simp [lamp]

/-- Either singleton has mass one, while the two readings at zero disagree. -/
theorem same_mass_different_reading :
    (∫⁻ w, lamp 0 w ∂evenWeights) = 1 ∧
    (∫⁻ w, lamp 1 w ∂evenWeights) = 1 ∧ lamp 0 0 ≠ lamp 1 0 := by
  norm_num [evenWeights, lamp, lintegral_add_measure, lintegral_dirac]

/-- Translation still pairs the points, but the unshifted totals are one and two. -/
theorem changed_measure :
    (∀ w, lamp 0 w = lamp 1 (w + 1)) ∧
    (∫⁻ w, lamp 0 w ∂unequalWeights) = 1 ∧ (∫⁻ w, lamp 1 w ∂unequalWeights) = 2 := by
  refine ⟨matched_point, ?_⟩
  norm_num [unequalWeights, lamp, lintegral_add_measure, lintegral_dirac, lintegral_smul_measure]

end CleanPeaches.FibreCheck

#print axioms CleanPeaches.Quadric.ChartData.boxReading_shift
#print axioms CleanPeaches.Quadric.ChartData.fibreMass_shift
#print axioms CleanPeaches.Quadric.ChartData.totalMass_shift
#print axioms CleanPeaches.FibreCheck.same_mass_different_reading
#print axioms CleanPeaches.FibreCheck.changed_measure
