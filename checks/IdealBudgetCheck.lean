module

import CleanPeaches.ResidueMultipliers
import CleanPeaches.OuterChart
import Mathlib.Tactic

open CleanPeaches CleanPeaches.ResidueMultipliers MeasureTheory

namespace IdealBudgetCheck

/-- Independent, exhaustive acceptance test. Coordinates are signed; a is a representative. -/
private def byEnumeration (q : ℕ) (xs : List ℤ) : ℕ :=
  ((List.range q).filter (fun a ↦ xs.all (fun x ↦ decide ((q : ℤ) ∣ (a : ℤ) * x)))).length

private def allPairs := (List.range 4).flatMap fun x ↦ (List.range 4).map fun y ↦ [(x : ℤ), (y : ℤ)]

/-- At q=4, twelve pairs have weight one, three have weight two and one has weight four. -/
theorem four_by_four :
    allPairs.map (content 4) = allPairs.map (byEnumeration 4) ∧
      ((allPairs.map (content 4)).count 1, (allPairs.map (content 4)).count 2,
       (allPairs.map (content 4)).count 4) = (12,3,1) ∧
      (allPairs.map (content 4)).sum = 22 := by decide

/-- The nested divisibility boxes have 16, 4, and 1 cells. Charging their full
index at each layer gives a budget of 28 before division by 16. -/
theorem nested_box_budget :
    ((allPairs.filter (fun v ↦ v.all (fun a ↦ decide ((1 : ℤ) ∣ a)))).length,
     (allPairs.filter (fun v ↦ v.all (fun a ↦ decide ((2 : ℤ) ∣ a)))).length,
     (allPairs.filter (fun v ↦ v.all (fun a ↦ decide ((4 : ℤ) ∣ a)))).length) = (16,4,1) ∧
     16 * 1 + 4 * 2 + 1 * 4 = 28 := by decide

example : content 12 [-6, 9] = 3 ∧ content 17 [0, 34] = 17 ∧ content 1 [] = 1 := by decide

/-- The other coordinate cannot stand in for the one read by the bound.
The Dirac mass at this vector puts full mass on the singular chosen entry. -/
example :
    let x : Fin 2 → ℤ := ![1, 0]
    (∀ᵐ y ∂Measure.dirac x, IsUnit (y 0)) ∧ ¬ (∀ᵐ y ∂Measure.dirac x, IsUnit (y 1)) := by
  simp [ae_dirac_eq]

end IdealBudgetCheck

#print axioms CleanPeaches.ResidueMultipliers.count
#print axioms CleanPeaches.ResidueMultipliers.enumerate
#print axioms CleanPeaches.Quadric.ChartData.unitBox_content_le
#print axioms CleanPeaches.Quadric.ChartData.Measures.chartBox_le_idealSeries
