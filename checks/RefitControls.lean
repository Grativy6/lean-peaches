import CleanPeaches.RefitBudget

open CleanPeaches.Refit

example : best 5 2 1 = 1 ∧ quadratic 5 2 1 (1/2) = 13/4 ∧ quadratic 5 2 1 2 = 1 := by
  norm_num [best,quadratic]

example (t : ℝ) (h₁ : t ≤ 1) : 2 ≤ quadratic 5 2 1 t := by
  unfold quadratic
  nlinarith [sq_nonneg (t-1)]

example : best 7 7 0 = 7 ∧ ∀ t : ℝ, quadratic 7 7 0 t = 7 := by
  constructor
  · norm_num [best]
  · intro t; unfold quadratic; ring

#print axioms CleanPeaches.Refit.bounded_iff
#print axioms CleanPeaches.Refit.rational_budget_iff
#print axioms CleanPeaches.Refit.rh_of_late_best
