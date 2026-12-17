import Mathlib.Tactic

/-! A control on the scalar inference only. It makes no claims about
which scalars are realized by prime sums. -/
namespace TwoTotals

/-- Given only two upper bounds, every proposed slope fits after one
common correction. The same intercept is used for the two observations. -/
theorem upper_only (a b h u v t : ℝ) (ha : 0 < a) (hh : 0 < h) :
    ∃ c : ℝ, a*((b+1)*t+h*c) ≤ u ∧ a*(b*t+h*c) ≤ v := by
  let z := min (u/a-(b+1)*t) (v/a-b*t)
  refine ⟨z/h,?_,?_⟩
  · rw [mul_div_cancel₀ _ hh.ne',← le_div_iff₀' ha]
    linarith only [show z ≤ u/a-(b+1)*t from min_le_left _ _]
  · rw [mul_div_cancel₀ _ hh.ne',← le_div_iff₀' ha]
    linarith only [show z ≤ v/a-b*t from min_le_right _ _]

theorem same_ceiling : ∀ t : ℝ, ∃ s r : ℝ, s ≤ 1 ∧ r ≤ 1 ∧ s - r = t := by
  intro t
  obtain ⟨c,x,y⟩ := upper_only 1 1 1 1 1 t one_pos one_pos
  exact ⟨_,_,x,y,by ring⟩

end TwoTotals
