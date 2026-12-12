import clients.HeightTwentyTwo

/-! Stock Mathlib predicate and a separate client. Their only additional
premise is the displayed height cutoff. A quantifier over all such heights
would suffice for the unbounded conclusion. -/
namespace CleanPeaches.HeightClient

def UpTo (T : ℝ) : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → (¬ ∃ n : ℕ, s = -2 * ((n:ℂ)+1)) →
    s ≠ 1 → |s.im| ≤ T → s.re = 1/2

theorem twenty_two : UpTo 22 := HeightTwentyTwo.restricted

theorem no_pole_exception (s : ℂ) (zero : riemannZeta s = 0)
    (nontrivial : ¬∃ n : ℕ, s = -2 * ((n:ℂ)+1)) (low : |s.im| ≤ 22) : s.re = 1/2 :=
  twenty_two s zero nontrivial (by rintro rfl; exact riemannZeta_one_ne_zero zero) low

theorem all_heights_iff : (∀ K : ℕ, ∃ T : ℝ, K ≤ T ∧ UpTo T) ↔
    _root_.RiemannHypothesis := by
  constructor
  · intro all s zero nontrivial off
    obtain ⟨k,big⟩ := exists_nat_gt |s.im|
    obtain ⟨t,le,h⟩ := all k
    exact h s zero nontrivial off (big.le.trans le)
  · intro rh K
    exact ⟨K,le_rfl,fun s z n o _ ↦ rh s z n o⟩

#print axioms PowerDifference.bound
#print axioms SignedAbel.residual_sum
#print axioms SignedAbel.limit
#print axioms HeightTen.counted
#print axioms HeightTen.above_ten
#print axioms Horizontal.power_gap
#print axioms Horizontal.kernel
#print axioms Horizontal.horizontal_bound
#print axioms Horizontal.four
#print axioms Horizontal.necessary
#print axioms Horizontal.exclude
#print axioms HeightTwentyTwo.unit
#print axioms HeightTwentyTwo.counted
#print axioms HeightTwentyTwo.cost
#print axioms HeightTwentyTwo.right
#print axioms HeightTwentyTwo.restricted
#print axioms twenty_two
#print axioms no_pole_exception
#print axioms all_heights_iff

end CleanPeaches.HeightClient
