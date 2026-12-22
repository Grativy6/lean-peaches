import FourSwaps

/- Explicit bridge to Mathlib binomial coefficients. -/
namespace Window.Warning

theorem standard_choose (n k : ℕ) : K.choose n k = Nat.choose n k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => rw [K.choose, Nat.choose_succ_succ, ih, ih]

theorem standard_count (n k : ℕ) : K.ways n k = ∑ i ∈ Finset.range (k+1), n.choose i := by
  induction k with
  | zero => simp [K.zero_limit]
  | succ k ih => rw [K.increment, standard_choose, Finset.sum_range_succ,ih]

theorem four_binomial_iff (n : ℕ) :
    (4 < n ∧ ∃ b : ℕ, (∑ i ∈ Finset.range 5, n.choose i) = 2^b) ↔ n = 9 := by
  rw [← four_iff, power_iff, standard_count]

theorem all_power_cases (n : ℕ) :
    (∃ b : ℕ, (∑ i ∈ Finset.range 5, n.choose i) = 2^b) ↔ n ≤ 4 ∨ n = 9 := by
  by_cases h : 4 < n
  · exact (and_iff_right h).symm.trans
      ((four_binomial_iff n).trans (or_iff_right (Nat.not_le.mpr h)).symm)
  · have le := Nat.le_of_not_gt h
    exact iff_of_true ⟨n, (standard_count n 4).symm.trans (K.saturated n 4 le)⟩ (Or.inl le)

theorem nine_prices :
    (∑ i ∈ Finset.range 5, Nat.choose 9 i) = 256 ∧
    K.size 9 4 true = 257 ∧
    (∀ b, K.Adequate 9 4 false b ↔ 8 ≤ b) ∧
    (∀ b, K.Adequate 9 4 true b ↔ 9 ≤ b) := by
  obtain ⟨count,lo,hi⟩ := K.odd_half 4
  change K.ways 9 4 = 256 at count
  refine ⟨(standard_count 9 4).symm.trans count,by simp [K.size,count],?_,?_⟩
  · intro b; rw [K.exact_bits]; exact iff_of_eq (congrArg (· ≤ b) lo)
  · intro b; rw [K.exact_bits]; exact iff_of_eq (congrArg (· ≤ b) hi)

#print axioms four_binomial_iff
#print axioms all_power_cases
#print axioms nine_prices
end Window.Warning
