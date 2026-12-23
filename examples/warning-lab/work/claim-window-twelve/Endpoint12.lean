import TwelveSwaps

/- Explicit bridge to Mathlib binomial coefficients. -/
namespace Window.Warning

theorem twelve_standard_choose (n k : ℕ) : K.choose n k = Nat.choose n k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => rw [K.choose, Nat.choose_succ_succ, ih, ih]

theorem twelve_standard_count (n k : ℕ) : K.ways n k = ∑ i ∈ Finset.range (k+1), n.choose i := by
  induction k with
  | zero => simp [K.zero_limit]
  | succ k ih => rw [K.increment, twelve_standard_choose, Finset.sum_range_succ,ih]

theorem twelve_binomial_iff (n : ℕ) :
    (12 < n ∧ ∃ b : ℕ, (∑ i ∈ Finset.range 13, n.choose i) = 2^b) ↔ n = 25 := by
  rw [← twelve_iff, power_iff, twelve_standard_count]

theorem twelve_power_cases (n : ℕ) :
    (∃ b : ℕ, (∑ i ∈ Finset.range 13, n.choose i) = 2^b) ↔ n ≤ 12 ∨ n = 25 := by
  by_cases h : 12 < n
  · exact (and_iff_right h).symm.trans
      ((twelve_binomial_iff n).trans (or_iff_right (Nat.not_le.mpr h)).symm)
  · have le := Nat.le_of_not_gt h
    exact iff_of_true ⟨n, (twelve_standard_count n 12).symm.trans (K.saturated n 12 le)⟩ (Or.inl le)

theorem twenty_five_prices :
    (∑ i ∈ Finset.range 13, Nat.choose 25 i) = 16777216 ∧
    K.size 25 12 true = 16777217 ∧
    (∀ b, K.Adequate 25 12 false b ↔ 24 ≤ b) ∧
    (∀ b, K.Adequate 25 12 true b ↔ 25 ≤ b) := by
  obtain ⟨count,lo,hi⟩ := K.odd_half 12
  change K.ways 25 12 = 16777216 at count
  refine ⟨(twelve_standard_count 25 12).symm.trans count,by simp [K.size,count],?_,?_⟩
  · intro b; rw [K.exact_bits]; exact iff_of_eq (congrArg (· ≤ b) lo)
  · intro b; rw [K.exact_bits]; exact iff_of_eq (congrArg (· ≤ b) hi)

theorem thirteenth_swap (xs : List Bool) (len : xs.length = 25) (h : 12 < K.weight xs) :
    K.wire 12 xs = 16777216 ∧ K.receive 25 12 (K.wire 12 xs) = .overflow := by
  rw [K.wire, (K.overflow_iff 12 xs).mpr h, len, K.code]
  have count : K.ways 25 12 = 16777216 := (K.odd_half 12).1
  rw [count]
  simp [K.receive,K.size,K.readCode,count]

#print axioms thirteenth_swap
#print axioms twelve_binomial_iff
#print axioms twelve_power_cases
#print axioms twenty_five_prices
end Window.Warning
