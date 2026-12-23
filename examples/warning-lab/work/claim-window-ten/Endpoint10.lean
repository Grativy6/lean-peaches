import TenSwaps

/- Explicit bridge to Mathlib binomial coefficients. -/
namespace Window.Warning

theorem ten_standard_choose (n k : ℕ) : K.choose n k = Nat.choose n k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => rw [K.choose, Nat.choose_succ_succ, ih, ih]

theorem ten_standard_count (n k : ℕ) : K.ways n k = ∑ i ∈ Finset.range (k+1), n.choose i := by
  induction k with
  | zero => simp [K.zero_limit]
  | succ k ih => rw [K.increment, ten_standard_choose, Finset.sum_range_succ,ih]

theorem ten_binomial_iff (n : ℕ) :
    (10 < n ∧ ∃ b : ℕ, (∑ i ∈ Finset.range 11, n.choose i) = 2^b) ↔ n = 21 := by
  rw [← ten_iff, power_iff, ten_standard_count]

theorem ten_power_cases (n : ℕ) :
    (∃ b : ℕ, (∑ i ∈ Finset.range 11, n.choose i) = 2^b) ↔ n ≤ 10 ∨ n = 21 := by
  by_cases h : 10 < n
  · exact (and_iff_right h).symm.trans
      ((ten_binomial_iff n).trans (or_iff_right (Nat.not_le.mpr h)).symm)
  · have le := Nat.le_of_not_gt h
    exact iff_of_true ⟨n, (ten_standard_count n 10).symm.trans (K.saturated n 10 le)⟩ (Or.inl le)

theorem twenty_one_prices :
    (∑ i ∈ Finset.range 11, Nat.choose 21 i) = 1048576 ∧
    K.size 21 10 true = 1048577 ∧
    (∀ b, K.Adequate 21 10 false b ↔ 20 ≤ b) ∧
    (∀ b, K.Adequate 21 10 true b ↔ 21 ≤ b) := by
  obtain ⟨count,lo,hi⟩ := K.odd_half 10
  change K.ways 21 10 = 1048576 at count
  refine ⟨(ten_standard_count 21 10).symm.trans count,by simp [K.size,count],?_,?_⟩
  · intro b; rw [K.exact_bits]; exact iff_of_eq (congrArg (· ≤ b) lo)
  · intro b; rw [K.exact_bits]; exact iff_of_eq (congrArg (· ≤ b) hi)

theorem eleventh_swap (xs : List Bool) (len : xs.length = 21) (h : 10 < K.weight xs) :
    K.wire 10 xs = 1048576 ∧ K.receive 21 10 (K.wire 10 xs) = .overflow := by
  rw [K.wire, (K.overflow_iff 10 xs).mpr h, len, K.code]
  have count : K.ways 21 10 = 1048576 := (K.odd_half 10).1
  rw [count]
  simp [K.receive,K.size,K.readCode,count]

#print axioms eleventh_swap
#print axioms ten_binomial_iff
#print axioms ten_power_cases
#print axioms twenty_one_prices
end Window.Warning
