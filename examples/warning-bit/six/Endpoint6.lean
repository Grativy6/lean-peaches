import SixSwaps

/- Explicit bridge to Mathlib binomial coefficients. -/
namespace Window.Warning

theorem six_standard_choose (n k : ℕ) : K.choose n k = Nat.choose n k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => rw [K.choose, Nat.choose_succ_succ, ih, ih]

theorem six_standard_count (n k : ℕ) : K.ways n k = ∑ i ∈ Finset.range (k+1), n.choose i := by
  induction k with
  | zero => simp [K.zero_limit]
  | succ k ih => rw [K.increment, six_standard_choose, Finset.sum_range_succ,ih]

theorem six_binomial_iff (n : ℕ) :
    (6 < n ∧ ∃ b : ℕ, (∑ i ∈ Finset.range 7, n.choose i) = 2^b) ↔ n = 13 := by
  rw [← six_iff, power_iff, six_standard_count]

theorem six_power_cases (n : ℕ) :
    (∃ b : ℕ, (∑ i ∈ Finset.range 7, n.choose i) = 2^b) ↔ n ≤ 6 ∨ n = 13 := by
  by_cases h : 6 < n
  · exact (and_iff_right h).symm.trans
      ((six_binomial_iff n).trans (or_iff_right (Nat.not_le.mpr h)).symm)
  · have le := Nat.le_of_not_gt h
    exact iff_of_true ⟨n, (six_standard_count n 6).symm.trans (K.saturated n 6 le)⟩ (Or.inl le)

theorem thirteen_prices :
    (∑ i ∈ Finset.range 7, Nat.choose 13 i) = 4096 ∧
    K.size 13 6 true = 4097 ∧
    (∀ b, K.Adequate 13 6 false b ↔ 12 ≤ b) ∧
    (∀ b, K.Adequate 13 6 true b ↔ 13 ≤ b) := by
  obtain ⟨count,lo,hi⟩ := K.odd_half 6
  change K.ways 13 6 = 4096 at count
  refine ⟨(six_standard_count 13 6).symm.trans count,by simp [K.size,count],?_,?_⟩
  · intro b; rw [K.exact_bits]; exact iff_of_eq (congrArg (· ≤ b) lo)
  · intro b; rw [K.exact_bits]; exact iff_of_eq (congrArg (· ≤ b) hi)

theorem seventh_swap (xs : List Bool) (len : xs.length = 13) (h : 6 < K.weight xs) :
    K.wire 6 xs = 4096 ∧ K.receive 13 6 (K.wire 6 xs) = .overflow := by
  rw [K.wire, (K.overflow_iff 6 xs).mpr h, len, K.code]
  have count : K.ways 13 6 = 4096 := (K.odd_half 6).1
  rw [count]
  simp [K.receive,K.size,K.readCode,count]

#print axioms seventh_swap
#print axioms six_binomial_iff
#print axioms six_power_cases
#print axioms thirteen_prices
end Window.Warning
