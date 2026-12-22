import EightSwaps

/- Explicit bridge to Mathlib binomial coefficients. -/
namespace Window.Warning

theorem eight_standard_choose (n k : ℕ) : K.choose n k = Nat.choose n k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => rw [K.choose, Nat.choose_succ_succ, ih, ih]

theorem eight_standard_count (n k : ℕ) : K.ways n k = ∑ i ∈ Finset.range (k+1), n.choose i := by
  induction k with
  | zero => simp [K.zero_limit]
  | succ k ih => rw [K.increment, eight_standard_choose, Finset.sum_range_succ,ih]

theorem eight_binomial_iff (n : ℕ) :
    (8 < n ∧ ∃ b : ℕ, (∑ i ∈ Finset.range 9, n.choose i) = 2^b) ↔ n = 17 := by
  rw [← eight_iff, power_iff, eight_standard_count]

theorem eight_power_cases (n : ℕ) :
    (∃ b : ℕ, (∑ i ∈ Finset.range 9, n.choose i) = 2^b) ↔ n ≤ 8 ∨ n = 17 := by
  by_cases h : 8 < n
  · exact (and_iff_right h).symm.trans
      ((eight_binomial_iff n).trans (or_iff_right (Nat.not_le.mpr h)).symm)
  · have le := Nat.le_of_not_gt h
    exact iff_of_true ⟨n, (eight_standard_count n 8).symm.trans (K.saturated n 8 le)⟩ (Or.inl le)

theorem seventeen_prices :
    (∑ i ∈ Finset.range 9, Nat.choose 17 i) = 65536 ∧
    K.size 17 8 true = 65537 ∧
    (∀ b, K.Adequate 17 8 false b ↔ 16 ≤ b) ∧
    (∀ b, K.Adequate 17 8 true b ↔ 17 ≤ b) := by
  obtain ⟨count,lo,hi⟩ := K.odd_half 8
  change K.ways 17 8 = 65536 at count
  refine ⟨(eight_standard_count 17 8).symm.trans count,by simp [K.size,count],?_,?_⟩
  · intro b; rw [K.exact_bits]; exact iff_of_eq (congrArg (· ≤ b) lo)
  · intro b; rw [K.exact_bits]; exact iff_of_eq (congrArg (· ≤ b) hi)

theorem ninth_swap (xs : List Bool) (len : xs.length = 17) (h : 8 < K.weight xs) :
    K.wire 8 xs = 65536 ∧ K.receive 17 8 (K.wire 8 xs) = .overflow := by
  rw [K.wire, (K.overflow_iff 8 xs).mpr h, len, K.code]
  have count : K.ways 17 8 = 65536 := (K.odd_half 8).1
  rw [count]
  simp [K.receive,K.size,K.readCode,count]

#print axioms ninth_swap
#print axioms eight_binomial_iff
#print axioms eight_power_cases
#print axioms seventeen_prices
end Window.Warning
