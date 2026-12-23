import Reach14

/- Explicit bridge to Mathlib binomial coefficients. -/
namespace Window.Warning
set_option exponentiation.threshold 8192

theorem fourteen_standard_choose (n k : ℕ) : K.choose n k = Nat.choose n k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => rw [K.choose, Nat.choose_succ_succ, ih, ih]

theorem fourteen_standard_count (n k : ℕ) : K.ways n k = ∑ i ∈ Finset.range (k+1), n.choose i := by
  induction k with
  | zero => simp [K.zero_limit]
  | succ k ih => rw [K.increment, fourteen_standard_choose, Finset.sum_range_succ,ih]

theorem fourteen_binomial_below (n : ℕ) (cap : n < 2^4090) :
    (14 < n ∧ ∃ b : ℕ, (∑ i ∈ Finset.range 15, n.choose i) = 2^b) ↔ n = 29 := by
  rw [← fourteen_below n cap, power_iff, fourteen_standard_count]

theorem fourteen_powers_below (n : ℕ) (cap : n < 2^4090) :
    (∃ b : ℕ, (∑ i ∈ Finset.range 15, n.choose i) = 2^b) ↔ n ≤ 14 ∨ n = 29 := by
  by_cases h : 14 < n
  · exact (and_iff_right h).symm.trans
      ((fourteen_binomial_below n cap).trans (or_iff_right (Nat.not_le.mpr h)).symm)
  · have le := Nat.le_of_not_gt h
    exact iff_of_true ⟨n, (fourteen_standard_count n 14).symm.trans (K.saturated n 14 le)⟩ (Or.inl le)

theorem twenty_nine_prices :
    (∑ i ∈ Finset.range 15, Nat.choose 29 i) = 268435456 ∧
    K.size 29 14 true = 268435457 ∧
    (∀ b, K.Adequate 29 14 false b ↔ 28 ≤ b) ∧
    (∀ b, K.Adequate 29 14 true b ↔ 29 ≤ b) := by
  obtain ⟨count,lo,hi⟩ := K.odd_half 14
  change K.ways 29 14 = 268435456 at count
  refine ⟨(fourteen_standard_count 29 14).symm.trans count,by simp [K.size,count],?_,?_⟩
  · intro b; rw [K.exact_bits]; exact iff_of_eq (congrArg (· ≤ b) lo)
  · intro b; rw [K.exact_bits]; exact iff_of_eq (congrArg (· ≤ b) hi)

theorem fifteenth_swap (xs : List Bool) (len : xs.length = 29) (h : 14 < K.weight xs) :
    K.wire 14 xs = 268435456 ∧ K.receive 29 14 (K.wire 14 xs) = .overflow := by
  rw [K.wire, (K.overflow_iff 14 xs).mpr h, len, K.code]
  have count : K.ways 29 14 = 268435456 := (K.odd_half 14).1
  rw [count]
  simp [K.receive,K.size,K.readCode,count]

#print axioms fourteen_binomial_below
#print axioms fourteen_powers_below
#print axioms twenty_nine_prices
#print axioms fifteenth_swap
end Window.Warning
