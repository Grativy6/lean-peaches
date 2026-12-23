import Exclusion14
import Threshold14

/- Fixed-width messages for at most fourteen swaps. The entire tail
   above the first finite calculation is covered by high_impossible. -/
namespace Window.Warning
open Window.K

theorem only_twenty_nine (n e : ℕ) (hn : 14 < n)
    (h : Fourteen.f (n:ℤ) = 42567525*2^e) : n = 29 := by
  by_cases hi : 4109 ≤ e
  · exact False.elim (Fourteen.high_impossible n e hi h)
  exact small_fourteen n e hn h (by omega)

theorem fourteen_iff (n : ℕ) : Extra n 14 ↔ n = 29 := by
  constructor
  · intro paid
    obtain ⟨b,h⟩ := fourteen_equation n paid
    exact only_twenty_nine n (b+11) ((power_iff _ _).mp paid).1 h
  · rintro rfl
    exact halfway 14

theorem fourteen_binomial_iff (n : ℕ) :
    (14 < n ∧ ∃ b : ℕ, (∑ i ∈ Finset.range 15, n.choose i) = 2^b) ↔ n = 29 := by
  rw [← fourteen_iff, power_iff, fourteen_standard_count]

theorem fourteen_power_cases (n : ℕ) :
    (∃ b : ℕ, (∑ i ∈ Finset.range 15, n.choose i) = 2^b) ↔ n ≤ 14 ∨ n = 29 := by
  by_cases h : 14 < n
  · exact (and_iff_right h).symm.trans
      ((fourteen_binomial_iff n).trans (or_iff_right (Nat.not_le.mpr h)).symm)
  · have le := Nat.le_of_not_gt h
    exact iff_of_true ⟨n, (fourteen_standard_count n 14).symm.trans (K.saturated n 14 le)⟩ (Or.inl le)

#print axioms only_twenty_nine
#print axioms fourteen_iff
#print axioms fourteen_binomial_iff
#print axioms fourteen_power_cases
end Window.Warning
