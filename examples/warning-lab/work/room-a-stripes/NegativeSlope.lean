import PositiveSum
import SlideSeed

noncomputable section
namespace Stripes.Slide
open Finset Center Locator

variable {b k a J j H R e : ℕ}

def partialAlt (k J : ℕ) :=
  ∑ j ∈ range (J+1), (w k j:ℚ)/((j:ℚ)+1)

def square (k : ℕ) :=
  ∑ j ∈ range (k+1), (w k j:ℚ)/((j:ℚ)+1)^2

theorem full_alt (k : ℕ) : partialAlt k k=alternating 0 k := by
  simp [partialAlt,alternating]

theorem nonnegative (k : ℕ) : 0 ≤ partialAlt k k := by
  rw [full_alt]
  have test : 0 ≤ 2*((k:ℚ)+1)*alternating 0 k := by
    rw [alternate_zero]
    rcases Nat.even_or_odd (k+1) with l|r
    · rw [Even.neg_one_pow l];norm_num
    · rw [Odd.neg_one_pow r];norm_num
  exact nonneg_of_mul_nonneg_right test (by positivity : 0 < 2*((k:ℚ)+1))

theorem vanishes (odd : Odd k) : partialAlt k k=0 := by
  rw [full_alt]
  have zero := alternate_zero k
  rw [pow_succ,Odd.neg_one_pow odd] at zero
  norm_num at zero
  exact zero.resolve_left (by positivity)

theorem square_pad (le : b ≤ J) :
    square b=∑ j ∈ range (J+1), (w b j:ℚ)/((j:ℚ)+1)^2 := by
  refine sum_subset (range_mono (by omega : b+1 ≤ J+1)) ?_
  intro j _ outside
  rw [mem_range_succ_iff] at outside
  simp [w,Nat.choose_eq_zero_of_lt (by omega : b < j)]

theorem square_step (k : ℕ) :
    ((k:ℚ)+2)*square (k+1)-((k:ℚ)+1)*square k=partialAlt (k+1) (k+1) := by
  rw [square_pad (Nat.le_succ k),square,partialAlt,mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  have le := mem_range_succ_iff.mp hj
  have eq := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_mul_succ_eq k j)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub le] at eq
  rw [w,w]
  push_cast at eq ⊢
  field_simp
  linear_combination -eq

theorem square_positive (k : ℕ) : 0 < square k := by
  induction k with
  | zero => norm_num [square,w]
  | succ k ih =>
    have pos : 0 < ((k:ℚ)+1)*square k := by positivity
    have ge := nonnegative (k+1)
    rw [← square_step] at ge
    exact pos_of_mul_pos_right (pos.trans_le (sub_nonneg.mp ge)) (by positivity)

theorem positive_price (j : ℕ) :
    ∃ u : ℕ, u ≤ Nat.log 2 (j+1) ∧ Exact ((j:ℚ)+1) u := by
  obtain ⟨u,le,p⟩ := natural_difference (by omega : j+1 ≠ 0)
  exact ⟨u,by simpa using le,by simpa using p⟩

theorem alt_tail (odd : Odd k) (cut : J ≤ k) (top : k < 2^R)
    (room : H+R ≤ J+1) : High (partialAlt k J) H := by
  have h : High (∑ j ∈ range (k+1) \ range (J+1),
      (w k j:ℚ)/((j:ℚ)+1)) H := by
    apply High.sum
    intro j hj
    obtain ⟨lo,hi⟩ := mem_sdiff.mp hj
    rw [mem_range_succ_iff] at lo hi
    obtain ⟨u,le,p⟩ := positive_price j
    have := le.trans ((Nat.log_mono_right (by omega : j+1 ≤ 2^R)).trans (Nat.log_pow (by decide) R).le)
    exact ((weight lo).div p).high.of_le (by omega)
  rw [sum_sdiff_eq_sub (range_mono (by omega : J+1 ≤ k+1))] at h
  change High (partialAlt k k-partialAlt k J) H at h
  rw [vanishes odd,zero_sub] at h
  simpa using h.neg

end Stripes.Slide
