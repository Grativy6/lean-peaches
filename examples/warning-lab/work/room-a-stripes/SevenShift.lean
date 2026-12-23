import OddReciprocal

/- A single summation by parts moves the reading one sample to
   the right. The cut grows with it, so no moving pole is crossed. -/
noncomputable section
namespace Stripes.Seven
open Finset Center Slide SquareTest

variable {k J j x : ℕ}

def bulk (k J : ℕ) := ∑ j ∈ range (J+1), (w k j:ℚ)

theorem bulk_full (k : ℕ) : bulk k k=(-1:ℚ)^k := by
  rw [bulk,show (-1:ℚ)= -2+1 by norm_num,add_pow]
  simp [w]

theorem bulk_tail (le : J ≤ k) :
    High (bulk k k-bulk k J) (↑(J+1:ℕ)) := by
  rw [bulk,bulk,← sum_sdiff_eq_sub (range_mono (by omega : J+1 ≤ k+1))]
  apply High.sum
  intro j mem
  obtain ⟨first,last⟩ := mem_sdiff.mp mem
  rw [mem_range] at last
  exact (weight (mem_range_succ_iff.mp first)).high.of_le (by omega)

theorem next_weight (le : j ≤ k) :
    ((j:ℚ)+1)*w k (j+1) = -2*((k:ℚ)-j)*w k j := by
  have eq := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_succ_right_eq k j)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub le] at eq
  rw [w,w,pow_succ]
  push_cast at eq ⊢
  linear_combination -2*(-2:ℚ)^j*eq

theorem move_one (under : J < x) (le : J < k) :
    ((x:ℚ)+1)*shortMoment k (x+1) (J+1)+2*((k:ℚ)-x)*shortMoment k x J =
      (w k (J+1):ℚ)-bulk k J := by
  have part : ((x:ℚ)+1)*shortMoment k (x+1) (J+1)-bulk k (J+1) =
      -2*(((k:ℚ)-x)*shortMoment k x J+bulk k J) := by
    rw [shortMoment,bulk,mul_sum,← sum_sub_distrib,sum_range_succ']
    simp only [show w k 0=1 by simp [w],Int.cast_one,Nat.cast_zero,sub_zero]
    rw [show ((x:ℚ)+1)*(1/((↑(x+1:ℕ):ℚ)))-1=0 by push_cast;field_simp;ring,
      add_zero,shortMoment,bulk,mul_sum,← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro j mem
    have low := mem_range_succ_iff.mp mem
    have ne : (x:ℚ)-j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : x ≠ j))
    have eq := next_weight (show j ≤ k by omega)
    push_cast at eq ⊢
    rw [add_sub_add_right_eq_sub]
    field_simp
    linear_combination eq
  have eq : bulk k (J+1) = bulk k J+w k (J+1) := by rw [bulk,bulk,sum_range_succ]
  linear_combination part+eq

theorem shift_high (under : J < x) (le : J < k) (odd : Odd k) :
    High (((x:ℚ)+1)*shortMoment k (x+1) (J+1)+2*((k:ℚ)-x)*shortMoment k x J-1)
      (↑(J+1:ℕ)) := by
  have price := bulk_tail le.le
  rw [bulk_full,Odd.neg_one_pow odd] at price
  rw [move_one under le]
  have extra := (weight (show J+1 ≤ k by omega)).high.of_le (by omega :
    (↑(J+1:ℕ):ℤ) ≤ ↑(J+1:ℕ)+↑((k.choose (J+1)).factorization 2))
  convert extra.add price using 1
  ring

end Stripes.Seven
