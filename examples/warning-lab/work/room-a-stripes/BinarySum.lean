import SevenShift

/- All sums are finite. Evaluating the binomial expansion at an even
   width increment makes the dyadic logarithm sum very small. -/
noncomputable section
namespace Stripes.Binary
open Center SquareTest Seven Slide Finset
open Moments (mul_scale high_int)

variable {b s m i j k h p J : ℕ}

def U (n : ℕ) := ∑ j ∈ range n, (2:ℚ)^(j+1)/((j:ℚ)+1)
def V (i n : ℕ) := ∑ j ∈ range n, (2:ℚ)^(j+1)/((i:ℚ)-(j+1:ℕ))
def part (i : ℕ) := V i (i-1)

theorem slope_zero (j : ℕ) :
    slopeWeight 0 (j+1) = -((2:ℚ)^(j+1)/((j:ℚ)+1)) := by
  simp [slopeWeight,den,neg_div]

theorem sum_price (pos : 0<h) (short : J < 2^h) (large : 2*h ≤ J+1) :
    High (U J) h := by
  let N := 2^h
  have all : High ((bulk N J-1)+N*U J) (2*(h:ℤ)) := by
    rw [bulk,sum_range_succ',show w N 0=1 by simp [w],Int.cast_one,add_sub_cancel_right,
      U,mul_sum,← sum_add_distrib]
    apply High.sum
    intro j mem
    have index : j+1 < 2^h := Nat.lt_of_le_of_lt (mem_range.mp mem) short
    have low := strong_weight (by decide : 0 ≤ 1) index le_rfl (Nat.two_pow_pos h)
      (dvd_refl _)
    have cost := Stripes.Lift.log_bound (show 0 < j+1 by omega)
    rw [Nat.add_zero,slope_zero,show w 0 (j+1)=0 by simp [w],
      Int.cast_zero,sub_zero,mul_neg,sub_neg_eq_add] at low
    exact low.of_le (by omega)
  have price := bulk_tail (show J ≤ N from short.le)
  have even : Even N := even_iff_two_dvd.mpr (dvd_pow (dvd_refl _) pos.ne')
  rw [bulk_full,Even.neg_one_pow even] at price
  have total := all.add (price.of_le (by omega : 2*(h:ℤ) ≤ ↑(J+1:ℕ)))
  have paid : High ((2:ℚ)^h*U J) (2*(h:ℤ)) := by
    convert total using 1
    unfold N
    push_cast
    ring
  rw [mul_scale (exact_two h)] at paid
  exact paid.of_le (by omega)

theorem short_price (low : 16 ≤ i) : High (U i) 8 := by
  have enough := two_spare i (by omega)
  have big : i < 2^(i/2) := by
    exact (Nat.lt_pow_succ_log_self (by decide : 1<2) i).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  exact (sum_price (by omega) big (by omega)).of_le (by omega)

theorem long_price (late : 28 ≤ m) (base : i < 2^(m.log2+1)) :
    High (U (lastIndex m.log2)) (↑(m+2:ℕ)) ∧
    High (U (lastIndex m.log2-1)) (↑(m+2:ℕ)) ∧
    High (U (lastIndex m.log2-i)) (↑(m+2:ℕ)) := by
  have hi : m < 2^(m.log2+1) := Nat.lt_log2_self
  have depth := (Expansion.covers late).2
  have top := (cut_bound m.log2).trans_le
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : m.log2+3 ≤ m+2))
  have eq : lastIndex m.log2=4*2^(m.log2+1)-2 := by
    rw [lastIndex,show m.log2+3=2+(m.log2+1) by omega,pow_add]
    rfl
  exact ⟨sum_price (by omega) top (by omega),sum_price (by omega) (by omega) (by omega),
    sum_price (by omega) (by omega) (by omega)⟩

theorem split_V (live : 1 ≤ i) (le : i ≤ J) :
    V i J=part i-2^i*U (J-i) := by
  have side : V i i=part i := by
    rw [part,V,show i=(i-1)+1 by omega]
    simp only [Nat.add_sub_cancel]
    rw [V,sum_range_succ]
    simp
  have past : V i J=V i i+ ∑ j ∈ range (J-i), (2:ℚ)^(i+j+1)/((i:ℚ)-(i+j+1:ℕ)) := by
    unfold V
    conv_lhs => rw [show J=i+(J-i) by omega,sum_range_add]
  rw [past,side,U,mul_sum,sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [add_assoc i j 1,pow_add]
  push_cast
  rw [show (i:ℚ)-(i+(j+1))= -(j+1) by ring,div_neg_eq_neg_div,mul_div_assoc]

theorem first_cut (b i J : ℕ) (fit : i ≤ J) :
    SquareTest.velocity b i J =
      ∑ j ∈ range J, slopeWeight b (j+1)/((i:ℚ)-(j+1:ℕ)) := by
  rw [SquareTest.velocity,sum_erase_eq_sub (mem_range_succ_iff.mpr fit),sum_range_succ']
  simp [slopeWeight]

end Stripes.Binary
