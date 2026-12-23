import BinarySum

noncomputable section
namespace Stripes.Binary
open Center SquareTest Seven Slide Finset

variable {i J j : ℕ}

theorem velocity_zero (large : 2 ≤ i) (fit : i ≤ J) :
    (i:ℚ)*SquareTest.velocity 0 i J + U J + V i J=2^i/(i:ℚ) := by
  rw [first_cut _ _ _ fit,mul_sum,U,V,← sum_add_distrib,← sum_add_distrib]
  rw [sum_eq_single_of_mem (i-1) (mem_range.mpr (by omega : i-1<J))]
  · rw [Nat.sub_add_cancel (by omega)]
    simp only [Nat.cast_sub (by omega : 1 ≤ i),Nat.cast_one,sub_add_cancel,
      sub_self,div_zero,mul_zero,zero_add,add_zero]
  intro j _ diff
  have ne : (i:ℚ)-(j+1:ℕ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : i ≠ j+1))
  rw [slope_zero]
  push_cast at ne ⊢
  field_simp
  ring

theorem previous (large : 1 ≤ J) :
    (∑ j ∈ range J, (2:ℚ)^(j+1)/j) = 2*U (J-1) := by
  conv_lhs => rw [show J=J-1+1 by omega,sum_range_succ']
  rw [U,mul_sum,Nat.cast_zero,div_zero,add_zero]
  apply sum_congr rfl
  intro j _
  rw [pow_succ' _ (j+1),Nat.cast_add,Nat.cast_one,mul_div_assoc]

theorem slope_one (live : 0 < j) :
    slopeWeight 1 (j+1)=(2:ℚ)^(j+1)/(((j:ℚ)+1)*j) := by
  simp [slopeWeight,show ¬j+1 ≤ 1 by omega,den,Nat.choose_one_right]

theorem split_one (large : 2 ≤ i) (j : ℕ) :
    (i:ℚ)*(i-1)*(slopeWeight 1 (j+1)/((i:ℚ)-(j+1:ℕ)))+
    (i-1)*((2:ℚ)^(j+1)/((j:ℚ)+1))-2^(j+1)/((i:ℚ)-(j+1:ℕ))-
    i*((2:ℚ)^(j+1)/j) =
    (if j=0 then -2-2/((i:ℚ)-1) else 0)+
    (if j=i-1 then 2^i*((i-1)/(i:ℚ)-i/(i-1:ℚ)) else 0) := by
  have hi : (1:ℚ) < i := by exact_mod_cast (by omega : 1 < i)
  have lo := sub_ne_zero.mpr hi.ne'
  by_cases zero : j=0
  · subst j
    norm_num [slopeWeight,show 0≠i-1 by omega]
    field_simp
    ring
  rw [slope_one (by omega),ite_eq_right zero,zero_add]
  by_cases same : j=i-1
  · subst j
    rw [ite_eq_left rfl,Nat.sub_add_cancel (by omega)]
    rw [Nat.cast_sub (by omega : 1 ≤ i),Nat.cast_one,sub_add_cancel,sub_self,div_zero]
    field_simp
    ring
  rw [ite_eq_right same]
  have ne : (i:ℚ)-(j+1:ℕ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : i ≠ j+1))
  have pos : 0 < (j:ℚ) := by exact_mod_cast Nat.pos_of_ne_zero zero
  push_cast at ne ⊢
  field_simp
  ring

theorem velocity_one (large : 2 ≤ i) (fit : i ≤ J) :
    (i:ℚ)*(i-1)*SquareTest.velocity 1 i J + (i-1)*U J - V i J -
      i*(2*U (J-1)) =
    -2-2/((i:ℚ)-1)+2^i*((i-1)/(i:ℚ)-i/(i-1:ℚ)) := by
  rw [first_cut _ _ _ fit,← previous (by omega : 1 ≤ J),U,V,mul_sum,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib]
  simp_rw [split_one large]
  rw [sum_add_distrib,sum_ite_eq',sum_ite_eq',
    ite_eq_left (mem_range.mpr (by omega : 0<J)),ite_eq_left (mem_range.mpr (by omega : i-1<J))]

end Stripes.Binary
