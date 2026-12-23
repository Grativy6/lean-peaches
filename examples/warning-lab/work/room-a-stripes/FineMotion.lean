import FirstFlip

noncomputable section
namespace Stripes.Continue
open Center Density Moments Run Reflection Finset

variable {k l a d p n N y j : ℕ}

/-- The small denominator at 2 is kept. The rest can be removed
    through the first two post-transfer digits. -/
def response (k l a d y : ℕ) : ℚ :=
  ((w l 2:ℚ)-w k 2)/((a:ℚ)+2^d*y-2)

theorem ordinary_term (g : Shape a n p) (lo : a < 2^d) (short : N < 2^d)
    (diff : j ≠ 2) (mem : j ∈ Moments.outside a N) (k y : ℕ) :
    High (((w (2^d+k) j:ℚ)-w k j)/((a:ℚ)+2^d*y-j)) d := by
  by_cases zero : j=0
  · simp [zero,w,High]
  obtain ⟨u,price,atY⟩ := orders g lo short mem
  have le : k ≤ 2^d+k := by omega
  have dv : 2^d ∣ 2^d+k-k := by simp
  have low := Lift.log_bound (by omega : 0<j)
  have cap := denominator_bound g (by omega) diff (mem_erase.mp mem).1 price
  exact ((weight_diff le dv j).div (atY y)).of_le (by omega)

theorem ordinary_rest (t : Transfer k a n p d) (cover : tri (d+1) ≤ N)
    (short : N < 2^d) (y : ℕ) :
    High (regular (2^d+k) a d N y-regular k a d N y-response k (2^d+k) a d y) d := by
  have yes : 2 ∈ Moments.outside a N :=
    mem_erase.mpr ⟨by have := t.shape.size;omega,mem_range_succ_iff.mpr (fits t cover)⟩
  rw [regular,regular,← sum_sub_distrib,← add_sum_erase _ _ yes,← sub_div,
    Nat.cast_ofNat,add_sub_right_comm,← response,sub_self,zero_add]
  apply High.sum
  intro i hi
  obtain ⟨diff,rest⟩ := mem_erase.mp hi
  rw [← sub_div]
  exact ordinary_term t.shape t.seed.1 short diff rest k y

theorem ordinary_move (t : Transfer k a n p d) (cover : tri (d+1) ≤ N) (short : N < 2^d)
    (odd : Odd y) :
    High (read (2^d+k) a d N y-read k a d N y-2^d*response k (2^d+k) a d y)
      ((baseOrder d p:ℤ)+4) := by
  have power : Exact ((2:ℚ)^d) d := by simpa using pow_cost d 1
  have dv : (2:ℤ)^(d-3+3) ∣ ((2^d:ℕ):ℤ) := by
    rw [Nat.sub_add_cancel (by have := t.terms.1;omega : 3 ≤ d),Nat.cast_pow,Nat.cast_ofNat]
  have fixed := (constant_move t.shorter dv).div (odd_price odd)
  rw [t.price.1] at fixed
  have rest := power.high.mul (ordinary_rest t cover short y)
  rw [read,read,add_sub_add_comm,← sub_div,← mul_sub,add_sub_assoc,← mul_sub]
  exact (fixed.of_le (by omega)).add (rest.of_le (by
    have := t.shape.gap;have := t.terms.1;unfold baseOrder;omega))

theorem mixed_rest (t : Transfer k a n p d) (cover : tri (d+1) ≤ N)
    (short : N < 2^d) (l y : ℕ) :
    High (mixed k l a d N 0 y-response k l a d y/((a:ℚ)-2)) 0 := by
  have yes : 2 ∈ Moments.outside a N :=
    mem_erase.mpr ⟨by have := t.shape.size;omega,mem_range_succ_iff.mpr (fits t cover)⟩
  rw [mixed,← add_sum_erase _ _ yes,Nat.cast_zero,mul_zero,add_zero,Nat.cast_ofNat,
    response,div_div,mul_comm ((a:ℚ)-2),add_sub_right_comm,sub_self,zero_add]
  apply High.sum
  intro i mem
  obtain ⟨away,low⟩ := mem_erase.mp mem
  simpa only [Nat.cast_zero,mul_zero,add_zero] using mixed_other t.shape t.seed.1 short low away k l 0 y

theorem mirror_move (t : Transfer k a n p d)
    (pair : Paired a (precision a (Run.cost k a) d) k l) (large : a ≤ l)
    (cover : tri (d+1) ≤ N) (short : N < 2^d) (odd : Odd y) :
    High (read l a d N y-read k a d N y+2^d*2^d*y*(response k l a d y/((a:ℚ)-2)))
      ((baseOrder d p:ℤ)+4) := by
  have fixed := (high_inputs t pair large).1.div (odd_price odd)
  have power : Exact ((2:ℚ)^d) d := by simpa using pow_cost d 1
  have lin := power.high.mul (large_regular t pair large cover short)
  have top := (((power.high.mul power.high).mul (odd_price odd).high).mul
    (mixed_rest t cover short l y)).neg
  have budget := (fixed.of_le (by omega : (baseOrder d p:ℤ)+4 ≤ _)).add (lin.of_le (by omega))
  have enough : (baseOrder d p:ℤ)+4 ≤ (d:ℤ)+d+0+0 := by
    have := t.shape.gap;have := t.terms.1;unfold baseOrder;omega
  have eq := moved_difference t.shape t.seed.1 short k l 0 y
  rw [Nat.cast_zero,zero_sub] at eq
  convert budget.add (top.of_le enough) using 1
  rw [read,read]
  linear_combination (2:ℚ)^d*eq

end Stripes.Continue
