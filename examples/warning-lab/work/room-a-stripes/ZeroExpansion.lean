import OddReciprocal

noncomputable section
namespace Stripes.Seven
open Finset Center Slide SquareTest

variable {k n J j z m : ℕ}

theorem rest_full (large : 1 ≤ m) (cost : 2^m ∣ n) :
    High (zeroRest (n+1) (n+1)-(2-2*(n:ℚ))) (2*(m:ℤ)-1) := by
  obtain ⟨t,form⟩ := cost
  let d := 2^(m-1)*t
  have twice : n=2*d := by
    rw [form,show d=2^(m-1)*t from rfl,← mul_assoc,← pow_succ',Nat.sub_add_cancel large]
  have first := (exact_two 1).high.mul (odds_high (show 2^(m-1) ∣ d from dvd_mul_right _ _))
  have pay := power_div (show 2^m ∣ n from ⟨t,form⟩)
  have last := ((exact_two 1).high.mul (pay.mul pay)).div (odds_exact d)
  have eq : zeroRest (n+1) (n+1)-(2-2*(n:ℚ)) =
      (2:ℚ)^1*odds d+((2:ℚ)^1*(n*n:ℚ))/denom d := by
    rw [twice,odd_rest]
    unfold denom
    push_cast
    field_simp
    ring
  rw [eq]
  exact (first.of_le (by omega)).add (last.of_le (by omega))

theorem rest_cut (early : 28 ≤ m) (span : 4*m ≤ J+7) (top : J ≤ k) :
    High (zeroRest k k-zeroRest k J) (2*(m:ℤ)-1) := by
  rw [zeroRest,zeroRest,← sum_sdiff_eq_sub (range_mono top)]
  apply High.sum
  intro j mem
  obtain ⟨low,high⟩ := mem_sdiff.mp mem
  rw [mem_range] at low high
  obtain ⟨r,small,d⟩ := positive_price j
  have size := three_log (j+1)
  exact ((weight low).high.neg.div d).of_le (by omega)

def diff (k z j : ℕ) :=
  (w k (j+1):ℚ)/((z:ℚ)-(j+1:ℕ))- (-(w k (j+1):ℚ)/((j:ℚ)+1)) -
    (if j=0 then 2*(z:ℚ) else 0)

theorem head_change (pay : 2^m ∣ n) (near : High (z:ℚ) ((m:ℤ)+4)) :
    High (diff (n+1) z 0) (2*(m:ℤ)+4) := by
  have one : Exact (1-(z:ℚ)) 0 :=
    by rw [sub_eq_add_neg];exact one_exact.add (near.neg.of_le (by omega))
  have eq : diff (n+1) z 0 = 2*(z:ℚ)*((n:ℚ)+z)/(1-z) := by
    simp [diff,w]
    have ne := one.ne
    rw [show (z:ℚ)-1= -(1-z) by ring]
    field_simp
    ring
  rw [eq]
  exact ((((show High (2:ℚ) 0 by simpa using nat_high 2).mul near).mul
    ((power_div pay).add (near.of_le (by omega)))).div one).of_le (by omega)

theorem later_change (pay : 2^m ∣ n) (near : High (z:ℚ) ((m:ℤ)+4))
    (low : 0 < j) (top : j+1 < 2^m) :
    High (diff (n+1) z j) (2*(m:ℤ)+2) := by
  obtain ⟨r,small,d⟩ := positive_price j
  have hi := Nat.log_lt_of_lt_pow (by omega) top
  have den : Exact ((z:ℚ)-(j+1:ℕ)) r := by
    have price : Exact (-((j:ℚ)+1)) r := ⟨neg_ne_zero.mpr d.ne,by rw [padicValRat.neg,d.eq]⟩
    rw [Nat.cast_add,Nat.cast_one,sub_eq_add_neg,add_comm]
    exact price.add (near.of_le (by omega))
  have wt := weight_diff (Nat.le_add_left 1 n) (by simpa using pay : 2^m ∣ n+1-1) (j+1)
  rw [show w 1 (j+1)=0 by simp [w,Nat.choose_eq_zero_of_lt (by omega : 1 < j+1)],
    Int.cast_zero,sub_zero] at wt
  have eq : diff (n+1) z j =
      (w (n+1) (j+1):ℚ)*z/(((z:ℚ)-(j+1:ℕ))*((j:ℚ)+1)) := by
    rw [diff,ite_eq_right low.ne',sub_zero]
    have ne := den.ne
    have pos := d.ne
    push_cast at ne ⊢
    field_simp
    ring
  rw [eq]
  have := three_log (j+1)
  exact ((wt.mul near).div (den.mul d)).of_le (by omega)

theorem change_sum (pay : 2^m ∣ n) (near : High (z:ℚ) ((m:ℤ)+4))
    (left : 0 < J) (top : J < 2^m) :
    High ((∑ j ∈ range J, (w (n+1) (j+1):ℚ)/((z:ℚ)-(j+1:ℕ))) -
      zeroRest (n+1) J-2*z) (2*(m:ℤ)+2) := by
  have step : High (∑ j ∈ range J, diff (n+1) z j) (2*(m:ℤ)+2) := by
    apply High.sum
    intro j mem
    by_cases eq : j=0
    · subst j;exact (head_change pay near).of_le (by omega)
    exact later_change pay near (by omega) (Nat.lt_of_le_of_lt (mem_range.mp mem) top)
  unfold diff at step
  rw [sum_sub_distrib,sum_sub_distrib] at step
  simpa only [sum_ite_eq',mem_range,left,ite_true,zeroRest] using step

/-- The pole at zero is removed before the shift. Only its constant
    and linear changes remain visible to the precision used below. -/
theorem start_price (late : 28 ≤ m) (pay : 2^m ∣ n) (near : High (z:ℚ) ((m:ℤ)+4))
    (pos : 0 < z) (span : 4*m ≤ J+7) (top : J < 2^m) (endAt : J ≤ n+1) :
    High ((z:ℚ)*shortMoment (n+1) z J - (1+2*z*(1-(n:ℚ)+z))) (3*(m:ℤ)+3) := by
  have a := change_sum pay near (by omega : 0 < J) top
  have b := rest_cut late span endAt
  have c := rest_full (by omega : 1 ≤ m) pay
  have result := near.mul (((a.of_le (by omega : 2*(m:ℤ)-1 ≤ 2*m+2)).sub b).add c)
  convert result.of_le (by omega : 3*(m:ℤ)+3 ≤ (m+4)+(2*m-1)) using 1
  rw [shortMoment,sum_range_succ',show w (n+1) 0=1 by simp [w]]
  have nonzero : (z:ℚ)≠0 := by exact_mod_cast pos.ne'
  simp only [Nat.cast_zero,Int.cast_one,sub_zero]
  field_simp
  ring

end Stripes.Seven
