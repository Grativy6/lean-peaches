import LongAverage

noncomputable section
namespace Stripes.Group3
open Center Slide Seven SquareTest Finset

variable {n j m J h z : ℕ}

theorem far_price (low : 34 ≤ j) : High (term j) 20 := by
  obtain ⟨r,cap,d⟩ := positive_price j
  rw [term,ite_eq_right (by omega : j≠0)]
  have all (a : ℕ) (hi : 6 ≤ a) : 3*a+20 ≤ 2^a := by
    induction a,hi using Nat.le_induction with
    | base => decide
    | succ k _ ih => rw [pow_succ];omega
  have room : 3*Nat.log 2 (j+1)+20 ≤ j+1 := by
    by_cases small : Nat.log 2 (j+1)<6
    · omega
    exact (all _ (by omega)).trans (Nat.pow_log_le_self 2 (by omega))
  exact ((strong_slope (by decide : 1 ≤ 1) (j+1)).div d.sq).of_le (by omega)

set_option maxHeartbeats 1200000 in
theorem slope_long (low : 34 ≤ J) : High ((∑ j ∈ range J, term j)-3898763/4) 20 := by
  have eq : (∑ j ∈ range 34, term j)-3898763/4 =
      -1770532096736074687883530283386105295273984/1875372836028951382947859601769328125 := by
    norm_num [sum_range_succ,term,slopeWeight,den,Nat.choose_one_right]
  have price : High ((∑ j ∈ range 34, term j)-3898763/4) 20 := by
    rw [eq]
    have hi := power_div (by decide : 2^20 ∣ (1770532096736074687883530283386105295273984:ℕ))
    have bottom := exact_odd (by decide : Odd (1875372836028951382947859601769328125:ℕ))
    simpa using hi.neg.div bottom
  have rest : High (∑ j ∈ range J \ range 34, term j) 20 := by
    apply High.sum
    intro j mem
    exact far_price (by have := (mem_sdiff.mp mem).2;rw [mem_range] at this;omega)
  rw [sum_sdiff_eq_sub (range_mono low)] at rest
  simpa only [sub_add_sub_cancel] using rest.add price

theorem first_high (slack : h+2 ≤ m) (pay : 2^m ∣ n)
    (near : High (z:ℚ) ((m:ℤ)+8)) :
    High (diff (n+1) z 0-2*z*((n:ℚ)+z)) (2*(m:ℤ)+h) := by
  have one : Exact (1-(z:ℚ)) 0 := by
    rw [sub_eq_add_neg]
    exact one_exact.add (near.neg.of_le (by omega))
  have eq : diff (n+1) z 0-2*z*((n:ℚ)+z)=
      2*(z:ℚ)*z*((n:ℚ)+z)/(1-z) := by
    simp [diff,w]
    have ne := one.ne
    rw [show (z:ℚ)-1= -(1-z) by ring]
    field_simp
    ring
  rw [eq]
  have rise := (power_div pay).add (near.of_le (by omega))
  have two : High (2:ℚ) 1 := by simpa using exact_two 1 |>.high
  exact ((((two.mul near).mul near).mul rise).div one).of_le (by omega)

theorem weight_remainder (slack : h+2 ≤ m) (pay : 2^m ∣ n) (near : High (z:ℚ) ((m:ℤ)+8))
    (pos : 0 < n) (low : 0 < j) (top : j+1 < 2^m) :
    High (diff (n+1) z j+(z:ℚ)*n*term j) (2*(m:ℤ)+h) := by
  obtain ⟨r,small,d⟩ := positive_price j
  have hi := Nat.log_lt_of_lt_pow (by omega) top
  have den : Exact ((z:ℚ)-((j:ℚ)+1)) r := by
    have price : Exact (-((j:ℚ)+1)) r := ⟨neg_ne_zero.mpr d.ne,by rw [padicValRat.neg,d.eq]⟩
    rw [sub_eq_add_neg,add_comm]
    exact price.add (near.of_le (by omega))
  have wt := strong_weight (by decide : 1≤1) top le_rfl pos pay
  rw [show w 1 (j+1)=0 by simp [w,Nat.choose_eq_zero_of_lt (by omega : 1 < j+1)],
    Int.cast_zero,sub_zero] at wt
  have bound := four_logs (j+1) (by omega)
  have first := (near.mul wt).div (d.mul den)
  have last := (((near.mul near).mul (power_div pay)).mul
    (strong_slope (by decide : 1≤1) (j+1))).div (d.sq.mul den)
  have enough := first.of_le (show 2*(m:ℤ)+h ≤ m+8+
    (2*(m:ℤ)+↑(j+1:ℕ)-2*Nat.log 2 (j+1))-(r+r:ℤ) by omega)
  convert enough.add (last.of_le (by omega)) using 1
  rw [diff,term,ite_eq_right low.ne',ite_eq_right low.ne',sub_zero]
  push_cast
  have a := d.ne
  have b := den.ne
  field_simp
  ring

theorem change_long (late : 28 ≤ m) (slack : h+2 ≤ m) (cap : h ≤ 28) (pay : 2^m ∣ n) (near : High (z:ℚ) ((m:ℤ)+8))
    (pos : 0 < n) (span : 4*m ≤ J+7) (top : J < 2^m) :
    High ((∑ j ∈ range J, diff (n+1) z j)-2*z*((n:ℚ)+z)+z*n*(3898763/4:ℚ)) (2*(m:ℤ)+h) := by
  have step : High (∑ j ∈ range J, (diff (n+1) z j -
      (if j=0 then 2*z*((n:ℚ)+z) else 0)+(z:ℚ)*n*term j)) (2*(m:ℤ)+h) := by
    apply High.sum
    intro j mem
    by_cases eq : j=0
    · subst j
      simpa [term] using first_high slack pay near
    rw [ite_eq_right eq,sub_zero]
    exact weight_remainder slack pay near pos (by omega) (Nat.lt_of_le_of_lt (mem_range.mp mem) top)
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_ite_eq',ite_eq_left (mem_range.mpr
    (by omega : 0 < J))] at step
  have tail := (near.mul (power_div pay)).mul (slope_long (by omega : 34 ≤ J))
  convert step.sub (tail.of_le (by omega)) using 1
  ring

end Stripes.Group3
