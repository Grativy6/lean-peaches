import QuarterRest

noncomputable section
namespace Stripes.Seven
open Center Slide SquareTest Finset

variable {j n m J z : ℕ}

def term (j : ℕ) :=
  if j=0 then (0:ℚ) else slopeWeight 1 (j+1)/((j:ℚ)+1)^2

theorem four_logs (j : ℕ) (live : j≠0) : 4*Nat.log 2 j ≤ j+4 := by
  have all (r : ℕ) : 4*r ≤ 2^r+4 := by
    induction r with
    | zero => decide
    | succ k ih =>
      by_cases low : k<2
      · rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;> decide
      have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2 ≤ k)
      rw [pow_succ]
      omega
  have := all (Nat.log 2 j)
  have := Nat.pow_log_le_self 2 live
  omega

theorem three_logs_room (j : ℕ) (late : 11 ≤ j) : 3*Nat.log 2 j+2 ≤ j := by
  have all (r : ℕ) (ok : 4 ≤ r) : 3*r+2 ≤ 2^r := by
    induction r,ok using Nat.le_induction with
    | base => decide
    | succ k _ ih => rw [pow_succ];omega
  by_cases low : Nat.log 2 j < 4
  · omega
  exact (all _ (by omega)).trans (Nat.pow_log_le_self 2 (by omega))

theorem later_slope (low : 10 ≤ j) : High (term j) 2 := by
  obtain ⟨r,cap,d⟩ := positive_price j
  rw [term,ite_eq_right (by omega : j≠0)]
  have := three_logs_room (j+1) (by omega)
  exact ((strong_slope (by decide : 1≤1) (j+1)).div d.sq).of_le (by omega)

set_option maxHeartbeats 800000 in
theorem early_slope : High ((∑ j ∈ range 10, term j)-55/84) 2 := by
  have eq : (∑ j ∈ range 10, term j)-55/84 = 669092/1250235 := by
    norm_num [sum_range_succ,term,slopeWeight,den,Nat.choose_one_right]
  have left := power_div (by decide : 2^2 ∣ 669092)
  have right := exact_odd (by decide : Odd (1250235:ℕ))
  rw [eq]
  simpa using left.div right

theorem total_slope (low : 10 ≤ J) : High ((∑ j ∈ range J, term j)-55/84) 2 := by
  have tail : High (∑ j ∈ range J \ range 10, term j) 2 := by
    apply High.sum
    intro j mem
    exact later_slope (by have := (mem_sdiff.mp mem).2;rw [mem_range] at this;omega)
  rw [sum_sdiff_eq_sub (range_mono low)] at tail
  simpa only [sub_add_sub_cancel] using tail.add early_slope

theorem shifted_term (late : 28 ≤ m) (pay : 2^m ∣ n) (near : High (z:ℚ) ((m:ℤ)+4))
    (pos : 0 < n) (low : 0 < j) (top : j+1 < 2^m) :
    High (diff (n+1) z j+(z:ℚ)*n*term j) (2*(m:ℤ)+6) := by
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
  have enough := first.of_le (show 2*(m:ℤ)+6 ≤ m+4+
    (2*(m:ℤ)+↑(j+1:ℕ)-2*Nat.log 2 (j+1))-(r+r:ℤ) by omega)
  convert enough.add (last.of_le (by omega)) using 1
  rw [diff,term,ite_eq_right low.ne',ite_eq_right low.ne',sub_zero]
  push_cast
  have a := d.ne
  have b := den.ne
  field_simp
  ring

end Stripes.Seven
