import FinitePast

/-! More leakage gives relatively more weight to younger contributions.
Compare directly to the multiplier at the one change of sign. -/
noncomputable section
namespace RingLab.Leak
open Real Set MeasureTheory
variable {k l w x y : ℝ}

theorem reweight (l k y : ℝ) : f l y = exp ((l-k)/y) * f k y := by
  unfold f
  rw [←mul_assoc, mul_comm _ (y^3),mul_assoc,← exp_add]
  ring_nf

/-- At any old optimum (or later), the score for larger loss is
strictly falling in physical time. No comparison with an infinite past. -/
theorem advance (hx : 0<x) (hw : x<w) (hl : k<l) (old : test k w x ≤ 0) :
    test l w x < 0 := by
  have small : x < 9/2 := lt_of_not_ge fun no => (not_lt_of_ge old) (young k no hw.le)
  obtain ⟨c,⟨hc,hcw⟩,left,right⟩ := pivot hx hw small
  have pc := hx.trans hc
  have pw := hx.trans hw
  let m (y : ℝ) := exp ((l-k)/y)
  have dec {a b : ℝ} (pa : 0<a) (lt : a<b) : m b < m a :=
    exp_lt_exp.mpr (div_lt_div_of_pos_left (sub_pos.mpr hl) pa lt)
  have r (y : ℝ) : poly x y*f l y = m y * (poly x y*f k y) := by
    rw [reweight l k y]
    unfold m;ring
  have dc (z : ℝ) : ContinuousOn (fun y => poly x y * f z y) (Icc x w) := by
    intro y hy
    have hi := f_cont z (hx.trans_le hy.1)
    apply ContinuousAt.continuousWithinAt
    unfold poly; fun_prop
  have edge : w^2*f l w ≤ m c * (w^2*f k w) := by
    rw [reweight l k w, mul_left_comm]
    exact mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (div_le_div_of_nonneg_left (by linarith) pc hcw))
      (mul_pos (pow_pos pw _) (f_pos k pw)).le
  have body : (∫ y in x..w, poly x y*f l y) <
      m c * (∫ y in x..w, poly x y*f k y) := by
    rw [←intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hw
      (dc l) ((dc k).const_mul (m c)) ?_ ?_
    · intro y hy
      rw [r]
      have py := hx.trans hy.1
      have inI : y ∈ Icc x w := ⟨hy.1.le,hy.2⟩
      rcases lt_trichotomy y c with h|h|h
      · exact mul_le_mul_of_nonpos_right (dec py h).le
          (mul_nonpos_of_nonpos_of_nonneg (left y inI h) (f_pos k py).le)
      · rw [h]
      exact mul_le_mul_of_nonneg_right (dec pc h).le
        (mul_nonneg (right y inI h) (f_pos k py).le)
    refine ⟨x,⟨le_rfl,hw.le⟩,?_⟩
    rw [r]
    exact mul_lt_mul_of_neg_right (dec hx hc)
      (mul_neg_of_neg_of_pos (poly_start hx small) (f_pos k hx))
  rw [finite_past k hx hw.le] at old
  rw [finite_past l hx hw.le]
  have b := add_lt_add_of_le_of_lt edge body
  rw [←mul_add] at b
  exact b.trans_le (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le old)

theorem zero_charge (hx : 0<x) (hw : x≤w) :
    (∫ y in x..w, f 0 y) = four x - four w := by
  have der (y : ℝ) (_ : y ∈ uIcc x w) : HasDerivAt (fun t => -four t) (f 0 y) y := by
    simpa [f] using (four_diff y).fun_neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der (f_int 0 hx hw)]
  ring

theorem no_loss (hx : 0<x) (hw : x≤w) :
    test 0 w x = -x * ChargeClock.slope w x := by
  rw [test, zero_charge hx hw, f, d, ChargeClock.slope]
  simp only [zero_div, add_zero]
  ring

end RingLab.Leak
