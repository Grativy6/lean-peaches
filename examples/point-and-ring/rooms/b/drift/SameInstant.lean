import EarlyPurchase

/-! Neither the existing dial nor a reference bought at wave time
can succeed. A uniform lower bound eliminates every simultaneous split. -/
noncomputable section
namespace RingLab.Drift
open Real RingLab.Frame RingLab.Reference

theorem prior_fails : ¬Funded wave wave Windows.prior 0.00075 (bank 1.25 0.75) := by
  have x : 0 ≤ Windows.prior := by unfold Windows.prior;positivity
  have B : 0 < bank 1.25 0.75 := by linarith [later.1]
  intro ok
  obtain ⟨h,p⟩ := (price live live.le x (by norm_num) B).mp ok
  have m : effective wave wave Windows.prior ≤ 0.052067*0.433 := by
    rw [effective,min_eq_left (by unfold Windows.prior;linarith [pi_pos]),margin,←mul_sub]
    have q : cos (4*Windows.prior) - sin (4*Windows.prior) ≤ 0.433 := by
      linarith [Windows.dial]
    exact (mul_le_mul_of_nonneg_left q live.le).trans
      (mul_le_mul_of_nonneg_right magnitude.2 (by norm_num))
  have k := mul_le_mul later.2 (pow_le_pow_left₀ h.le m 2) (sq_nonneg _) (by norm_num)
  linarith only [k,p]

private theorem halves {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    8*(0.009:ℝ)^2 ≤ (0.009^2/a^2 + 0.009^2/b^2)*(a+b)^2 := by
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg (a-b))
    (show 0 ≤ a^2+4*a*b+b^2 by positivity)]

theorem short {d : ℝ} (hi : d < Windows.prior) :
    margin wave wave d ≤ 0.3*(π/16-d) := by
  have b : d<π/16 := hi.trans (by unfold Windows.prior; linarith [pi_pos])
  have h := Real.sin_le (show 0≤π/4-4*d by linarith)
  have s : cos (4*d)-sin (4*d) = √2*sin (π/4-4*d) := by
    rw [sin_sub,sin_pi_div_four,cos_pi_div_four]
    have l := sq_sqrt (show (0:ℝ)≤2 by norm_num)
    linear_combination (sin (4*d)-cos (4*d))/2 * l
  rw [margin,←mul_sub,s]
  have t : √(2:ℝ) < 1.42 := by rw [sqrt_lt' (by norm_num)];norm_num
  have k := mul_le_mul magnitude.2 t.le (sqrt_nonneg _) (by norm_num)
  have e := mul_le_mul_of_nonneg_left h (mul_nonneg live.le (sqrt_nonneg 2))
  have v := mul_le_mul_of_nonneg_right k (show 0≤π/4-4*d by linarith)
  linarith only [e,v,b]

theorem simultaneous_fails :
    ¬ Possible wave wave Windows.prior 0.00075 0.009 (bank 1.25 0.75) := by
  rintro (free|⟨R,p,lt,f⟩)
  · exact prior_fails free
  let d := 0.009/√R
  have hd : 0<d := by unfold d;positivity
  rcases le_or_gt Windows.prior d with old|new
  · rw [min_eq_left old] at f
    exact prior_fails (larger f (sub_le_self _ p.le))
  rw [min_eq_right new.le] at f
  obtain ⟨safe,enough⟩ := (price live live.le hd.le (by norm_num) (sub_pos.mpr lt)).mp f
  have hb : 0 < π/16-d := by unfold Windows.prior at new; linarith [pi_pos]
  rw [effective, min_eq_left (by linarith [pi_pos])] at safe enough
  have y := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ safe.le (short new) 2)
    (sub_pos.mpr lt).le
  have ok : 0.009^2/(π/16-d)^2 < bank 1.25 0.75 - R := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [enough,y]
  have diff := halves hd hb
  have r : 0.009^2/d^2 = R := Reference.refund _ (by norm_num) p
  rw [r,show d+(π/16-d)=π/16 by ring] at diff
  have cheap := mul_lt_mul_of_pos_right
    (show R+0.009^2/(π/16-d)^2<0.0163 by linarith [later.2])
    (show 0<(π/16)^2 by positivity)
  have upper := pow_le_pow_left₀ (show 0≤π/16 by positivity)
    (show π/16 ≤ 3.15/16 by linarith [pi_lt_d2]) 2
  linarith only [upper,cheap,diff]

theorem change_of_answer :
    One wave wave Windows.prior 0.00075 0.009 0.01 1.25 0.75 ∧
    ¬Possible wave wave Windows.prior 0.00075 0.009 (bank 1.25 0.75) :=
  ⟨early_purchase,simultaneous_fails⟩

#print axioms change_of_answer
end RingLab.Drift
