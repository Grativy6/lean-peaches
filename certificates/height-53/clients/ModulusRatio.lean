import clients.Separation

/-! Only the change in the modulus of the normalizing product matters
in the lower bound. At height at least ten it costs at most r/48. -/
noncomputable section
namespace CleanPeaches.Horizontal
open Complex

theorem factor_ratio {s u : ℂ} {r : ℝ} (nn : 0 ≤ r)
    (same : s.im = u.im) (large : 10 ≤ |s.im|) (delta : s.re^2-u.re^2 = r) :
    ‖s‖ ≤ (1+r/200) * ‖u‖ := by
  have b := large.trans (same ▸ abs_im_le_norm u : |s.im| ≤ ‖u‖)
  have low : 100 ≤ ‖u‖^2 := by nlinarith only [b]
  have diff : ‖s‖^2 - ‖u‖^2 = r := by
    rw [Complex.sq_norm,Complex.sq_norm,normSq_apply,normSq_apply,same]
    linarith only [delta]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow]
  linarith only [diff, mul_le_mul_of_nonneg_left low nn,sq_nonneg (r*‖u‖)]

theorem product_ratio {s u : ℂ} {r : ℝ}
    (common : s.re + u.re = 1) (same : s.im = u.im)
    (gap : s-u = (r:ℂ)) (low : 0 ≤ r) (high : r ≤ 1) (large : 10 ≤ |s.im|) :
    ‖s*(s+1)‖ ≤ (1+r/48) * ‖u*(u+1)‖ := by
  have d := congrArg re gap
  rw [sub_re,ofReal_re] at d
  have h := factor_ratio low same large (by rw [← d,sq_sub_sq,common,one_mul])
  have k := factor_ratio (show 0 ≤ 3*r by positivity)
    (show (s+1).im = (u+1).im by simpa using same)
    (show 10 ≤ |(s+1).im| by simpa using large) (by
      rw [add_re,one_re,add_re,one_re,← d]
      linear_combination (s.re-u.re)*common)
  rw [norm_mul,norm_mul]
  apply (mul_le_mul h k (norm_nonneg _) (by positivity)).trans
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_left high low,low])
    (by positivity)

theorem sharp_separated {s u : ℂ} {a r : ℝ}
    (p : 0 < s.re) (q : 0 < u.re) (common : s.re + u.re = 1)
    (same : s.im = u.im) (gap : s-u = (r:ℂ)) (low : 0 ≤ r) (high : r ≤ 1)
    (large : 10 ≤ |s.im|) (big : 1 ≤ a) :
    (2*Real.log a-1/48)*r ≤ ‖s*(s+1)‖ * ‖normalize s a r - normalize u a (-r)‖ := by
  have hs : s*(s+1) ≠ 0 := mul_ne_zero (ne_zero_of_re_pos p)
    (ne_zero_of_re_pos (by rw [Complex.add_re,one_re];linarith))
  have hu : u*(u+1) ≠ 0 := mul_ne_zero (ne_zero_of_re_pos q)
    (ne_zero_of_re_pos (by rw [Complex.add_re,one_re];linarith))
  have exact_norm (z : ℂ) (nz : z*(z+1) ≠ 0) (b : ℝ) :
      ‖z*(z+1)‖ * ‖normalize z a b‖ = a^b := by
    rw [normalize,weight,norm_div,mul_div_cancel₀ _ (norm_pos_iff.mpr nz).ne',
      norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans big) _)]
  have e := mul_le_mul_of_nonneg_right (product_ratio common same gap low high large)
    (norm_nonneg (normalize u a (-r)))
  rw [mul_assoc (1+r/48),exact_norm u hu] at e
  have base := mul_le_mul_of_nonneg_left
    (norm_sub_norm_le (normalize s a r) (normalize u a (-r))) (norm_nonneg (s*(s+1)))
  rw [mul_sub,exact_norm s hs] at base
  have small := Real.rpow_le_one_of_one_le_of_nonpos big (neg_nonpos.mpr low)
  linarith only [base,e,lower_gap big low,mul_le_mul_of_nonneg_left small low]

end CleanPeaches.Horizontal
