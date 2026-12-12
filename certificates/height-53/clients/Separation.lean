import clients.HorizontalDifference

/-! Normalize the two zeta readings by their second-difference factors.
A positive lower bound after cancellation is only used off the line. -/
noncomputable section
namespace CleanPeaches.Horizontal
open Complex

theorem product_lower {z : ℂ} : |z.im|^2 ≤ ‖z * (z+1)‖ := by
  have b := abs_im_le_norm (z+1)
  rw [add_im,one_im,add_zero] at b
  rw [sq,norm_mul]
  exact mul_le_mul (abs_im_le_norm _) b (abs_nonneg _) (norm_nonneg _)

theorem size_difference {s u : ℂ}
    (common : s.re + u.re = 1) (same : s.im = u.im) (large : 10 ≤ |s.im|) :
    ‖s+u+1‖ ≤ (1/4:ℝ) * ‖u*(u+1)‖ := by
  have upper := norm_le_abs_re_add_abs_im (s+u+1)
  rw [add_re,add_re,common,one_re,add_im,add_im,one_im,add_zero,← same,
    ← two_mul s.im,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num),abs_of_pos (by norm_num : (0:ℝ)<1+1)] at upper
  have lower := product_lower (z:=u)
  rw [← same] at lower
  nlinarith only [upper,lower,large,sq_nonneg (|s.im|-10)]

theorem normalized_small {z : ℂ} {a r : ℝ} (big : 1 ≤ a) (low : 0 ≤ r) :
    ‖z*(z+1)‖ * ‖normalize z a (-r)‖ ≤ 1 := by
  by_cases nz : z*(z+1) = 0
  · rw [nz,norm_zero,zero_mul];exact zero_le_one
  rw [normalize,weight,norm_div, mul_div_cancel₀ _ (norm_pos_iff.mpr nz).ne',
    norm_real,Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans big) _)]
  exact Real.rpow_le_one_of_one_le_of_nonpos big (neg_nonpos.mpr low)

theorem separated {s u : ℂ} {a r : ℝ}
    (p : 0 < s.re) (q : 0 < u.re) (common : s.re + u.re = 1)
    (same : s.im = u.im) (gap : s-u = (r:ℂ)) (low : 0 ≤ r)
    (large : 10 ≤ |s.im|) (big : 1 ≤ a) :
    (2*Real.log a-1/4)*r ≤ ‖s*(s+1)‖ * ‖normalize s a r - normalize u a (-r)‖ := by
  let S := s*(s+1)
  let U := u*(u+1)
  let f := normalize s a r
  let g := normalize u a (-r)
  have hs : S ≠ 0 := mul_ne_zero (ne_zero_of_re_pos p)
    (ne_zero_of_re_pos (by rw [Complex.add_re,one_re];linarith))
  have hu : U ≠ 0 := mul_ne_zero (ne_zero_of_re_pos q)
    (ne_zero_of_re_pos (by rw [Complex.add_re,one_re];linarith))
  have d : S-U = (r:ℂ)*(s+u+1) := by
    rw [← gap]
    unfold S U
    ring
  have hS : S * f = weight a r := mul_div_cancel₀ _ hs
  have hU : U * g = weight a (-r) := mul_div_cancel₀ _ hu
  have relation : weight a r - weight a (-r) = S*(f-g) + (S-U)*g := by
    rw [← hS, ← hU]
    ring
  have top := norm_add_le (S*(f-g)) ((S-U)*g)
  rw [← relation,weight,weight,← ofReal_sub,norm_real,Real.norm_eq_abs,
    norm_mul S (f-g),norm_mul (S-U) g,d,norm_mul (r:ℂ) (s+u+1),norm_real,Real.norm_eq_abs,abs_of_nonneg low] at top
  have error := mul_le_mul_of_nonneg_right
    (size_difference common same large) (norm_nonneg g)
  have bound : ‖s+u+1‖ * ‖g‖ ≤ 1/4 := by
    have ng : ‖U‖ * ‖g‖ ≤ 1 := normalized_small big low
    unfold U at ng
    linarith only [error,ng]
  have bottom := (lower_gap big low).trans (le_abs_self _)
  change _ ≤ ‖S‖ * ‖f-g‖
  linarith only [top,bottom,mul_le_mul_of_nonneg_left bound low]

theorem four {s u : ℂ} {r : ℝ}
    (p : 0 < s.re) (q : 0 < u.re) (common : s.re + u.re = 1)
    (same : s.im = u.im) (gap : s-u = (r:ℂ)) (low : 0 ≤ r)
    (large : 10 ≤ |s.im|) :
    (5/2)*r ≤ ‖s*(s+1)‖ * ‖normalize s 4 r - normalize u 4 (-r)‖ := by
  have cap : (5:ℝ)/2 ≤ 2*Real.log 4 - 1/4 := by
    rw [show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith only [Real.log_two_gt_d9]
  exact (mul_le_mul_of_nonneg_right cap low).trans
    (separated p q common same gap low large (by norm_num))

end CleanPeaches.Horizontal
