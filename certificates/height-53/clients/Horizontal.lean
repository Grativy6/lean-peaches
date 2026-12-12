import clients.PowerDifference
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Two equal-height observations separated horizontally by r. Every bound
on their difference retains the factor r, however small the separation. -/
noncomputable section
namespace CleanPeaches.Horizontal
open Set PowerDifference

theorem convex : ConvexOn ℝ (Ici 0) Real.sinh := by
  apply convexOn_of_deriv2_nonneg' (convex_Ici 0) Real.differentiable_sinh.differentiableOn
  · rw [Real.deriv_sinh]
    exact Real.differentiable_cosh.differentiableOn
  · intro x hx
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, Real.deriv_sinh,
      Real.deriv_cosh]
    exact Real.sinh_nonneg_iff.mpr hx

theorem signed_sinh {r : ℝ} (lo : 0 ≤ r) (hi : r ≤ 1) (z : ℝ) :
    |Real.sinh (z*r)| ≤ r*|Real.sinh z| := by
  have positive (x : ℝ) (p : 0 ≤ x) : |Real.sinh (x*r)| ≤ r*|Real.sinh x| := by
    rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg p lo)),
      abs_of_nonneg (Real.sinh_nonneg_iff.mpr p),mul_comm x]
    simpa only [smul_eq_mul,mul_zero,add_zero,Real.sinh_zero] using
      convex.2 (show x ∈ Ici (0:ℝ) from p) (show (0:ℝ) ∈ Ici (0:ℝ) by simp) lo (sub_nonneg.mpr hi)
        (by ring : r + (1-r) = 1)
  rcases le_total 0 z with h|h
  · exact positive z h
  · simpa only [neg_mul,Real.sinh_neg,abs_neg] using positive (-z) (neg_nonneg.mpr h)

theorem power_gap {r : ℝ} (lo : 0 ≤ r) (hi : r ≤ 1) {x : ℝ} (p : 0 < x) :
    |x^r - x^(-r)| ≤ r * |x - x⁻¹| := by
  have h := signed_sinh lo hi (Real.log x)
  rw [Real.sinh_eq,Real.sinh_eq,Real.exp_log p,Real.exp_neg (Real.log x),Real.exp_log p,
    abs_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  rw [Real.rpow_def_of_pos p,Real.rpow_def_of_pos p,mul_neg]
  linarith only [h]

theorem lower_gap {a r : ℝ} (large : 1 ≤ a) (nn : 0 ≤ r) :
    2*Real.log a*r ≤ a^r - a^(-r) := by
  have p := zero_lt_one.trans_le large
  have h := Real.self_le_sinh_iff.mpr (mul_nonneg (Real.log_nonneg large) nn)
  rw [Real.rpow_def_of_pos p,Real.rpow_def_of_pos p,mul_neg]
  rw [Real.sinh_eq] at h
  linarith only [h]

def weight (a r : ℝ) : ℂ := ((a^r:ℝ):ℂ)

theorem scale_power (s : ℂ) {x a : ℝ} (xp : 0 < x) (ap : 0 < a) (r : ℝ) :
    weight a r * fall (s+(r:ℂ)/2+2) x =
      weight (a/Real.sqrt x) r * fall (s+2) x := by
  rw [weight,weight,Real.div_rpow ap.le (Real.sqrt_nonneg _),Real.sqrt_eq_rpow,
    ← Real.rpow_mul xp.le,Complex.ofReal_div,Complex.ofReal_cpow xp.le,fall,fall]
  push_cast
  have nx : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr xp.ne'
  rw [show -(s+(r:ℂ)/2+2) = -(s+2) + -(1/2*(r:ℂ)) by ring,Complex.cpow_add _ _ nx,
    Complex.cpow_neg _ (1/2*(r:ℂ))]
  ring

/-- The centered difference removes the common phase before taking norms.
The scale a gives the distinguished address a². -/
theorem kernel {s u : ℂ} {a r x : ℝ}
    (common : ((s+u)/2).re = 1/2) (gap : s-u = (r:ℂ))
    (lo : 0 ≤ r) (hi : r ≤ 1) (ap : 0 < a) (xp : 0 < x) :
    ‖weight a r * fall (s+2) x - weight a (-r) * fall (u+2) x‖ ≤
      (r/a) * |a^2-x| * x^(-3:ℝ) := by
  let z := (s+u)/2
  have left : s = z + (r:ℂ)/2 := by unfold z; rw [← gap];ring
  have right : u = z + ((-r:ℝ):ℂ)/2 := by unfold z; rw [Complex.ofReal_neg,← gap];ring
  rw [left,right,scale_power z xp ap,scale_power z xp ap,← sub_mul,norm_mul,weight,weight,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,fall,
    Complex.norm_cpow_eq_rpow_re_of_pos xp,Complex.neg_re,Complex.add_re,
    show z.re = 1/2 from common,Complex.re_ofNat]
  apply (mul_le_mul_of_nonneg_right (power_gap lo hi (by positivity :
    0 < a/Real.sqrt x)) (by positivity : 0 ≤ x^(-(1/2+2):ℝ))).trans_eq
  have base : a / Real.sqrt x - (a / Real.sqrt x)⁻¹ =
      (a^2-x)/(a*Real.sqrt x) := by
    rw [inv_div]
    field_simp
    nlinarith only [Real.sq_sqrt xp.le]
  have split : x^(-(1/2+2):ℝ) = x^(-3:ℝ)*Real.sqrt x := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add xp]
    norm_num
  rw [base,abs_div,abs_of_pos (by positivity : 0 < a*Real.sqrt x),split]
  field_simp

end CleanPeaches.Horizontal
