import clients.PulseInversion
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Average the parity column over a continuous scale parameter. Translation
by one bit-width complements the integrand, up to two short end intervals. -/
noncomputable section
namespace CleanPeaches.Smoothed
open Pulse MeasureTheory Complex Set Filter

def stripe (x t : ℝ) := bit (x/t)
def average (x : ℝ) := ∫ t in (0:ℝ)..1, stripe x t

theorem stripe_measurable : Measurable (Function.uncurry stripe) := by
  have mb : Measurable bit := measurable_const.mul (sensor_measurable 2)
  exact mb.comp (measurable_fst.div measurable_snd)

theorem stripe_integrable (x a b : ℝ) :
    IntervalIntegrable (stripe x) volume a b := by
  apply (intervalIntegrable_const (c:=(1:ℝ))).mono_fun'
  · have mb : Measurable bit := measurable_const.mul (sensor_measurable 2)
    exact (mb.comp (by fun_prop : Measurable (fun t : ℝ ↦ x/t))).aestronglyMeasurable
  · exact .of_forall fun _ ↦ bit_le _

theorem average_measurable : Measurable average := by
  unfold average
  simp only [intervalIntegral.integral_of_le zero_le_one]
  exact (stripe_measurable.stronglyMeasurable.integral_prod_right
    (ν:=volume.restrict (Ioc (0:ℝ) 1))).measurable

theorem average_le (x : ℝ) : ‖average x‖ ≤ 1 := by
  simpa [average] using intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=(0:ℝ)) (b:=1) (C:=1) (f:=stripe x) (fun _ _ ↦ bit_le _)

theorem flip {x t : ℝ} (p : 0 < x) (nn : 0 ≤ t) : stripe x t + stripe x (t+x) = 1 := by
  simp only [stripe,bit_value,inv_div,add_div,div_self p.ne',
    Nat.floor_add_one (div_nonneg nn p.le)]
  norm_cast
  omega

theorem center {x : ℝ} (p : 0 < x) : ‖average x - (1:ℂ)/2‖ ≤ x := by
  have flipInt : average x + (∫ t in x..1+x, stripe x t) = 1 := by
    have shift := intervalIntegral.integral_comp_add_right (a:=0) (b:=1) (stripe x) x
    rw [zero_add] at shift
    rw [average, ← shift, ← intervalIntegral.integral_add (stripe_integrable ..)
      (by simpa using (stripe_integrable x (0+x) (1+x)).comp_add_right x)]
    have one : (∫ _t in (0:ℝ)..1, (1:ℂ)) = 1 := by simp
    refine Eq.trans ?_ one
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    exact flip p ht.1
  have left := intervalIntegral.integral_add_adjacent_intervals (stripe_integrable x 0 x)
    (stripe_integrable x x (1+x))
  have right := intervalIntegral.integral_add_adjacent_intervals (stripe_integrable x 0 1)
    (stripe_integrable x 1 (1+x))
  have eq : 2 * (average x - (1:ℂ)/2) =
      (∫ t in (0:ℝ)..x, stripe x t) - (∫ t in (1:ℝ)..1+x, stripe x t) := by
    unfold average at *
    linear_combination flipInt - left + right
  have first : ‖∫ t in (0:ℝ)..x, stripe x t‖ ≤ x := by
    simpa [abs_of_pos p] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=0) (b:=x) (f:=stripe x) (C:=1) (fun _ _ ↦ bit_le _)
  have last : ‖∫ t in (1:ℝ)..1+x, stripe x t‖ ≤ x := by
    simpa [abs_of_pos p] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=1) (b:=1+x) (f:=stripe x) (C:=1) (fun _ _ ↦ bit_le _)
  have h := (norm_sub_le (∫ t in (0:ℝ)..x, stripe x t)
    (∫ t in (1:ℝ)..1+x, stripe x t)).trans (add_le_add first last)
  rw [← eq,norm_mul,Complex.norm_ofNat] at h
  linarith only [h]

def probe (s : ℂ) (d x : ℝ) := wave s x * average (d*x)
def prim (s : ℂ) (d u : ℝ) := ∫ x in (0:ℝ)..u, probe s d x

theorem wave_integrable {s : ℂ} (p : 0 < s.re) (a b : ℝ) :
    IntervalIntegrable (wave s) volume a b :=
  intervalIntegral.intervalIntegrable_cpow' (by rw [sub_re,one_re]; linarith)

theorem probe_integrable {s : ℂ} (p : 0 < s.re) (d a b : ℝ) :
    IntervalIntegrable (probe s d) volume a b := by
  apply (wave_integrable p a b).mono_fun
  · have hm := average_measurable
    have h : Measurable (probe s d) := by unfold probe wave; fun_prop
    exact h.aestronglyMeasurable
  · refine .of_forall fun x ↦ ?_
    change ‖wave s x * average (d*x)‖ ≤ ‖wave s x‖
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (average_le _)

private instance : IsFiniteMeasure cellMeasure :=
  isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioc])

theorem zero_moment {s : ℂ} (p : 0 < s.re) (off : s ≠ 1) (zero : riemannZeta s = 0)
    {d : ℝ} (hd : 1 ≤ d) : prim s d 1 = 0 := by
  let f (x t : ℝ) := wave s x * stripe (d*x) t
  have product : Integrable (Function.uncurry f) (cellMeasure.prod cellMeasure) := by
    have w : Integrable (wave s) cellMeasure :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (wave_integrable p 0 1)
    apply (w.comp_fst cellMeasure).mono
    · have m : Measurable (Function.uncurry f) := by
        have mb : Measurable bit := measurable_const.mul (sensor_measurable 2)
        change Measurable (fun z : ℝ × ℝ ↦ (z.1:ℂ)^(s-1) * bit (d*z.1/z.2))
        fun_prop
      exact m.aestronglyMeasurable
    · refine .of_forall fun z ↦ ?_
      change ‖wave s z.1 * stripe (d*z.1) z.2‖ ≤ ‖wave s z.1‖
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (bit_le _)
  have asInt : prim s d 1 = ∫ x, ∫ t, f x t ∂cellMeasure ∂cellMeasure := by
    simp only [prim,probe,average,cellMeasure,intervalIntegral.integral_of_le zero_le_one,
      f,integral_const_mul]
  rw [asInt,integral_integral_swap product]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem (μ:=volume)
    (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with t ht
  have valid : 1 ≤ d/t := by
    rw [le_div_iff₀ ht.1,one_mul]
    exact ht.2.trans hd
  have eq : (fun x ↦ f x t) = kernel s (d/t) := by
    funext x
    dsimp only [f,stripe,kernel]
    rw [div_mul_eq_mul_div]
  rw [eq]
  simp only [Pi.zero_apply]
  simpa only [Pulse.part, cellMeasure,intervalIntegral.integral_of_le zero_le_one]
    using total_zero p off zero valid

theorem silent {d x : ℝ} (big : 1 < d*x) : average (d*x) = 0 := by
  have eq : (∫ t in (0:ℝ)..1, stripe (d*x) t) = ∫ _ in (0:ℝ)..1, (0:ℂ) := by
    apply intervalIntegral.integral_congr_ae
    refine .of_forall fun t ht ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    have gt : 1 < d*x/t := by
      rw [lt_div_iff₀ ht.1,one_mul]
      exact ht.2.trans_lt big
    simp only [stripe,bit,sensor_of_one_lt gt,mul_zero]
  simpa only [average,intervalIntegral.integral_zero] using eq

def centered (s : ℂ) (d x : ℝ) := wave s x * (average (d*x) - 1/2)
def residual (s : ℂ) (d u : ℝ) := ∫ x in (0:ℝ)..u, centered s d x

theorem centered_eq (s : ℂ) (d : ℝ) :
    centered s d = fun x ↦ probe s d x - wave s x * (1/2) := by
  funext x
  rw [centered,probe,mul_sub]

theorem integrable_center {s : ℂ} (p : 0 < s.re) (d a b : ℝ) :
    IntervalIntegrable (centered s d) volume a b := by
  rw [centered_eq]
  exact (probe_integrable p d a b).sub ((wave_integrable p a b).mul_const _)

theorem residual_eq {s : ℂ} (p : 0 < s.re) (d u : ℝ) :
    residual s d u = prim s d u - (∫ x in (0:ℝ)..u, wave s x) * (1/2) := by
  rw [residual,centered_eq,
    intervalIntegral.integral_sub (probe_integrable p d 0 u) ((wave_integrable p 0 u).mul_const _),
    intervalIntegral.integral_mul_const,prim]

theorem centered_le (s : ℂ) {d x : ℝ} (dp : 0 < d) (xp : 0 < x) :
    ‖centered s d x‖ ≤ d*x^s.re := by
  rw [centered,norm_mul,wave,norm_cpow_eq_rpow_re_of_pos xp,sub_re,one_re]
  refine (mul_le_mul_of_nonneg_left (center (mul_pos dp xp)) (by positivity :
    0 ≤ x^(s.re-1))).trans_eq ?_
  rw [Real.rpow_sub_one xp.ne']
  field_simp

theorem patch {s : ℂ} (p : 0 < s.re) {d a b : ℝ} (dp : 0 < d) (nn : 0 ≤ a) (le : a ≤ b) :
    ‖∫ x in a..b, centered s d x‖ ≤ d*b^s.re*(b-a) := by
  rw [← abs_of_nonneg (sub_nonneg.mpr le)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [uIoc_of_le le] at hx
  have xp := nn.trans_lt hx.1
  exact (centered_le s dp xp).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow xp.le hx.2 p.le) dp.le)

theorem scaled (s : ℂ) {d u : ℝ} (hd : 0 < d) :
    (d:ℂ)^s * residual s d u = residual s 1 (d*u) := by
  have eq : (∫ x in (0:ℝ)..u, centered s 1 (d*x)) =
      (d:ℂ)^(s-1) * residual s d u := by
    rw [residual, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [centered,one_mul,wave,ofReal_mul,ofReal_mul_cpow hd.le]
    ring
  rw [intervalIntegral.integral_comp_mul_left (centered s 1) hd.ne',
    mul_zero, Complex.real_smul, ofReal_inv] at eq
  have nd : (d:ℂ) ≠ 0 := ofReal_ne_zero.mpr hd.ne'
  rw [cpow_sub _ _ nd,cpow_one] at eq
  unfold residual
  unfold residual at eq
  field_simp at eq
  exact eq.symm

/-- The entire bound is now independent of the label d. -/
theorem flat_difference {s : ℂ} (p : 0 < s.re) (small : s.re ≤ 1)
    {d u : ℝ} (hd : 0 < d) (hu : 0 < u) :
    ‖prim s d u - prim s (d+1) u‖ ≤ (1 + ‖s‖) * u^s.re * u := by
  have dp : 0 < d+1 := by linarith
  have nn := (mul_pos hd hu).le
  have le : d*u ≤ (d+1)*u := by linarith
  have bridge := intervalIntegral.integral_add_adjacent_intervals
    (integrable_center p 1 0 (d*u)) (integrable_center p 1 (d*u) ((d+1)*u))
  have edge : ‖residual s 1 ((d+1)*u) - residual s 1 (d*u)‖ ≤
      (d+1)^s.re * u^s.re * u := by
    rw [residual,residual,← bridge,add_sub_cancel_left]
    simpa only [one_mul, Real.mul_rpow dp.le hu.le,
      show (d+1)*u-d*u = u by ring] using patch p zero_lt_one nn le
  have cap : ‖residual s d u‖ ≤ d * u^s.re * u := by
    simpa only [residual,sub_zero] using patch p hd (le_refl 0) hu.le
  have eq : ((d+1:ℝ):ℂ)^s * (residual s (d+1) u - residual s d u) =
      (residual s 1 ((d+1)*u) - residual s 1 (d*u)) -
        (((d+1:ℝ):ℂ)^s - (d:ℂ)^s) * residual s d u := by
    rw [← scaled s dp, ← scaled s hd]
    ring
  have lim := norm_sub_le (residual s 1 ((d+1)*u) - residual s 1 (d*u))
    ((((d+1:ℝ):ℂ)^s - (d:ℂ)^s) * residual s d u)
  rw [← eq,norm_mul,norm_cpow_eq_rpow_re_of_pos dp,norm_mul] at lim
  have upper := lim.trans (add_le_add edge
    (mul_le_mul (power_step p small hd) cap (norm_nonneg _) (by positivity)))
  have norm : ‖prim s d u - prim s (d+1) u‖ =
      ‖residual s (d+1) u - residual s d u‖ := by
    rw [norm_sub_rev,residual_eq p,residual_eq p,sub_sub_sub_cancel_right]
  rw [norm]
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos dp s.re)
  refine upper.trans ?_
  have growth := mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hd.le (by linarith : d ≤ d+1) p.le)
    (by positivity : 0 ≤ ‖s‖ * u^s.re * u)
  rw [Real.rpow_sub_one hd.ne']
  have eq' : d^s.re/d * ‖s‖ * (d * u^s.re * u) = d^s.re * (‖s‖ * u^s.re * u) := by
    field_simp
  rw [eq']
  linarith only [growth]

end CleanPeaches.Smoothed
