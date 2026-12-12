import CleanPeaches.ResidueMellin
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! A bounded parity pulse. Its Mellin primitive at a small cutoff changes
slowly under dilation, including at zeros of the zeta function. -/
noncomputable section
namespace CleanPeaches.Pulse
open Complex Set MeasureTheory Filter

def bit (x : ℝ) : ℂ := 2 * sensor 2 x
def wave (s : ℂ) (x : ℝ) : ℂ := (x:ℂ)^(s-1)
def kernel (s : ℂ) (d x : ℝ) : ℂ := wave s x * bit (d*x)
def part (s : ℂ) (d u : ℝ) := ∫ x in (0:ℝ)..u, kernel s d x

theorem bit_value (x : ℝ) : bit x = ((⌊x⁻¹⌋₊ % 2 : ℕ):ℂ) := by
  simp [bit,sensor]
  ring

theorem bit_le (x : ℝ) : ‖bit x‖ ≤ 1 := by
  rw [bit_value, Complex.norm_natCast]
  exact_mod_cast (show ⌊x⁻¹⌋₊ % 2 ≤ 1 by omega)

theorem norm_kernel (s : ℂ) (d : ℝ) {x : ℝ} (hx : 0 < x) :
    ‖kernel s d x‖ ≤ x^(s.re-1) := by
  rw [kernel,norm_mul,wave,norm_cpow_eq_rpow_re_of_pos hx,sub_re,one_re]
  exact mul_le_of_le_one_right (by positivity) (bit_le _)

theorem integrable {s : ℂ} (p : 0 < s.re) (d : ℝ) {a b : ℝ} (ha : 0 ≤ a) (ab : a ≤ b) :
    IntervalIntegrable (kernel s d) volume a b := by
  have g : IntervalIntegrable (fun x : ℝ ↦ x^(s.re-1)) volume a b :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  apply g.mono_fun'
  · have meas : Measurable (kernel s d) := by
      unfold kernel wave bit
      have m : Measurable (fun x : ℝ ↦ sensor 2 (d*x)) :=
        (sensor_measurable 2).comp (by fun_prop : Measurable (fun x : ℝ ↦ d*x))
      fun_prop
    exact meas.aestronglyMeasurable
  · rw [uIoc_of_le ab]
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=a) (b:=b))] with x hx
    exact norm_kernel s d (ha.trans_lt hx.1)

theorem part_le {s : ℂ} (p : 0 < s.re) (d : ℝ) {u : ℝ} (hu : 0 < u) :
    ‖part s d u‖ ≤ u^s.re/s.re := by
  apply (intervalIntegral.norm_integral_le_of_norm_le (g:=fun x : ℝ ↦ x^(s.re-1))
    hu.le (.of_forall fun _ hx ↦ norm_kernel s d hx.1)
    (intervalIntegral.intervalIntegrable_rpow' (by linarith))).trans
  rw [integral_rpow (Or.inl (by linarith)),sub_add_cancel,Real.zero_rpow p.ne',sub_zero]

theorem scale (s : ℂ) {d u : ℝ} (hd : 0 < d) :
    (d:ℂ)^s * part s d u = part s 1 (d*u) := by
  have eq : (∫ x in (0:ℝ)..u, kernel s 1 (d*x)) =
      (d:ℂ)^(s-1) * part s d u := by
    rw [part, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [kernel,one_mul,wave,ofReal_mul,ofReal_mul_cpow hd.le]
    ring
  rw [intervalIntegral.integral_comp_mul_left (kernel s 1) hd.ne',
    mul_zero, Complex.real_smul, ofReal_inv] at eq
  have nd : (d:ℂ) ≠ 0 := ofReal_ne_zero.mpr hd.ne'
  rw [cpow_sub _ _ nd,cpow_one] at eq
  unfold part
  unfold part at eq
  field_simp at eq
  exact eq.symm

/-- At a zero, every dilation has zero complete observation. -/
theorem total_zero {s : ℂ} (p : 0 < s.re) (off : s ≠ 1) (zero : riemannZeta s = 0)
    {d : ℝ} (hd : 1 ≤ d) : part s d 1 = 0 := by
  have pos : 0 < d := zero_lt_one.trans_le hd
  have z := mellin_sensor_identity p off (show (0:ℕ)<2 by decide)
  rw [zero,mul_zero] at z
  have gone := (mul_eq_zero.mp z).resolve_left (ne_zero_of_re_pos p)
  have eq : part s 1 d = 2 * mellin (sensor 2) s := by
    rw [mellin,setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (show Ioc 0 d ⊆ Ioi 0 from Ioc_subset_Ioi_self) (by
        intro x hx
        have h : d < x := lt_of_not_ge fun le ↦ hx.2 ⟨hx.1,le⟩
        simp [sensor_of_one_lt (hd.trans_lt h)]),
        ← intervalIntegral.integral_of_le pos.le, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [kernel,one_mul,bit,wave,smul_eq_mul]
    ring
  have h := scale (u:=1) s pos
  rw [mul_one,eq,gone,mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left
    (cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr pos.ne')))

theorem wave_integral {s : ℂ} (p : 0 < s.re) (a b : ℝ) :
    (∫ x in a..b, wave s x) = ((b:ℂ)^s - (a:ℂ)^s)/s := by
  unfold wave
  rw [integral_cpow (Or.inl (by rw [sub_re,one_re]; linarith)),sub_add_cancel]

private theorem wave_norm {s : ℂ} {a x : ℝ} (small : s.re ≤ 1) (pos : 0 < a) (le : a ≤ x) :
    ‖wave s x‖ ≤ a^(s.re-1) := by
  rw [wave,norm_cpow_eq_rpow_re_of_pos (pos.trans_le le),sub_re,one_re]
  exact Real.rpow_le_rpow_of_nonpos pos le (sub_nonpos.mpr small)

theorem power_step {s : ℂ} (p : 0 < s.re) (small : s.re ≤ 1) {d : ℝ} (hd : 0 < d) :
    ‖((d+1:ℝ):ℂ)^s - (d:ℂ)^s‖ ≤ d^(s.re-1) * ‖s‖ := by
  have lim : ‖∫ x in d..d+1, wave s x‖ ≤ d^(s.re-1) * |d+1-d| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le (by linarith : d ≤ d+1)] at hx
    exact wave_norm small hd hx.1.le
  rw [wave_integral p,norm_div,add_sub_cancel_left,abs_one,mul_one] at lim
  exact (div_le_iff₀ (norm_pos_iff.mpr (ne_zero_of_re_pos p))).mp lim

theorem segment {s : ℂ} (p : 0 < s.re) (small : s.re ≤ 1) {d u : ℝ}
    (hd : 0 < d) (hu : 0 < u) :
    ‖part s 1 ((d+1)*u) - part s 1 (d*u)‖ ≤ d^(s.re-1) * u^s.re := by
  have pos := mul_pos hd hu
  have le : d*u ≤ (d+1)*u := by linarith
  have adjacent := intervalIntegral.integral_add_adjacent_intervals (integrable p 1 le_rfl pos.le)
    (integrable p 1 pos.le le)
  unfold part
  rw [← adjacent,add_sub_cancel_left]
  have lim : ‖∫ x in d*u..(d+1)*u, kernel s 1 x‖ ≤
      (d*u)^(s.re-1) * |(d+1)*u-d*u| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le le] at hx
    exact (norm_kernel s 1 (pos.trans hx.1)).trans
      (Real.rpow_le_rpow_of_nonpos pos hx.1.le (sub_nonpos.mpr small))
  rw [show (d+1)*u-d*u = u by ring, abs_of_pos hu,Real.mul_rpow hd.le hu.le,
      Real.rpow_sub_one hu.ne',mul_assoc,div_mul_cancel₀ _ hu.ne'] at lim
  exact lim

/-- A logarithmic cost in the dilation parameter. The signed pulse is
discontinuous, so we compare its two scaled primitives before taking norms. -/
theorem difference {s : ℂ} (p : 0 < s.re) (small : s.re ≤ 1) {d u : ℝ}
    (hd : 0 < d) (hu : 0 < u) :
    ‖part s d u - part s (d+1) u‖ ≤ (1 + ‖s‖/s.re) * u^s.re / d := by
  have hd' : 0 < d+1 := by linarith
  have eq :
      ((d+1:ℝ):ℂ)^s * (part s (d+1) u - part s d u) =
        (part s 1 ((d+1)*u) - part s 1 (d*u)) -
          (((d+1:ℝ):ℂ)^s - (d:ℂ)^s) * part s d u := by
    rw [← scale s hd', ← scale s hd]
    ring
  have lim := (norm_sub_le (part s 1 ((d+1)*u) - part s 1 (d*u))
    ((((d+1:ℝ):ℂ)^s - (d:ℂ)^s) * part s d u))
  rw [← eq,norm_mul,norm_cpow_eq_rpow_re_of_pos hd',norm_mul] at lim
  have upper := lim.trans (add_le_add (segment p small hd hu)
    (mul_le_mul (power_step p small hd) (part_le p d hu) (norm_nonneg _) (by positivity)))
  have ge := mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hd.le (by linarith : d ≤ d+1) p.le)
    (norm_nonneg (part s (d+1) u - part s d u))
  rw [norm_sub_rev]
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hd s.re)
  apply (ge.trans upper).trans_eq
  rw [Real.rpow_sub_one hd.ne']
  ring

end CleanPeaches.Pulse
