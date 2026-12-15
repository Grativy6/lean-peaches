import Budget

/-! Follow a family of positive widths towards zero. All values at a = 0
are excluded from the starting states. No maximizer is selected at zero. -/
noncomputable section
namespace RingLab
open Real Filter Set
open scoped Topology
variable {C k a ν t τ : ℝ}

theorem fixed_strength (hc : C≠0) :
    Tendsto (fun a => energy C a) (𝓝[>] 0) atTop := by
  have top : Tendsto (fun x : ℝ => x^2) atTop atTop := tendsto_pow_atTop (by decide)
  have h := (top.comp tendsto_inv_nhdsGT_zero).const_mul_atTop
    (show 0<π*C^2/8 by positivity)
  refine h.congr' (Eventually.of_forall ?_)
  intro x
  simp only [Function.comp_apply,energy,inv_pow]
  ring

theorem at_start (k : ℝ) (ha : 0<a) : energy (k*a) a = π*k^2/8 := by
  unfold energy;field_simp

theorem late (k : ℝ) (hv : 0<ν) (ht : 0<t) :
    Tendsto (fun a => energy (k*a) (width a ν t)) (𝓝[>] 0) (𝓝 0) := by
  have h : ContinuousAt (fun a => energy (k*a) (width a ν t)) 0 := by
    unfold energy width
    fun_prop (disch := positivity)
  simpa [energy] using h.continuousWithinAt (s := Ioi 0) |>.tendsto

theorem peak_fades (k : ℝ) (hv : 0<ν) (ht : 0<t) :
    Tendsto (fun a => peakSq (k*a) (width a ν t)) (𝓝[>] 0) (𝓝 0) := by
  have h : ContinuousAt (fun a => peakSq (k*a) (width a ν t)) 0 := by
    unfold peakSq width
    fun_prop (disch := positivity)
  simpa [peakSq] using h.continuousWithinAt (s := Ioi 0) |>.tendsto

theorem radius_limit (ν t : ℝ) :
    Tendsto (fun a => width a ν t/2) (𝓝[>] 0) (𝓝 (2*ν*t)) := by
  have h : ContinuousAt (fun a => width a ν t/2) 0 := by unfold width; fun_prop
  rw [show 2*ν*t=width 0 ν t/2 by unfold width;ring]
  exact h.continuousWithinAt.tendsto

theorem flat (s q : ℝ) : speedSq 0 s q = 0 := by simp [speedSq,ω]

theorem fast_clock (k τ : ℝ) (ha : 0<a) (hv : 0<ν) :
    width a ν (τ*a/ν)=a*(1+4*τ) ∧
    energy (k*a) (width a ν (τ*a/ν))=(π*k^2/8)/(1+4*τ)^2 := by
  have h : width a ν (τ*a/ν)=a*(1+4*τ) := by unfold width;field_simp
  refine ⟨h,?_⟩
  rw [h,energy,mul_pow,mul_pow a]
  by_cases z : 1+4*τ=0
  · simp [z]
  field_simp

/-- At a fixed positive observation radius almost all the initial
energy starts inside it as a tends to zero. -/
theorem initial_tail (k : ℝ) {r : ℝ} (hr : 0<r) :
    Tendsto (fun a => outside (k*a) a r) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun a => z a r) (𝓝[>] 0) atTop := by
    have j := tendsto_inv_nhdsGT_zero.const_mul_atTop (show 0<2*r^2 by positivity)
    simpa only [z,div_eq_mul_inv] using j
  have j := ((tendsto_exp_neg_atTop_nhds_zero.comp h).add
    ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h)).const_mul (π*k^2/8)
  rw [zero_add,mul_zero] at j
  apply j.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  change 0 < x at hx
  simp only [Function.comp_apply,outside,pow_one,at_start k hx]
  ring

end RingLab
