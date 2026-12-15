import Forget

/-! A positive integrating factor turns the signed test into a strictly
increasing function on the only interval where it can vanish. -/
noncomputable section
namespace RingLab.Leak
open Real Set MeasureTheory
open scoped Topology
variable {k l w x : ℝ}

theorem integral_deriv (k : ℝ) (hx : 0<x) (hw : x≤w) :
    HasDerivAt (fun t => ∫ y in t..w, f k y) (-f k x) x :=
  intervalIntegral.integral_hasDerivAt_left (f_int k hx hw)
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi
      (fun y hy => f_cont k (show 0<y from hy)) x hx) (f_cont k hx)

theorem positive_mass (k : ℝ) (hx : 0<x) (hw : x<w) :
    0 < ∫ y in x..w, f k y := by
  apply intervalIntegral.integral_pos hw
  · exact fun y hy => (f_cont k (hx.trans_le hy.1)).continuousWithinAt
  · exact fun y hy => (f_pos k (hx.trans hy.1)).le
  exact ⟨x,⟨le_rfl,hw.le⟩, f_pos k hx⟩

theorem test_deriv (k : ℝ) (hx : 0<x) (hw : x≤w) :
    HasDerivAt (test k w)
      ((9-2*x)*x*f k x+(2*x-4)*(∫ y in x..w, f k y)) x := by
  have h := hasDerivAt_id' x
  have d1 := (h.fun_mul (h.const_sub 4)).const_add k
  have e := (source_deriv k hx).fun_sub (d1.fun_mul (integral_deriv k hx hw))
  convert e using 1 <;> first | rfl | ring

/-- The charge ODE in x rather than elapsed time. -/
theorem charge_deriv (k : ℝ) (hx : 0<x) (hw : x≤w) :
    HasDerivAt (charge k w)
      ((k*charge k w x-x^5*exp (-x))/x^2) x := by
  have h := hasDerivAt_id' x
  have e := (((hasDerivAt_const x (-k)).fun_div h hx.ne').exp).fun_mul (integral_deriv k hx hw)
  have eq : exp (-k/x) * f k x = x^3 * exp (-x) := by
    rw [f,mul_left_comm,←exp_add,show -k/x+(-x+k/x)= -x by ring]
  convert e using 1 <;> try rfl
  norm_num
  unfold charge
  field_simp
  rw [neg_div] at eq
  linear_combination x^2 * eq

theorem score_deriv (k : ℝ) (hx : 0<x) (hw : x≤w) :
    HasDerivAt (score k w) (-(exp (-k/x)*x^2*exp (-x))*test k w x) x := by
  have h := hasDerivAt_id' x
  have e := (charge_deriv k hx hw).fun_mul ((h.fun_pow 4).fun_mul h.fun_neg.exp)
  have eq : exp (-k/x) * f k x = x^3 * exp (-x) := by
    rw [f,mul_left_comm,←exp_add,show -k/x+(-x+k/x)= -x by ring]
  convert e using 1 <;> try rfl
  norm_num
  unfold test charge d
  field_simp
  rw [neg_div] at eq
  linear_combination -(x^2) * eq

def rising (k w x : ℝ) := test k w x * exp (2*x) / x^9

theorem increasing_deriv (k : ℝ) (hx : 0<x) (hw : x≤w) :
    HasDerivAt (rising k w)
      (exp (2*x)/x^10*((9-2*x)*k+x*(2*(x-15/4)^2+31/8))*(∫ y in x..w, f k y)) x := by
  have h := hasDerivAt_id' x
  have e := ((test_deriv k hx hw).fun_mul (h.const_mul 2).exp).fun_div (h.fun_pow 9)
    (by simpa using (pow_pos hx 9).ne')
  convert e using 1 <;> try rfl
  norm_num
  unfold test d
  field_simp
  ring

theorem increasing (hk : 0≤k) (w : ℝ) :
    StrictMonoOn (rising k w) (Ioc 0 (min w (9/2))) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc ..) ?_ ?_
  · exact fun x hx => (increasing_deriv k hx.1
      (hx.2.trans (min_le_left ..))).continuousAt.continuousWithinAt
  rw [interior_Ioc]
  intro x hx
  obtain ⟨hp,hr⟩ := mem_Ioo.mp hx
  obtain ⟨hw,h9⟩ := lt_min_iff.mp hr
  rw [(increasing_deriv k hp hw.le).deriv]
  have gap : 0 < 9-2*x := by linarith
  have mass := positive_mass k hp hw
  positivity

end RingLab.Leak
