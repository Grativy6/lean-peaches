import Motion

/-! Integrate the speed and the squared velocity gradient independently.
z = 2r²/s. These integrals use the usual polar area element 2πr dr. -/
noncomputable section
namespace RingLab
open Real Filter MeasureTheory Set
open scoped Topology
variable {s C a ν t : ℝ}

def z (s r : ℝ) := 2*r^2/s
def outside (C s r : ℝ) := energy C s * (1+z s r) * exp (-(z s r))
def gradOutside (C s r : ℝ) := gradMass C s * (1+(z s r)^2/2) * exp (-(z s r))
def gradSq (C s q : ℝ) :=
  (ω C s q)^2 * (1+(1-2*q/s)^2)
def gradCart (C s x y : ℝ) :=
  (dx (u C s) x y)^2 + (dy (u C s) x y)^2 +
  (dx (v C s) x y)^2 + (dy (v C s) x y)^2

theorem cartesian (C s x y : ℝ) : gradCart C s x y = gradSq C s (x^2+y^2) := by
  rw [gradCart,ux,uy,vx,vy,gradSq]
  ring

theorem z_r (s r : ℝ) : HasDerivAt (z s) (4*r/s) r := by
  have h := (((hasDerivAt_id' r).fun_pow 2).const_mul 2).div_const s
  norm_num at h
  convert h using 1 <;> first | rfl | ring

theorem z_late (hs : 0<s) : Tendsto (z s) atTop atTop := by
  have h := (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0) (α:=ℝ)).const_mul_atTop
    (show 0< (2:ℝ) by norm_num)
  refine (h.atTop_mul_const (inv_pos.mpr hs)).congr' (Eventually.of_forall ?_)
  intro x
  exact (div_eq_mul_inv _ _).symm

theorem tail_zero (C : ℝ) (hs : 0<s) : Tendsto (outside C s) atTop (𝓝 0) := by
  have h0 := Real.tendsto_exp_neg_atTop_nhds_zero.comp (z_late hs)
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (z_late hs)
  have t := (h0.add h1).const_mul (energy C s)
  rw [zero_add,mul_zero] at t
  refine t.congr' (Eventually.of_forall ?_)
  intro r
  simp only [Function.comp_apply,outside,pow_one]
  ring

theorem grad_zero (C : ℝ) (hs : 0<s) : Tendsto (gradOutside C s) atTop (𝓝 0) := by
  have h0 := Real.tendsto_exp_neg_atTop_nhds_zero.comp (z_late hs)
  have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp (z_late hs)
  have t := (h0.add (h2.div_const 2)).const_mul (gradMass C s)
  rw [zero_div,zero_add,mul_zero] at t
  refine t.congr' (Eventually.of_forall ?_)
  intro r
  simp only [Function.comp_apply,gradOutside]
  ring

theorem tail_r (C r : ℝ) (hs : 0<s) : HasDerivAt (fun x => -outside C s x)
    (π*r*speedSq C s (r^2)) r := by
  have h := z_r s r
  have d := ((((h.const_add 1).const_mul (energy C s)).fun_mul h.fun_neg.exp)).fun_neg
  rw [speedSq,square]
  convert d using 1 <;> first | rfl | (unfold energy z; field_simp; ring)

theorem grad_r (C r : ℝ) (hs : 0<s) : HasDerivAt (fun x => -gradOutside C s x)
    (2*π*r*gradSq C s (r^2)) r := by
  have h := z_r s r
  have d := (((((h.fun_pow 2).div_const 2).const_add 1).const_mul (gradMass C s)).fun_mul
    h.fun_neg.exp).fun_neg
  rw [gradSq,square]
  convert d using 1 <;> first | rfl | (unfold gradMass z; norm_num; field_simp; ring)

theorem outside_integral (C : ℝ) (hs : 0<s) {R : ℝ} (hr : 0≤R) :
    (∫ r in Ioi R, π*r*speedSq C s (r^2)) = outside C s R := by
  have pos (r : ℝ) (h : r ∈ Ioi R) : 0 ≤ π*r*speedSq C s (r^2) := by
    have := hr.trans (le_of_lt h)
    unfold speedSq
    positivity
  simpa using integral_Ioi_of_hasDerivAt_of_nonneg
    (tail_r C R hs).continuousAt.continuousWithinAt (fun r _ => tail_r C r hs)
    pos (tail_zero C hs).neg

theorem gradient_integral (C : ℝ) (hs : 0<s) :
    (∫ r in Ioi (0:ℝ), 2*π*r*gradSq C s (r^2)) = gradMass C s := by
  have pos (r : ℝ) (h : r ∈ Ioi (0:ℝ)) : 0 ≤ 2*π*r*gradSq C s (r^2) := by
    change 0<r at h
    unfold gradSq
    positivity
  simpa [gradOutside,z] using integral_Ioi_of_hasDerivAt_of_nonneg
    (grad_r C 0 hs).continuousAt.continuousWithinAt (fun r _ => grad_r C r hs)
    pos (grad_zero C hs).neg

theorem kinetic (C : ℝ) (hs : 0<s) :
    (∫ r in Ioi (0:ℝ), π*r*speedSq C s (r^2)) = energy C s := by
  rw [outside_integral C hs le_rfl]
  simp [outside,z]

theorem decay (C : ℝ) (hs : 0<width a ν t) :
    HasDerivAt (fun x => energy C (width a ν x)) (-ν*gradMass C (width a ν t)) t := by
  have h := (hasDerivAt_const t (π*C^2)).fun_div (((width' a ν t).fun_pow 2).const_mul 8)
    (by positivity)
  convert h using 1 <;> first | rfl | (unfold gradMass; norm_num; field_simp; ring)

end RingLab
