import Budget

/-! Mechanical power transferred by the Newtonian stress through a fixed
circle. This uses 2ν times the symmetric part of the velocity gradient. -/
noncomputable section
namespace RingLab
open Real MeasureTheory Set Filter
open scoped Topology
variable {s r C ν a t : ℝ}

def shearSq (C s q : ℝ) := (2*q/s)^2 * (ω C s q)^2
def shearOut (C s r : ℝ) :=
  gradMass C s * (1 + z s r + (z s r)^2/2) * exp (-(z s r))
def power (C ν s r : ℝ) :=
  ν * gradMass C s * (z s r)^2 * exp (-(z s r))

theorem shear_density (C s x y : ℝ) :
    2*(dx (u C s) x y)^2 + 2*(dy (v C s) x y)^2 +
      (dy (u C s) x y + dx (v C s) x y)^2 = shearSq C s (x^2+y^2) := by
  rw [ux,uy,vx,vy,shearSq]
  ring

/-- Multiply the outward power per unit length by the circumference.
The radial normal contributes (x,y)/r. The radius cancels before this
calculation, so no division by r is needed at the origin. -/
theorem traction (C ν x y r : ℝ) (hs : 0<s) (point : x^2+y^2=r^2) :
    let U := u C s
    let V := v C s;
    -2*π*ν * (2*x*dx U x y*U x y +
      (x*V x y+y*U x y)*(dy U x y+dx V x y) + 2*y*dy V x y*V x y) =
      power C ν s r := by
  have rwPower : power C ν s r = 4*π*ν*(x^2+y^2)^2/s * (ω C s (x^2+y^2))^2 := by
    rw [point,square,power,gradMass,z]
    field_simp
    ring
  dsimp only
  rw [ux,vy,uy,vx,rwPower]
  unfold u v
  ring

theorem outward (hc : C≠0) (hv : 0<ν) (hs : 0<s) (hr : 0<r) :
    0<power C ν s r := by unfold power gradMass z; positivity

theorem shear_integral (C : ℝ) (hs : 0<s) (hr : 0≤r) :
    (∫ q in Ioi r, 2*π*q*shearSq C s (q^2)) = shearOut C s r := by
  have tend : Tendsto (shearOut C s) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (z_late hs)
    have h := (grad_zero C hs).add (h1.const_mul (gradMass C s))
    rw [mul_zero,add_zero] at h
    refine h.congr' (Eventually.of_forall ?_)
    intro b
    simp only [Function.comp_apply,shearOut,gradOutside,pow_one];ring
  have d (q : ℝ) : HasDerivAt (fun w => -shearOut C s w)
      (2*π*q*shearSq C s (q^2)) q := by
    have h := z_r s q
    have e := ((((h.const_add 1).fun_add ((h.fun_pow 2).div_const 2)).const_mul
      (gradMass C s)).fun_mul h.fun_neg.exp).fun_neg
    rw [shearSq,square]
    convert e using 1 <;> first | rfl | (unfold gradMass z; norm_num; field_simp; ring)
  have pos (q : ℝ) (h : q ∈ Ioi r) : 0 ≤ 2*π*q*shearSq C s (q^2) := by
    have := hr.trans (le_of_lt h)
    unfold shearSq
    positivity
  simpa using integral_Ioi_of_hasDerivAt_of_nonneg (d r).continuousAt.continuousWithinAt
    (fun q _ => d q) pos tend.neg

theorem balance (C r : ℝ) (hs : 0 < width a ν t) :
    HasDerivAt (fun b => outside C (width a ν b) r)
      (power C ν (width a ν t) r - ν*shearOut C (width a ν t) r) t := by
  have h := (hasDerivAt_const t (2*r^2)).fun_div (width' a ν t) hs.ne'
  have d := ((decay C hs).fun_mul (h.const_add 1)).fun_mul h.fun_neg.exp
  convert d using 1 <;> first | rfl |
    (unfold power shearOut z gradMass energy; norm_num; field_simp; ring)

theorem factor (C ν s r : ℝ) :
    power C ν s r - ν*shearOut C s r =
      ν * gradMass C s * exp (-(z s r)) / 2 *
      ((z s r)^2-2*z s r-2) := by
  unfold power shearOut;ring

/-- For the example a=2, ν=1/2 and the fixed circle of radius 2,
the exterior reaches its peak strictly before the speed crest arrives. -/
theorem sample_sign (hc : C≠0) (ht : 0≤t) :
    let d := deriv (fun b => outside C (width 2 (1/2) b) 2) t
    (0<d ↔ t<2*√3-3) ∧ (d=0 ↔ t=2*√3-3) ∧ (d<0 ↔ 2*√3-3<t) := by
  have hs : 0<width 2 (1/2) t := by unfold width;positivity
  let s := width 2 (1/2) t
  have poly : (z s 2)^2 - 2*z s 2 - 2 =
      (2*√3-3-t)*(8*(t+3+2*√3)/s^2) := by
    have e : s=2+2*t := by unfold s width;ring
    unfold z
    have nn : 0<s := hs
    field_simp
    rw [e]
    nlinarith [Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)]
  have p1 : 0 < (1/2)*gradMass C s*exp (-(z s 2))/2 := by
    have : 0<s := hs
    unfold gradMass
    positivity
  have p2 : 0 < 8*(t+3+2*√3)/s^2 := by have : 0<s := hs;positivity
  dsimp only
  rw [(balance C 2 hs).deriv, factor,poly]
  have rule (α β x y : ℝ) (ha : 0 < α) (hb : 0 < β) :
      (0<α*((x-y)*β) ↔ y<x) ∧ (α*((x-y)*β)=0 ↔ y=x) ∧
      (α*((x-y)*β)<0 ↔ x<y) := by
    constructor
    · rw [mul_pos_iff_of_pos_left ha,mul_pos_iff_of_pos_right hb,sub_pos]
    constructor
    · simp [ha.ne',hb.ne',sub_eq_zero,eq_comm]
    rw [←neg_pos,←mul_neg,←neg_mul,mul_pos_iff_of_pos_left ha,
      mul_pos_iff_of_pos_right hb,neg_sub,sub_pos]
  exact rule _ _ _ _ p1 p2

end RingLab
