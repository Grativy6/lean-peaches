import Transport

/-! A tracer has a fixed distance from the centre. Its angle depends on
the sign of the strength. The speed maximum can pass through the tracer. -/
noncomputable section
namespace RingLab
open Real Set
variable {a ν t q : ℝ}

def angle (C a ν q t : ℝ) :=
  C/(4*ν*q)*(exp (-q/width a ν t) - exp (-q/a))

theorem begins (C a ν q : ℝ) : angle C a ν q 0=0 := by simp [angle,width]

theorem turning (C : ℝ) (hs : 0<width a ν t) (hv : 0<ν) (hq : 0<q) :
    HasDerivAt (angle C a ν q) (ω C (width a ν t) q) t := by
  have h := ((((hasDerivAt_const t (-q)).fun_div (width' a ν t) hs.ne').exp).sub_const
    (exp (-q/a))).const_mul (C/(4*ν*q))
  convert h using 1 <;> first | rfl | (unfold ω; field_simp; ring)

theorem painted (C φ : ℝ) (hs : 0<width a ν t) (hv : 0<ν) {r : ℝ} (hr : 0<r) :
    let X := fun b => r*cos (φ+angle C a ν (r^2) b)
    let Y := fun b => r*sin (φ+angle C a ν (r^2) b)
    HasDerivAt X (u C (width a ν t) (X t) (Y t)) t ∧
    HasDerivAt Y (v C (width a ν t) (X t) (Y t)) t := by
  have h := (turning C hs hv (sq_pos_of_pos hr)).const_add φ
  have radius (z : ℝ) : (r*cos z)^2+(r*sin z)^2=r^2 := by
    rw [mul_pow,mul_pow,←mul_add,cos_sq_add_sin_sq,mul_one]
  dsimp only
  rw [u,v,radius]
  constructor
  · convert h.cos.const_mul r using 1 <;> first | rfl | ring
  · convert h.sin.const_mul r using 1 <;> first | rfl | ring

/-- In a microscope that follows both natural scales, the initial
crest's tracer turns through exactly the same angle for every a. -/
theorem same_angle (k : ℝ) (ha : 0<a) (hv : 0<ν) {τ : ℝ} (ht : 0≤τ) :
    angle (k*a) a ν (a/2) (τ*a/ν) =
    k/(2*ν)*(exp (-1/(2*(1+4*τ))) - exp (-1/2)) := by
  have e : width a ν (τ*a/ν)=a*(1+4*τ) := by unfold width;field_simp
  have hh : 0<1+4*τ := by positivity
  rw [angle,e,show -(a/2)/(a*(1+4*τ))= -1/(2*(1+4*τ)) by field_simp,
    show -(a/2)/a = -1/2 by field_simp]
  field_simp
  norm_num

theorem example_max {C : ℝ} (hc : C≠0) :
    let f := fun t => outside C (width 2 (1/2) t) 2
    let turn := 2*√3-3
    0 < turn ∧ turn < 3 ∧
    StrictMonoOn f (Icc 0 turn) ∧ StrictAntiOn f (Ici turn) := by
  have rt := Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  have rp := Real.sqrt_nonneg (3:ℝ)
  have pos : 0 < 2*√3-3 := by nlinarith
  have co (x : ℝ) (hx : 0≤x) := (balance C 2
    (positive (a:=2) (ν:=1/2) (by norm_num) (by norm_num) hx)).continuousAt
  refine ⟨pos,by nlinarith,strictMonoOn_of_deriv_pos (convex_Icc ..) ?_ ?_,
    strictAntiOn_of_deriv_neg (convex_Ici _) ?_ ?_⟩
  · exact fun x hx => (co x hx.1).continuousWithinAt
  · rw [interior_Icc]
    exact fun x hx => (sample_sign hc hx.1.le).1.mpr hx.2
  · exact fun x hx => (co x (pos.le.trans hx)).continuousWithinAt
  rw [interior_Ici]
  exact fun x hx => (sample_sign hc (pos.trans hx).le).2.2.mpr hx

end RingLab
