import TiltPrice
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Charge a single reference reading against the same energy supply
as the sign test. A reference bought with energy R leaves an angular
uncertainty bounded by σ/√R in radians. Timing and coupling are separate. -/
noncomputable section
namespace RingLab.Reference
open Real Set RingLab.Frame
variable {V W d d₀ h σ B x y : ℝ}

def side (V W d : ℝ) := V*sin (4*d)+W*cos (4*d)
def fee (σ d : ℝ) := σ^2/d^2
def bill (V W h σ d : ℝ) := fee σ d + 16*h^2 / (margin V W d)^2
def balance (V W h σ d : ℝ) :=
  64*h^2*d^3*side V W d - σ^2*(margin V W d)^3

theorem margin_deriv (V W d : ℝ) : HasDerivAt (margin V W) (-4*side V W d) d := by
  have t := (hasDerivAt_id' d).const_mul 4
  convert (t.cos.const_mul V).fun_sub (t.sin.const_mul W) using 1 <;>
    first | rfl | (unfold side; ring)

theorem side_deriv (V W d : ℝ) : HasDerivAt (side V W) (4*margin V W d) d := by
  have t := (hasDerivAt_id' d).const_mul 4
  convert (t.sin.const_mul V).fun_add (t.cos.const_mul W) using 1 <;>
    first | rfl | (unfold margin;ring)

theorem fall (hv : 0<V) (hw : 0≤W) : StrictAntiOn (margin V W) (Icc 0 (π/8)) := by
  intro a ha b hb h
  have c := cos_lt_cos_of_nonneg_of_le_pi_div_two (by linarith [ha.1] : 0≤4*a)
    (by linarith [hb.2] : 4*b ≤ π/2) (by linarith)
  have s := sin_le_sin_of_le_of_le_pi_div_two (by linarith [ha.1,pi_pos] : -(π/2)≤4*a)
    (by linarith [hb.2] : 4*b ≤ π/2) (by linarith)
  unfold margin
  linarith [mul_lt_mul_of_pos_left c hv, mul_le_mul_of_nonneg_left s hw]

theorem live (hv : 0<V) (hw : 0≤W) (hd : 0<d) (hi : d≤π/8) :
    0<side V W d := by
  have s := sin_pos_of_pos_of_lt_pi (by linarith : 0<4*d) (by linarith)
  have c := cos_nonneg_of_mem_Icc (show 4*d ∈ Icc (-(π/2)) (π/2) from
    ⟨by linarith, by linarith⟩)
  exact add_pos_of_pos_of_nonneg (mul_pos hv s) (mul_nonneg hw c)

theorem end_margin (V W : ℝ) : margin V W (π/8) = -W := by
  rw [margin,show 4*(π/8)=π/2 by ring,cos_pi_div_two,sin_pi_div_two];ring

theorem cutoff (hv : 0<V) (hw : 0≤W) :
    ∃ z ∈ Ioc 0 (π/8), margin V W z = 0 := by
  have c : ContinuousOn (margin V W) (Icc 0 (π/8)) :=
    fun t _ => (margin_deriv V W t).continuousAt.continuousWithinAt
  have early : 0<margin V W 0 := by simpa [margin] using hv
  obtain ⟨z,⟨p,q⟩,e⟩ := intermediate_value_Icc' (by positivity) c
    (show (0:ℝ) ∈ Icc _ _ from ⟨by rw [end_margin];linarith,early.le⟩)
  exact ⟨z,⟨lt_of_le_of_ne p (by rintro rfl;linarith),q⟩,e⟩

theorem balance_deriv (V W h σ d : ℝ) :
    HasDerivAt (balance V W h σ)
      (192*h^2*d^2*side V W d + 256*h^2*d^3*margin V W d +
        12*σ^2*(margin V W d)^2*side V W d) d := by
  have t := hasDerivAt_id' d
  have e := (((t.fun_pow 3).const_mul (64*h^2)).fun_mul (side_deriv V W d)).fun_sub
    (((margin_deriv V W d).fun_pow 3).const_mul (σ^2))
  convert e using 1 <;> first | rfl | ring

theorem bill_deriv (h σ : ℝ) (p : 0<d) (q : 0<margin V W d) :
    HasDerivAt (bill V W h σ) (2*balance V W h σ d/(d^3*(margin V W d)^3)) d := by
  have a := (hasDerivAt_const d (σ^2)).fun_div ((hasDerivAt_id' d).fun_pow 2) (by
    simpa using (pow_pos p 2).ne')
  have b := (hasDerivAt_const d (16*h^2)).fun_div ((margin_deriv V W d).fun_pow 2)
    (pow_pos q 2).ne'
  convert a.fun_add b using 1 <;> first | rfl | (unfold balance;norm_num;field_simp;ring)

end RingLab.Reference
