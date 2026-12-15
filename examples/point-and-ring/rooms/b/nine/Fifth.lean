import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A response to the Porch's nine-mark proposal. The first six
arguments are k*pi/3. The three additions are pi/6+2*k*pi/3. -/
noncomputable section
namespace RingLab.NineMarks
open Real

def residual (a b t : ℝ) :=
  2*sin (3*t)*(a*(cos t-sin (2*t)) + b*(cos (2*t)-sin t))

/-- A pure fifth wave minus its degree-four reconstruction. -/
theorem expansion (a b t : ℝ) :
    residual a b t =
      a*cos (5*t)+b*sin (5*t) -
       (a*(cos t-sin (2*t)-sin (4*t)) + b*(cos (2*t)-cos (4*t)-sin t)) := by
  have a1 := sin_add_sin (4*t) (2*t)
  have b1 := cos_sub_cos (5*t) t
  have a2 := sin_add_sin (5*t) t
  have b2 := cos_sub_cos (4*t) (2*t)
  rw [show (4*t+2*t)/2=3*t by ring,show (4*t-2*t)/2=t by ring] at a1 b2
  rw [show (5*t+t)/2=3*t by ring,show (5*t-t)/2=2*t by ring] at b1 a2
  unfold residual
  linear_combination -a*a1 - a*b1 - b*a2 - b*b2

theorem old (a b : ℝ) (k : ℕ) : residual a b (k*π/3)=0 := by
  rw [residual,show 3*(k*π/3)=k*π by ring,sin_nat_mul_pi]
  ring

theorem identity (t : ℝ) :
    (cos t-sin (2*t))^2+(cos (2*t)-sin t)^2=2-2*sin (3*t) := by
  rw [show 3*t=2*t+t by ring,sin_add]
  linear_combination cos_sq_add_sin_sq t + cos_sq_add_sin_sq (2*t)

theorem added (a b : ℝ) (k : ℕ) : residual a b (π/6+k*(2*π/3))=0 := by
  let t := π/6+k*(2*π/3)
  have angle : 3*t=π/2+k*(2*π) := by unfold t;ring
  have live : sin (3*t)=1 := by rw [angle,sin_add_nat_mul_two_pi,sin_pi_div_two]
  have zero := identity t
  rw [live] at zero
  have f : cos t-sin (2*t)=0 := by nlinarith [sq_nonneg (cos (2*t)-sin t)]
  have g : cos (2*t)-sin t=0 := by nlinarith [sq_nonneg (cos t-sin (2*t))]
  change residual a b t=0
  rw [residual,f,g]
  ring

theorem ceiling {a b A : ℝ} (size : a^2+b^2≤A^2) (pos : 0≤A) (t : ℝ) :
    |residual a b t| ≤ 4*A := by
  let u := cos t-sin (2*t)
  let v := cos (2*t)-sin t
  have l : u^2+v^2 ≤ 4 := by
    unfold u v
    rw [identity]
    linarith [neg_one_le_sin (3*t)]
  have h : (a*u + b*v)^2 ≤ (2*A)^2 := calc
    _ ≤ (a^2+b^2)*(u^2+v^2) := by nlinarith [sq_nonneg (a*v-b*u)]
    _ ≤ A^2*4 := mul_le_mul size l (by positivity) (by positivity)
    _ = _ := by ring
  have q : |a*u+b*v| ≤ 2*A := by
    rw [←sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs]
    exact h
  rw [residual,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (mul_le_mul (mul_le_of_le_one_right (by norm_num) (abs_sin_le_one _))
    q (abs_nonneg _) (by norm_num)).trans_eq (by ring)

theorem hidden_at_three (a b : ℝ) : residual a b (π/2)=4*b := by
  rw [residual,show 3*(π/2)=π/2+π by ring,show 2*(π/2)=π by ring,
    sin_add_pi,sin_pi_div_two,cos_pi_div_two,sin_pi,cos_pi]
  ring

#print axioms expansion
#print axioms old
#print axioms added
#print axioms ceiling
#print axioms hidden_at_three

end RingLab.NineMarks
