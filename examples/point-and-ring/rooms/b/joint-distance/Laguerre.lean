import Mathlib.Tactic

/-! The bound on a Laguerre expansion uses the recurrence where the
two adjacent polynomial values stay controlled by the partial sum. -/
noncomputable section
namespace RingLab.Joint

def price (j x u v : ℝ) : ℝ := j^2*(u-v)^2+x*j*u*v

theorem step {j x u v w : ℝ} (recurrence : (j+1)*w = (2*j+1-x)*u-j*v) :
    price (j+1) x w u = price j x u v + x*u^2 := by
  unfold price
  linear_combination ((j+1)*w-u-j*v) * recurrence

theorem coercive (j x u v : ℝ) :
    x*(j-x/4)*u^2 ≤ price j x u v := by
  have a := sq_nonneg (j*(u-v)-x*u/2)
  unfold price
  linarith only [a]

theorem no_growth {j x u v w : ℝ}
    (hj : 1 ≤ j) (hx : 0 ≤ x)
    (rate : x*(2*j+1) ≤ 4*j*(j+1))
    (recurrence : (j+1)*w = (2*j+1-x)*u-j*v) :
    j^2 * price (j+1) x w u ≤ (j+1)^2 * price j x u v := by
  rw [step recurrence]
  have m := mul_le_mul_of_nonneg_left (coercive j x u v)
    (by linarith : 0 ≤ 2*j+1)
  have b := mul_le_mul_of_nonneg_right rate (mul_nonneg hx (sq_nonneg u))
  linarith only [m,b]

/-- The inner and exterior gaps survive both the projection and a further
small perturbation. d is the displacement from the intended rival. -/
theorem retained {d : ℝ} (hd : 0.0004 ≤ d) :
    (5/10^10:ℝ) - 0.00003001*(0.0026^2+1/10^25) > 2/10^10 ∧
    0.99*0.000012*d-0.00003001*0.0026*100*d-
      2*0.00003001*(0.0026^2+1/10^25)-4/10^18 > 2/10^10 := by
  constructor
  · norm_num
  · linarith

#print axioms step
#print axioms coercive
#print axioms no_growth
#print axioms retained
end RingLab.Joint
