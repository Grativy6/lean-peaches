import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Conditional steps for the pressure/energy width estimate. The heat,
frequency and contour estimates supplying the bounds are separate. -/
noncomputable section
namespace RingLab.WidthCost
open scoped InnerProductSpace
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Keep the first component of the defect in the sharp weighted bound. -/
theorem residual {x u : E} {y v : H} {w D p : ℝ} (hw : 0<w) (hd : 0<D)
    (hp : 0<p) (pay : ‖u‖^2+w*‖v‖^2 ≤ D)
    (meet : p ≤ ⟪x,u⟫_ℝ+⟪y,v⟫_ℝ) :
    ‖x-(p/D) • u‖^2 ≤ ‖x‖^2+‖y‖^2/w-p^2/D := by
  have extra : 0 ≤ ‖y‖^2/w - 2*(p/D)*⟪y,v⟫_ℝ + w*(p/D)^2*‖v‖^2 := by
    have h := div_nonneg (sq_nonneg ‖y-(w*p/D) • v‖) hw.le
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at h
    field_simp at h ⊢
    nlinarith only [h]
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  have eq : (p/D)^2*D = p^2/D := by field_simp
  have eq' : (p/D)*p = p^2/D := by field_simp
  linarith only [mul_le_mul_of_nonneg_left meet (div_pos hp hd).le,
    mul_le_mul_of_nonneg_left pay (sq_nonneg (p/D)),extra,eq,eq']

theorem test {x u z : E} {e c : ℝ} (cost : ‖x-u‖*‖z‖ ≤ e)
    (value : c ≤ ⟪x,z⟫_ℝ) :
    c-e ≤ ⟪u,z⟫_ℝ := by
  have h := (real_inner_le_norm (x-u) z).trans cost
  rw [inner_sub_left] at h
  linarith only [value,h]

theorem tone_excludes {a b : ℝ} (hit : (87:ℝ)/100000 ≤ a)
    (close : a-b ≤ (772:ℝ)/1000000)
    (small : b ≤ (1:ℝ)/1000000) : False := by
  linarith only [hit,close,small]

/-- On the coefficient circle the loss in the exponential beats the
increase of the inverse squared denominator. -/
theorem circle {x d t : ℝ} (hx : 1 ≤ x) (hd : 1 ≤ d) :
    x * Real.exp (t - d*(x-1)) ≤ Real.exp t := by
  have a : x ≤ Real.exp (d*(x-1)) := by
    apply le_trans _ (Real.add_one_le_exp _)
    nlinarith only [hx,hd]
  apply le_trans (mul_le_mul_of_nonneg_right a (Real.exp_pos _).le)
  rw [← Real.exp_add]
  exact (congrArg Real.exp (by ring : d*(x-1)+(t-d*(x-1)) = t)).le

/-- A linear response bounded on both heat slices gives a sharp restriction
at every positive dual weight. -/
theorem frontier {x y l c : ℝ} (hx : 0<x) (hc : 0<c)
    (certain : 1 ≤ (y/x+l*x)*c) : x/c-l*x^2 ≤ y := by
  have z := mul_le_mul_of_nonneg_left certain hx.le
  field_simp at z ⊢
  nlinarith only [z]

theorem truncated {x y h c gamma : ℝ} (hx : 0<x) (hy : y=(h*x)^2)
    (hc : 0<c) (hh : 0<h) (bound : 2*h*c ≤ gamma)
    (certain : 1 ≤ (y/x+h^2*x)*c) : 1/gamma^2 ≤ y := by
  have gp : 0<gamma := lt_of_lt_of_le (by positivity) bound
  have m : 1 ≤ h*x*gamma := by
    have exact_cost : (y/x+h^2*x)*c=h*x*(2*h*c) := by rw [hy]; field_simp; ring
    rw [exact_cost] at certain
    exact certain.trans (mul_le_mul_of_nonneg_left bound (by positivity))
  rw [div_le_iff₀ (by positivity : 0<gamma^2), hy, ← mul_pow]
  nlinarith only [m]

#print axioms residual
#print axioms test
#print axioms tone_excludes
#print axioms circle
#print axioms frontier
#print axioms truncated
end RingLab.WidthCost
