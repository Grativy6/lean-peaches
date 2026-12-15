import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-! Parts of the contour estimate and the disjoint pressure budget.
The analytic inputs are listed in contour.md and README.md. -/
noncomputable section
namespace RingLab.WidthGap
open scoped RealInnerProductSpace

/-- One rational factor of the orthogonal family. The second argument w
stands for the complex conjugate of the other evaluation point. -/
theorem step {z w a : ℂ} (h : z+a ≠ 0) (k : w+a ≠ 0) :
    1 - ((z-a)/(z+a))*((w-a)/(w+a)) = (z+w)*(2*a/((z+a)*(w+a))) := by
  field_simp
  ring

/-- The exact maximum used to bound the product on the upper ray. -/
theorem ray {x a B R : ℝ} (hx : 0 ≤ x) (hR : 0 < R) (hB : 0 < B)
    (eq : R^2 = x^2+B^2) :
    ((a+x)^2+B^2)/((a-x)^2+B^2) ≤ ((R+x)/B)^2 := by
  have id : ((R+x)^2*((a-x)^2+B^2))-B^2*((a+x)^2+B^2) =
      2*x*(R+x)*(a-R)^2 := by
    linear_combination ((a-x)^2+B^2+2*x*(2*a-R-x)) * eq
  rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  have pos : 0 ≤ 2*x*(R+x)*(a-R)^2 := by positivity
  linarith only [pos,id]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem contour {core rays : E} (vertical : ‖core‖^2 ≤ 1496.057)
    (mixed : 2*⟪core,rays⟫ ≤ 33.714) (horizontal : ‖rays‖^2 ≤ 2.468) :
    ‖core+rays‖^2 < 1532.24 := by
  rw [norm_add_sq_real]
  linarith

/-- Use the near and far pressure increments once each. -/
theorem split {a b x y : ℝ} (a2 : a^2 ≤ 0.17) (b2 : b^2 ≤ 1532.24*1.00001)
    (budget : x^2+y^2 ≤ 21.747*0.000030) :
    a*x + b*y + 1/10^12 < 0.9999 := by
  have h : (a*x+b*y)^2 ≤ (a^2+b^2)*(x^2+y^2) := by
    nlinarith only [sq_nonneg (a*y-b*x)]
  have h1 := mul_le_mul (add_le_add a2 b2) budget
    (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)
  by_contra! bad
  have l : 0.9998999 ≤ a*x+b*y := by linarith only [bad]
  linarith only [h,h1,pow_le_pow_left₀ (by norm_num) l 2]

theorem inside {a b c : ℝ} (tail : b ≤ 1/10^12)
    (joint : |1-a| + |b-c| < 0.9999) (ref : 0 ≤ b) : |c| < a := by
  have d := abs_le.mp (le_refl |b-c|)
  have u := (abs_le.mp (le_refl |1-a|)).2
  rw [abs_lt]
  constructor <;> linarith only [joint,ref,tail,d.1,d.2,u]

/-- The limiting inequality for a remote exponential sum. -/
theorem break_limit {e value : ℝ} (he : 2.7182818 ≤ e) (hv : 1532.818 ≤ value) :
    0.99999 < (0.99999000001:ℝ) ∧
    (0.99999000001:ℝ)^2 + 0.0000299998 < 1.00001 ∧
    (0.99999000001:ℝ)^2 < 8*e*0.0000299998*value := by
  have h := mul_le_mul he hv (by norm_num) (by linarith)
  refine ⟨by norm_num, by norm_num, ?_⟩
  linarith only [h]

#print axioms step
#print axioms ray
#print axioms contour
#print axioms split
#print axioms inside
#print axioms break_limit
end RingLab.WidthGap
