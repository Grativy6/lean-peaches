import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An error estimate for squared losses under a contraction, and the
strict terminal comparisons in the three-contributor argument.
The hypotheses on the particular path operators are supplied on paper. -/
noncomputable section
namespace RingLab.ThreeNames
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {R score : ℝ}

def loss (T : E →ₗ[ℝ] E) (x : E) := ‖x‖^2 - ‖T x‖^2

theorem split (T : E →ₗ[ℝ] E) (x w : E) (d e : ℝ) :
    loss T (d • x - (d-e) • w) =
      d*e*loss T x - e*(d-e)*loss T w + d*(d-e)*loss T (x-w) := by
  simp only [loss,map_sub,map_smul,norm_sub_sq_real,real_inner_smul_left,
    real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

theorem loss_near (T : E →ₗ[ℝ] E) (contract : ∀ y, ‖T y‖ ≤ ‖y‖)
    {x w : E} {d e : ℝ} (positive : 0 < e) (gap : e < d)
    (close : ‖x-w‖ ≤ e) (drop : d^2 ≤ loss T w) :
    (d-e)^2 ≤ loss T x := by
  have hd := positive.trans gap
  have enough (y : E) : 0 ≤ loss T y :=
    sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (contract y) 2)
  have noise : loss T (x-w) ≤ e^2 :=
    (sub_le_self _ (sq_nonneg _)).trans (pow_le_pow_left₀ (norm_nonneg _) close 2)
  have h := enough (d • x - (d-e) • w)
  rw [split] at h
  apply le_of_mul_le_mul_left _ (mul_pos hd positive)
  linarith only [h,mul_le_mul_of_nonneg_left noise (mul_pos hd (sub_pos.mpr gap)).le,
    mul_le_mul_of_nonneg_left drop (mul_pos positive (sub_pos.mpr gap)).le]

theorem early (cut : score^2 ≤ 0.1135 * 0.116102) : score < 0.11494 := by
  by_contra! bad
  nlinarith

theorem triple (root : 4.03960177 ≤ R)
    (cut : score^2 * R^4 ≤ 0.116102^2 * 65 * 4) : score < 0.11494 := by
  by_contra! bad
  have rr := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4.03960177) root 4
  have ss := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.11494) bad 2
  linarith only [cut,mul_le_mul ss rr (by norm_num) (sq_nonneg _)]

theorem short_step (T : E →ₗ[ℝ] E) (contract : ∀ y, ‖T y‖ ≤ ‖y‖)
    {x w : E} (root : 4.03960177 ≤ R) (budget : ‖x‖^2 ≤ 0.116102)
    (large : 0.113828 ≤ ‖w‖^2) (close : ‖x-w‖ ≤ 0.003)
    (drop : 0.014 * ‖w‖^2 ≤ loss T w)
    (cut : score^2 * R ≤ 0.116102 * 4 * ‖T x‖^2) : score < 0.11494 := by
  have priced : (0.0399:ℝ)^2 ≤ loss T w := by linarith only [large,drop]
  have paid := loss_near T contract (by norm_num) (by norm_num) close priced
  unfold loss at paid
  by_contra! bad
  have ss := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.11494) bad 2
  linarith only [paid,budget,cut,mul_le_mul ss root (by norm_num) (sq_nonneg _)]

theorem mixed_lower {a b err : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (first : 0.113828 ≤ a^2) (second : 0.116093 ≤ b^2)
    (eps : -0.003^2 ≤ err) : 0.11494 < a*b+err := by
  have h : 0.113828 * 0.116093 ≤ (a*b)^2 := by
    rw [mul_pow]
    exact mul_le_mul first second (by norm_num) (sq_nonneg _)
  have enough : (0.11494:ℝ)+0.003^2 < a*b := by
    by_contra! bad
    linarith only [h,pow_le_pow_left₀ (mul_nonneg ha hb) bad 2]
  linarith only [eps,enough]

#print axioms split
#print axioms loss_near
#print axioms early
#print axioms triple
#print axioms short_step
#print axioms mixed_lower
end RingLab.ThreeNames
