import clients.Horizontal
import Mathlib.Tactic

/-! Allow different rows at the two observations. A real signed perturbation
with total mass zero changes the envelope without changing the target. -/
noncomputable section
namespace CleanPeaches.SecondRow
open Horizontal

def odd (x t : ℝ) := x^t - x^(-t)
def even (x t : ℝ) := x^t + x^(-t)

theorem odd_nn {x t : ℝ} (big : 1 ≤ x) (nn : 0 ≤ t) : 0 ≤ odd x t :=
  sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le big (by linarith))

theorem even_ge {x : ℝ} (xp : 0 < x) (t : ℝ) : 2 ≤ even x t := by
  unfold even
  have p := Real.rpow_pos_of_pos xp t
  rw [Real.rpow_neg xp.le]
  apply le_of_mul_le_mul_left _ p
  rw [mul_add,mul_inv_cancel₀ p.ne']
  linarith only [sq_nonneg (x^t-1)]

theorem odd_scale {x t u : ℝ} (big : 1 ≤ x) (nn : 0 ≤ t) (le : t ≤ u) (up : 0 < u) :
    u * odd x t ≤ t * odd x u := by
  have xp := zero_lt_one.trans_le big
  have g := power_gap (div_nonneg nn up.le) ((div_le_one up).mpr le)
    (Real.rpow_pos_of_pos xp u)
  rw [← Real.rpow_mul xp.le,← Real.rpow_neg xp.le u,
    ← Real.rpow_mul xp.le, mul_neg, mul_div_cancel₀ _ up.ne'] at g
  change |odd x t| ≤ t/u * |odd x u| at g
  rw [abs_of_nonneg (odd_nn big nn),abs_of_nonneg (odd_nn big up.le),div_mul_eq_mul_div] at g
  exact (mul_comm ..).trans_le ((le_div_iff₀ up).mp g)

theorem slope {x r : ℝ} (big : 1 ≤ x) (lo : 0 ≤ r) (hi : r ≤ 1) :
    r * odd x 1 * even x r ≤ odd x r * even x 1 := by
  have xp := zero_lt_one.trans_le big
  have g := odd_scale big (sub_nonneg.mpr hi) (show 1-r ≤ 1+r by linarith)
    (by positivity)
  have a : odd x r * even x 1 = odd x (1+r) - odd x (1-r) := by
    unfold odd even
    rw [show -(1+r) = -1 + -r by ring,show -(1-r) = -1+r by ring,
      Real.rpow_add xp,Real.rpow_add xp,Real.rpow_add xp,Real.rpow_sub xp,
      div_eq_mul_inv,← Real.rpow_neg xp.le]
    ring
  have b : odd x 1 * even x r = odd x (1+r) + odd x (1-r) := by
    unfold odd even
    rw [show -(1+r) = -1 + -r by ring,show -(1-r) = -1+r by ring,
      Real.rpow_add xp,Real.rpow_add xp,Real.rpow_add xp,Real.rpow_sub xp,
      div_eq_mul_inv,← Real.rpow_neg xp.le]
    ring
  rw [a,mul_assoc,b]
  linarith only [g]

theorem estimate_pos {x r : ℝ} (big : 1 < x) (lo : 0 ≤ r) (hi : r ≤ 1) (p q : ℝ) :
    |p * odd x r + r*q * even x r| ≤
      r * (|p * odd x 1 + q * even x 1| + |q| * (even x 1 - 2)) := by
  have xp := zero_lt_one.trans big
  have dpos : 0 < odd x 1 := sub_pos.mpr
    (Real.rpow_lt_rpow_of_exponent_lt big (by norm_num))
  have oddR := odd_nn big.le lo
  have h := odd_scale big.le lo hi zero_lt_one
  rw [one_mul] at h
  let E := odd x r * even x 1 - r * odd x 1 * even x r
  have enn : 0 ≤ E := sub_nonneg.mpr (slope big.le lo hi)
  have eh : E ≤ r * odd x 1 * (even x 1 - 2) := by
    have large := (show (0:ℝ) ≤ 2 by norm_num).trans (even_ge xp 1)
    have m := mul_le_mul_of_nonneg_right h large
    have n := mul_le_mul_of_nonneg_left (even_ge xp r) (mul_nonneg lo dpos.le)
    unfold E
    linarith only [m,n]
  have identity : (p * odd x r + r*q * even x r) * odd x 1 =
      (p * odd x 1 + q * even x 1) * odd x r - q * E := by
    unfold E
    ring
  apply le_of_mul_le_mul_right _ dpos
  rw [← abs_of_pos dpos,← abs_mul,identity,abs_of_pos dpos]
  apply (abs_sub ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg oddR,abs_of_nonneg enn]
  linarith only [mul_le_mul_of_nonneg_left h (abs_nonneg (p * odd x 1 + q * even x 1)),
    mul_le_mul_of_nonneg_left eh (abs_nonneg q)]

theorem estimate {x r : ℝ} (xp : 0 < x) (lo : 0 ≤ r) (hi : r ≤ 1) (p q : ℝ) :
    |p * odd x r + r*q * even x r| ≤
      r * (|p * odd x 1 + q * even x 1| + |q| * (even x 1 - 2)) := by
  rcases lt_trichotomy x 1 with low|eq|big
  · have h := estimate_pos (one_lt_inv₀ xp |>.mpr low) lo hi (-p) q
    have flip (t : ℝ) : odd x⁻¹ t = -odd x t := by
      rw [odd,odd,Real.inv_rpow xp.le,Real.inv_rpow xp.le,Real.rpow_neg xp.le,inv_inv]
      ring
    have keep (t : ℝ) : even x⁻¹ t = even x t := by
      rw [even,even,Real.inv_rpow xp.le,Real.inv_rpow xp.le,Real.rpow_neg xp.le,inv_inv,add_comm]
    simpa only [flip,keep,neg_mul_neg] using h
  · subst x
    simp only [odd,even,Real.one_rpow,sub_self,mul_zero,zero_add]
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg lo]
    norm_num
    linarith only
  · exact estimate_pos big lo hi p q

end CleanPeaches.SecondRow
