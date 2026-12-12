import clients.SecondRow
import clients.HorizontalDifference

/-! A real correction q has opposite signs in the two readings. Its
coefficient is multiplied by the separation r before the comparison. -/
noncomputable section
namespace CleanPeaches.SecondRow
open Horizontal PowerDifference

def num (a p q y : ℝ) :=
  |(a^2-y)*p + (a^2+y)*q| + (a^2+y-2*a*Real.sqrt y)*|q|

def feeTop (a p q k : ℝ) :=
  |(a^2-(k+1))*p+(a^2+(k+1))*q| + |p-q| +
    (a^2+k+2-2*a*Real.sqrt k)*|q|

def priceAt (a p q k : ℝ) := feeTop a p q k / (a*k*(k+1)*(k+2))

theorem simplify {a x : ℝ} (ap : 0 < a) (xp : 0 < x) (p q : ℝ) :
    |p * odd (a/Real.sqrt x) 1 + q * even (a/Real.sqrt x) 1| +
      |q| * (even (a/Real.sqrt x) 1 - 2) = num a p q x / (a*Real.sqrt x) := by
  have s := Real.sq_sqrt xp.le
  have lo : odd (a/Real.sqrt x) 1 = (a^2-x)/(a*Real.sqrt x) := by
    rw [odd,Real.rpow_neg_one,Real.rpow_one,inv_div]
    field_simp
    linarith only [s]
  have hi : even (a/Real.sqrt x) 1 = (a^2+x)/(a*Real.sqrt x) := by
    rw [even,Real.rpow_neg_one,Real.rpow_one,inv_div]
    field_simp
    linarith only [s]
  rw [lo,hi,← mul_div_assoc,← mul_div_assoc,← add_div,abs_div,
    abs_of_pos (by positivity : 0 < a*Real.sqrt x),num,mul_comm p,mul_comm q]
  field_simp

theorem nonnegative {a y : ℝ} (yp : 0 ≤ y) (p q : ℝ) : 0 ≤ num a p q y := by
  have h : 0 ≤ a^2+y - 2*a*Real.sqrt y := by
    linarith only [Real.sq_sqrt yp,sq_nonneg (a-Real.sqrt y)]
  exact add_nonneg (abs_nonneg _) (mul_nonneg h (abs_nonneg _))

theorem enclose {a x y : ℝ} (ap : 0 < a) (left : x ≤ y) (right : y ≤ x+2) (p q : ℝ) :
    num a p q y ≤ feeTop a p q x := by
  have center : |x+1-y| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
  have h : (a^2-y)*p+(a^2+y)*q =
      ((a^2-(x+1))*p+(a^2+(x+1))*q) + (x+1-y)*(p-q) := by ring
  unfold num feeTop
  rw [h]
  apply add_le_add
  · apply (abs_add_le ..).trans
    rw [abs_mul]
    exact add_le_add_right (mul_le_of_le_one_left (abs_nonneg _) center) _
  · apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    linarith only [right,mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt left) ap.le]

theorem pair_kernel {s u : ℂ} {a r x : ℝ}
    (common : ((s+u)/2).re = 1/2) (gap : s-u = (r:ℂ))
    (lo : 0 ≤ r) (hi : r ≤ 1) (ap : 0 < a) (xp : 0 < x) (p q : ℝ) :
    ‖((p+r*q:ℝ):ℂ) * weight a r * fall (s+2) x -
      ((p-r*q:ℝ):ℂ) * weight a (-r) * fall (u+2) x‖ ≤
      (r/a) * num a p q x * x^(-3:ℝ) := by
  let z := (s+u)/2
  let X := a/Real.sqrt x
  have left : s = z + (r:ℂ)/2 := by unfold z;rw [← gap];ring
  have right : u = z + ((-r:ℝ):ℂ)/2 := by unfold z;rw [Complex.ofReal_neg,← gap];ring
  have scalar : ((p+r*q:ℝ):ℂ)*weight X r - ((p-r*q:ℝ):ℂ)*weight X (-r) =
      ((p * odd X r + r*q * even X r : ℝ):ℂ) := by
    unfold weight odd even
    push_cast
    ring
  rw [left,right,mul_assoc,mul_assoc,scale_power z xp ap,scale_power z xp ap,
    ← mul_assoc,← mul_assoc _ (weight _ (-r)),← sub_mul]
  change ‖(((p+r*q:ℝ):ℂ)*weight X r - ((p-r*q:ℝ):ℂ)*weight X (-r)) * _‖ ≤ _
  rw [scalar,norm_mul,Complex.norm_real,Real.norm_eq_abs,fall,Complex.norm_cpow_eq_rpow_re_of_pos xp,
    Complex.neg_re,Complex.add_re,show z.re = 1/2 from common,Complex.re_ofNat]
  have h := estimate (by positivity : 0 < a/Real.sqrt x) lo hi p q
  rw [simplify ap xp] at h
  apply (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ x^(-(1/2+2):ℝ))).trans_eq
  have split : x^(-(1/2+2):ℝ) = x^(-3:ℝ)*Real.sqrt x := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add xp]
    norm_num
  rw [split]
  field_simp

theorem cell {s u : ℂ} {a r x : ℝ} (sp : 0 < s.re) (up : 0 < u.re)
    (common : ((s+u)/2).re = 1/2) (gap : s-u = (r:ℂ))
    (lo : 0 ≤ r) (hi : r ≤ 1) (ap : 0 < a) (xp : 0 < x) (p q : ℝ) :
    ‖normalize s a r * (((p+r*q:ℝ):ℂ) * second s x) -
      normalize u a (-r) * (((p-r*q:ℝ):ℂ) * second u x)‖ ≤ r * priceAt a p q x := by
  have h := weighted_integral (A:=((p+r*q:ℝ):ℂ)*weight a r) (B:=((p-r*q:ℝ):ℂ)*weight a (-r))
    (c:=(r/a)*feeTop a p q x) sp up xp (by
      intro y yl yr
      have yp := xp.trans_le yl
      apply (pair_kernel common gap lo hi ap yp p q).trans
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (enclose ap yl yr p q) (by positivity)) (by positivity))
  convert h using 1
  · unfold Horizontal.normalize
    congr 1
    field_simp
  · unfold priceAt
    field_simp

end CleanPeaches.SecondRow
