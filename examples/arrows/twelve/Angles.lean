import Sideways

/- Key algebra of the exclusion. These equalities concern the
   underlying distances, before integer enclosure and enumeration. -/
noncomputable section
namespace Twelve

theorem normalization_gap (a b c k : ℝ) (hk : 0 ≤ k) (ha : k ≤ a) (hb : k ≤ b)
    (hc : c ≤ 1) :
    k^2 * (2-2*c) ≤ a^2+b^2-2*a*b*c := by
  have g : 0 ≤ a*b - k^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  nlinarith [sq_nonneg (a-b), mul_nonneg g (sub_nonneg.mpr hc)]

/-- Unit vectors are written (cos(angle), sin(angle)*direction).
    q is the dot product of the two unit directions. -/
theorem split_identity (a b c d q : ℝ) (ha : a^2+b^2=1) (hc : c^2+d^2=1) :
    2-2*(a*c+b*d*q) = (a-c)^2+(b-d)^2+b*d*(2-2*q) := by
  linear_combination -ha -hc

theorem split_bound (a b c d q s t k : ℝ)
    (ha : a^2+b^2=1) (hc : c^2+d^2=1) (hq : q ≤ 1)
    (h1 : (a-c)^2+(b-d)^2 ≤ t^2) (h2 : 2-2*q ≤ k^2)
    (h3 : b*d ≤ s^2) :
    2-2*(a*c+b*d*q) ≤ t^2+(s*k)^2 := by
  rw [split_identity _ _ _ _ _ ha hc]
  nlinarith [mul_nonneg (sub_nonneg.mpr h3) (show 0 ≤ 2-2*q by linarith),
    mul_nonneg (sq_nonneg s) (sub_nonneg.mpr h2)]

theorem ball_bound (a b c u v r : ℝ)
    (h : (a-b)^2 ≤ u^2) (hab : a*b ≤ r^2)
    (hc : 0 ≤ c) (hcv : c ≤ v^2) :
    (a-b)^2+a*b*c ≤ u^2+(r*v)^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) hc,
    mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hcv)]

theorem two_chords (x y : Space) :
    norm (x+y)+norm (x-y)=2*(norm x+norm y) := by
  simp [norm]; ring

theorem tetra_sum (x y : Space) (r : ℝ) (hx : norm x=3*r^2/2)
    (hy : norm y=3*r^2/2) (h : norm (x-y)=4*r^2) :
    norm (x+y)=2*r^2 := by
  linarith [two_chords x y]

theorem oct_sum (x y : Space) (r : ℝ) (hx : norm x=2*r^2)
    (hy : norm y=2*r^2) (h : norm (x-y)=4*r^2) :
    norm (x+y)=4*r^2 := by
  linarith [two_chords x y]

end Twelve
