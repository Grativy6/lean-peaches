import JointBand

/-! At each step a finite Gaussian mixture releases one square from the
center pressure deficit. The first coefficient is the measured turn.
The remainder stays inside the same family, with signed strengths. -/
noncomputable section
namespace RingLab.PressureMoments
open Real Finset MeasureTheory RingLab.Gauge RingLab.Mixture
variable {ι : Type} [Fintype ι] (c a : ι → ℝ)

/-- The time-one squared width. -/
def u (a : ℝ) : ℝ := width a (1/2) 1
def z (a : ℝ) : ℝ := (u a-4)/(u a+4)
def weight (c a : ℝ) := 32*c/(u a*(u a+4))
def mark (k : ℕ) := ∑ i, weight (c i) (a i) * z (a i)^k
def coeff (k : ℕ) (i : ι) := c i * z (a i)^k
def left (k : ℕ) := 256 * well (g (coeff c a k) a (1/2)) 1

theorem u_pos {x : ℝ} (hx : 0<x) : 0 < u x :=
  positive hx (by norm_num) (by norm_num)

theorem release {x y : ℝ} (hx : 0<x) (hy : 0<y) (C D : ℝ) :
    128*(C*D/(u x*u y*(u x+u y))) =
    weight C x * weight D y + 128*((C*z x)*(D*z y)/(u x*u y*(u x+u y))) := by
  have p := u_pos hx
  have q := u_pos hy
  unfold weight z
  field_simp
  ring

theorem step (ha : ∀ i, 0<a i) (k : ℕ) :
    left c a k = (mark c a k)^2 + left c a (k+1) := by
  unfold left well
  rw [(pairings _ _ _ _ (by norm_num) ha ha).2,(pairings _ _ _ _ (by norm_num) ha ha).2]
  rw [mark, sq, Finset.sum_mul_sum]
  simp only [show ∀ x : ℝ, 256*(x/2)=128*x by intro;ring, Finset.mul_sum,←Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have v := release (ha i) (ha j) (coeff c a k i) (coeff c a k j)
  rw [show coeff c a (k+1) i = coeff c a k i*z (a i) by unfold coeff;rw [pow_succ];ring,
      show coeff c a (k+1) j = coeff c a k j*z (a j) by unfold coeff;rw [pow_succ];ring]
  rw [show weight (c i) (a i)*z (a i)^k = weight (coeff c a k i) (a i) by
        unfold weight coeff;ring,
      show weight (c j) (a j)*z (a j)^k = weight (coeff c a k j) (a j) by
        unfold weight coeff;ring]
  exact v

theorem first (ha : ∀ i, 0<a i) :
    mark c a 0 = 16 * turn (g c a (1/2)) 1 3 := by
  simp only [turn,g,mark,pow_zero,mul_one]
  rw [intervalIntegral.integral_finsetSum (s:=univ)
    (fun i _ => rate (ha i) (by norm_num) (by norm_num) (c i)),Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [one_turn (ha i) (by norm_num) (by norm_num)]
  unfold weight u width
  ring

theorem balance (ha : ∀ i, 0<a i) (k : ℕ) :
    (∑ j ∈ range k, mark c a j ^2) + left c a k =
    256 * well (g c a (1/2)) 1 := by
  induction k with
  | zero =>
    have init : coeff c a 0 = c := by funext i; simp [coeff]
    simp [left,init]
  | succ k ih =>
    rw [sum_range_succ,add_assoc,← step c a ha,ih]

theorem budget (ha : ∀ i, 0<a i) (k : ℕ) :
    (∑ j ∈ range k, mark c a j ^2) ≤ 256 * well (g c a (1/2)) 1 := by
  rw [← balance c a ha k]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (well_nonneg _ _))

end RingLab.PressureMoments
