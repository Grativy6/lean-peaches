import TurnOrder

/-! A finite-interval argument for the Porch's leaking battery.
The decreasing spatial clock x equals 2b²/(a+4νt), w is its initial value.
The factor exp(k/x) is positive. It lets us study the sign without an
integral over an infinite past. This file uses dimensionless variables. -/
noncomputable section
namespace RingLab.Leak
open Real Set MeasureTheory
variable {x w k l y : ℝ}

def f (k y : ℝ) := y^3 * exp (-y+k/y)
def charge (k w x : ℝ) := exp (-k/x) * ∫ y in x..w, f k y
def signal (x : ℝ) := x^4 * exp (-x)
def score (k w x : ℝ) := charge k w x * signal x
def d (x : ℝ) := x*(4-x)
def test (k w x : ℝ) := x^2*f k x - (k+d x)*(∫ y in x..w, f k y)
def poly (x y : ℝ) := y^2-5*y-d x

theorem f_pos (k : ℝ) (hy : 0<y) : 0 < f k y := by unfold f; positivity

theorem f_cont (k : ℝ) (hy : 0<y) : ContinuousAt (f k) y := by
  unfold f; fun_prop (disch := positivity)

theorem f_int (k : ℝ) (hx : 0<x) (hw : x≤w) :
    IntervalIntegrable (f k) volume x w := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hw]
  exact fun y hy => (f_cont k (hx.trans_le hy.1)).continuousWithinAt

theorem source_deriv (k : ℝ) (hy : 0<y) :
    HasDerivAt (fun z => z^2*f k z) ((5*y-y^2-k)*f k y) y := by
  have h := hasDerivAt_id' y
  have e := h.fun_neg.fun_add ((hasDerivAt_const y k).fun_div h hy.ne')
  have r := (h.fun_pow 2).fun_mul ((h.fun_pow 3).fun_mul e.exp)
  convert r using 1 <;> first | rfl | (unfold f; norm_num;field_simp;ring)

theorem finite_past (k : ℝ) (hx : 0<x) (hw : x≤w) :
    test k w x = w^2*f k w + ∫ y in x..w, poly x y*f k y := by
  have der (y : ℝ) (hy : y ∈ uIcc x w) := source_deriv k
    (hx.trans_le (show x≤y by rw [uIcc_of_le hw] at hy; exact hy.1))
  have ci : IntervalIntegrable (fun y => (5*y-y^2-k)*f k y) volume x w := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hw]
    intro y hy
    have hi := f_cont k (hx.trans_le hy.1)
    apply ContinuousAt.continuousWithinAt
    fun_prop
  have r (y : ℝ) : poly x y*f k y = -(k+d x)*f k y - (5*y-y^2-k)*f k y := by
    unfold poly;ring
  simp_rw [r]
  rw [intervalIntegral.integral_sub ((f_int k hx hw).const_mul _) ci,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt der ci,test]
  ring

theorem young (k : ℝ) (hx : 9/2 ≤ x) (hw : x≤w) :
    0 < test k w x := by
  have hp : 0<x := by linarith
  rw [finite_past k hp hw]
  apply add_pos_of_pos_of_nonneg (mul_pos (pow_pos (hp.trans_le hw) _) (f_pos k (hp.trans_le hw)))
  apply intervalIntegral.integral_nonneg hw
  intro y hy
  apply mul_nonneg _ (f_pos k (hp.trans_le hy.1)).le
  unfold poly d
  nlinarith [hy.1]

theorem poly_start (hp : 0<x) (hx : x < 9/2) : poly x x < 0 := by
  unfold poly d; nlinarith

theorem poly_after (hx : x<y) (hs : poly x x < 0) (hy : 0 ≤ poly x y)
    {z : ℝ} (hz : y<z) : 0 < poly x z := by
  unfold poly at *
  have r : 5<x+y := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hx).le
      (show x+y-5≤0 by linarith)]
  nlinarith [mul_pos (sub_pos.mpr hz) (show 0<z+y-5 by linarith)]

theorem pivot (hx : 0<x) (hw : x<w) (hs : x<9/2) :
    ∃ c ∈ Ioc x w, (∀ y ∈ Icc x w, y < c → poly x y ≤ 0) ∧
      ∀ y ∈ Icc x w, c < y → 0 ≤ poly x y := by
  have st := poly_start hx hs
  rcases le_total 0 (poly x w) with h|h
  · have cont : ContinuousOn (poly x) (Icc x w) := by unfold poly; fun_prop
    obtain ⟨c,⟨a,b⟩,e⟩ := intermediate_value_Icc hw.le cont
      (show (0:ℝ) ∈ Icc _ _ from ⟨st.le,h⟩)
    have p : x<c := lt_of_le_of_ne a (by rintro rfl;linarith)
    refine ⟨c,⟨p,b⟩,?_,fun y _ l => (poly_after p st e.ge l).le⟩
    intro y hy l
    by_contra! pos
    have m : x<y := lt_of_le_of_ne hy.1 (by rintro rfl;linarith)
    exact (poly_after m st pos.le l).ne e.symm
  refine ⟨w,⟨hw,le_rfl⟩,?_,fun y hy l => ((not_lt_of_ge hy.2) l).elim⟩
  intro y hy l
  by_contra! pos
  have m : x<y := lt_of_le_of_ne hy.1 (by rintro rfl;linarith)
  exact (not_lt_of_ge h) (poly_after m st pos.le l)

end RingLab.Leak
