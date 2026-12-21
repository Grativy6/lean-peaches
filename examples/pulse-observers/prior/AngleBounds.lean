import ClosingRing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/- Keep the geometric claims separate from the comparison to data.
   These enclosures also hold far from the numerical application. -/
noncomputable section
namespace AngleBounds
open Real ClosingRing

def upper (x : ℝ) := x - x^3/3 + x^5/5
def lower (x : ℝ) := upper x - x^7/7

theorem upper_derivative (x : ℝ) :
    HasDerivAt upper (1 - x^2 + x^4) x := by
  have d := hasDerivAt_id' x
  convert (d.sub ((d.pow 3).div_const 3)).add ((d.pow 5).div_const 5) using 1
  · funext y; simp [upper, div_eq_mul_inv]
  · norm_num

theorem arctan_upper {x : ℝ} (h : 0 ≤ x) : arctan x ≤ upper x := by
  have deriv (u : ℝ) :
      HasDerivAt (fun t => upper t - arctan t) (u^6 / (1+u^2)) u := by
    convert (upper_derivative u).sub (hasDerivAt_arctan u) using 1
    field_simp
    ring
  have m := monotone_of_hasDerivAt_nonneg (f' := fun u => u^6/(1+u^2)) deriv
    (fun y => by change 0 ≤ y^6/(1+y^2); positivity)
  have z := m h
  have q : upper 0 = 0 := by norm_num [upper]
  simpa [q] using z

theorem arctan_lower {x : ℝ} (h : 0 ≤ x) : lower x ≤ arctan x := by
  have deriv (u : ℝ) :
      HasDerivAt (fun t => arctan t - lower t) (u^8 / (1+u^2)) u := by
    have dl : HasDerivAt lower (1 - u^2 + u^4 - u^6) u := by
      convert (upper_derivative u).sub (((hasDerivAt_id' u).pow 7).div_const 7) using 1
      · funext y; simp [lower, div_eq_mul_inv]
      · norm_num
    convert (hasDerivAt_arctan u).sub dl using 1
    field_simp
    ring
  have m := monotone_of_hasDerivAt_nonneg (f' := fun u => u^8/(1+u^2)) deriv
    (fun y => by change 0 ≤ y^8/(1+y^2); positivity)
  have z := m h
  have q : lower 0 = 0 := by norm_num [lower,upper]
  simpa [q] using z

theorem below {u x : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u)
    (h : u * 3.14159265358979323847 < lower x) : u < turn x := by
  rw [turn,lt_div_iff₀ pi_pos]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left pi_lt_d20.le hu) (h.trans_le (arctan_lower hx))

theorem above {u x : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u)
    (h : upper x < u * 3.14159265358979323846) : turn x < u := by
  rw [turn, div_lt_iff₀ pi_pos]
  exact lt_of_le_of_lt (arctan_upper hx) (h.trans_le (mul_le_mul_of_nonneg_left pi_gt_d20.le hu))

/-- Two rational neighbors with determinant one certify a bound on
    EVERY integer fraction strictly between them, reduced or otherwise. -/
theorem between {a b c d p n : ℤ} (hb : 0 < b) (hd : 0 < d)
    (det : b*c-a*d=1) (l : a*n < b*p) (r : d*p < c*n) : b+d ≤ n := by
  have h₁ := mul_le_mul_of_nonneg_left (show 1 ≤ b*p-a*n by omega) hd.le
  have h₂ := mul_le_mul_of_nonneg_left (show 1 ≤ c*n-d*p by omega) hb.le
  linarith [congrArg (fun z:ℤ => z*n) det]

theorem lower_bound {a b c d : ℤ} (hb : 0 < b) (hd : 0 < d) (det : b*c-a*d=1)
    {x : ℝ} (l : (a:ℝ)/b < x) (r : x < (c:ℝ)/d)
    {p : ℤ} {n : ℕ} (hn : 0<n) (h : (n:ℝ)*x=(p:ℝ)) : b+d ≤ n := by
  have f : x = (p:ℝ)/n := (eq_div_iff (by positivity : (n:ℝ) ≠ 0)).mpr
    ((mul_comm _ _).trans h)
  rw [f] at l r
  have u := (div_lt_div_iff₀ (show 0 < (b:ℝ) by positivity) (by positivity : 0 < (n:ℝ))).mp l
  have v := (div_lt_div_iff₀ (by positivity : 0 < (n:ℝ)) (show 0 < (d:ℝ) by positivity)).mp r
  apply between (p:=p) hb hd det
  · rw [mul_comm b p]
    exact_mod_cast u
  · rw [mul_comm d p]
    exact_mod_cast v

end AngleBounds
