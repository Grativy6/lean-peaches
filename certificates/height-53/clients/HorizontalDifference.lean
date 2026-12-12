import clients.Horizontal
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! A two-point comparison divided by the visible factors s(s+1).
The result estimates a second difference, with the horizontal separation
still present as a linear factor. -/
noncomputable section
namespace CleanPeaches.Horizontal
open MeasureTheory Set PowerDifference

def normalize (s : ℂ) (a r : ℝ) := weight a r / (s*(s+1))
def rate (a x : ℝ) := (|a^2-(x+1)|+1) / (a*x*(x+1)*(x+2))

theorem first_int (s : ℂ) {x : ℝ} (p : 0 < x) :
    IntervalIntegrable (jump s) volume x (x+1) := by
  have f (t : ℝ) (tp : 0 < t) : IntervalIntegrable (fall s) volume t (t+1) :=
    intervalIntegral.intervalIntegrable_cpow (Or.inr (away tp))
  have next : IntervalIntegrable (fun t ↦ fall s (t+1)) volume x (x+1) := by
    simpa using (f (x+1) (by positivity)).comp_add_right 1
  exact (f x p).sub next

theorem second_int {s : ℂ} (p : 0 < s.re) {x : ℝ} (xp : 0 < x) :
    second s x = s * ∫ t in x..x+1, jump (s+1) t := by
  have f (t : ℝ) (tp : 0 < t) : IntervalIntegrable (fall (s+1)) volume t (t+1) :=
    intervalIntegral.intervalIntegrable_cpow (Or.inr (away tp))
  have next : IntervalIntegrable (fun t ↦ fall (s+1) (t+1)) volume x (x+1) := by
    simpa using (f (x+1) (by positivity)).comp_add_right 1
  have nz := Complex.ne_zero_of_re_pos p
  rw [second,interval nz xp,interval nz (by positivity : 0 < x+1),
    ← intervalIntegral.integral_comp_add_right (fall (s+1)) (a:=x) (b:=x+1) 1,
    ← mul_sub, ← intervalIntegral.integral_sub (f _ xp) next]
  rfl

def cubic (t : ℝ) := (t^(-2:ℝ) - (t+1)^(-2:ℝ))/2

theorem cubic_eq {t : ℝ} (p : 0 < t) :
    (∫ y in t..t+1, y^(-3:ℝ)) = cubic t := by
  rw [integral_rpow (Or.inr ⟨by norm_num,away p⟩), show (-3:ℝ)+1 = -2 by norm_num,cubic]
  ring

theorem cubic_int {x : ℝ} (xp : 0 < x) :
    IntervalIntegrable cubic volume x (x+1) ∧
    (∫ t in x..x+1, cubic t) = 1/(x*(x+1)*(x+2)) := by
  have p (t : ℝ) (tp : 0 < t) :
      IntervalIntegrable (fun y ↦ y^(-2:ℝ)) volume t (t+1) :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr (away tp))
  have next : IntervalIntegrable (fun t ↦ (t+1)^(-2:ℝ)) volume x (x+1) := by
    simpa using (p (x+1) (by positivity)).comp_add_right 1
  refine ⟨((p x xp).sub next).div_const _,?_⟩
  have eq (t : ℝ) (tp : 0 < t) : (∫ y in t..t+1, y^(-2:ℝ)) = t⁻¹-(t+1)⁻¹ := by
    rw [integral_rpow (Or.inr ⟨by norm_num,away tp⟩),
      show (-2:ℝ)+1 = -1 by norm_num,Real.rpow_neg_one,Real.rpow_neg_one]
    ring
  unfold cubic
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub (p x xp) next,
    intervalIntegral.integral_comp_add_right (fun y ↦ y^(-2:ℝ)) 1,eq _ xp,eq _ (by positivity)]
  field_simp
  ring

/-- Integrate a common pointwise bound for any two scaled inputs. -/
theorem weighted_integral {s u A B : ℂ} {c x : ℝ}
    (p : 0 < s.re) (q : 0 < u.re) (xp : 0 < x)
    (point : ∀ y : ℝ, x ≤ y → y ≤ x+2 →
      ‖A * fall (s+2) y - B * fall (u+2) y‖ ≤ c * y^(-3:ℝ)) :
    ‖A/(s*(s+1)) * second s x - B/(u*(u+1)) * second u x‖ ≤
      c * (1/(x*(x+1)*(x+2))) := by
  let g (s : ℂ) (r : ℂ) (t : ℝ) := r/(s+1) * jump (s+1) t
  have first (v : ℂ) (b : ℂ) (vp : 0 < v.re) :
      b/(v*(v+1)) * second v x = ∫ t in x..x+1, g v b t := by
    have nv := Complex.ne_zero_of_re_pos vp
    have n1 : v+1 ≠ 0 := Complex.ne_zero_of_re_pos (by simp;linarith)
    unfold g
    rw [second_int vp xp,intervalIntegral.integral_const_mul]
    field_simp
  have inside (v : ℂ) (b : ℂ) (vp : 0 < v.re) (t : ℝ) (tp : 0 < t) :
      g v b t = ∫ y in t..t+1, b * fall (v+2) y := by
    have n1 : v+1 ≠ 0 := Complex.ne_zero_of_re_pos (by simp;linarith)
    unfold g
    rw [interval n1 tp,show v+1+1=v+2 by ring,intervalIntegral.integral_const_mul]
    field_simp
  have small (t : ℝ) (ht : t ∈ Ioc x (x+1)) :
      ‖g s A t - g u B t‖ ≤ c * cubic t := by
    have tp := xp.trans ht.1
    have integ (v : ℂ) : IntervalIntegrable (fall (v+2)) volume t (t+1) :=
      intervalIntegral.intervalIntegrable_cpow (Or.inr (away tp))
    rw [inside _ _ p t tp,inside _ _ q t tp,← intervalIntegral.integral_sub
      ((integ s).const_mul _) ((integ u).const_mul _),← cubic_eq tp,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      _ ((intervalIntegral.intervalIntegrable_rpow (Or.inr (away tp))).const_mul _)
    refine .of_forall fun y hy ↦ ?_
    exact point y (by linarith [ht.1,hy.1]) (by linarith [ht.2,hy.2])
  rw [first _ _ p,first _ _ q,
    ← intervalIntegral.integral_sub ((first_int _ xp).const_mul _) ((first_int _ xp).const_mul _)]
  have h := intervalIntegral.norm_integral_le_of_norm_le (by linarith : x ≤ x+1)
    (.of_forall small) ((cubic_int xp).1.const_mul c)
  rw [intervalIntegral.integral_const_mul,(cubic_int xp).2] at h
  exact h

theorem horizontal_bound {s u : ℂ} {a r x : ℝ}
    (p : 0 < s.re) (q : 0 < u.re)
    (common : ((s+u)/2).re = 1/2) (gap : s-u = (r:ℂ))
    (lo : 0 ≤ r) (hi : r ≤ 1) (ap : 0 < a) (xp : 0 < x) :
    ‖normalize s a r * second s x - normalize u a (-r) * second u x‖ ≤ r * rate a x := by
  let c := (r/a) * (|a^2-(x+1)|+1)
  have point (y : ℝ) (h1 : x ≤ y) (h2 : y ≤ x+2) :
      ‖weight a r * fall (s+2) y - weight a (-r) * fall (u+2) y‖ ≤ c * y^(-3:ℝ) := by
    have yp := xp.trans_le h1
    apply (kernel common gap lo hi ap yp).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have near : |x+1-y| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
    exact (abs_sub_le (a^2) (x+1) y).trans (add_le_add_right near _)
  apply (weighted_integral p q xp point).trans_eq
  unfold rate
  dsimp [c]
  field_simp

end CleanPeaches.Horizontal
