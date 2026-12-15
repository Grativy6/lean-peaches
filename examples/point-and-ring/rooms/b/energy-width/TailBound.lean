import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Rescale a common sequence of orthogonal coefficients. The time-dependent
parameters are separated from the shared polynomial value to allow zeros. -/
namespace RingLab.WidthTail
open Real Finset
noncomputable section

def ratio (h : ℝ) := (1-h)/(1+h)

theorem shrink {k h : ℝ} (pos : 0 ≤ k) (sm : k < h) (up : h < 1) :
    ratio h ≤ exp (-2*(h-k)) * ratio k := by
  have hk : 0<h := lt_of_le_of_lt pos sm
  have kp : 0<1-k := by linarith
  have hp := sub_pos.mpr up
  have den : 0<1-h*k := by nlinarith
  let x := (h-k)/(1-h*k)
  have xbig : h-k ≤ x := by
    unfold x
    rw [le_div_iff₀ den]
    nlinarith only [mul_nonneg (sub_nonneg.mpr sm.le) (mul_nonneg hk.le pos)]
  have xup : x < 1 := by
    unfold x
    rw [div_lt_iff₀ den]
    nlinarith only [mul_pos hp (show 0<1+k by positivity)]
  have lhs := sum_range_le_log_div (le_trans (sub_nonneg.mpr sm.le) xbig) xup 1
  simp only [sum_range_one,Nat.cast_zero,mul_zero,zero_add,pow_one,div_one] at lhs
  have eq : (1+x)/(1-x) = ratio k / ratio h := by
    have xd : 0<1-x := sub_pos.mpr xup
    have hn : 0<ratio h := div_pos hp (by positivity)
    rw [div_eq_div_iff xd.ne' hn.ne']
    unfold x
    unfold ratio
    field_simp
    ring
  rw [eq] at lhs
  have hr : 0<ratio h := div_pos hp (by positivity)
  have kr : 0<ratio k := div_pos kp (by positivity)
  have z : exp (2*(h-k)) ≤ ratio k / ratio h := by
    rw [← le_log_iff_exp_le (div_pos kr hr)]
    linarith
  rw [neg_mul,exp_neg,inv_mul_eq_div,le_div_iff₀ (exp_pos _),mul_comm]
  exact (le_div_iff₀ hr).mp z

/-- Applies to the two heat times with the same Laguerre argument. -/
theorem mode {h k b c X : ℝ} {n j : ℕ}
    (pos : 0 ≤ k) (sm : k < h) (up : h < 1)
    (bp : 0 ≤ b) (bc : b ≤ c) (idx : n ≤ j) (p : ℝ) :
    |b * exp (-X*(1-h)/2) * ratio h ^ j * p| ≤
      exp ((X/2-2*n)*(h-k)) * |c * exp (-X*(1-k)/2) * ratio k ^ j * p| := by
  have h0 : 0 < h := lt_of_le_of_lt pos sm
  have rr : 0 ≤ ratio h := div_nonneg (by linarith) (by positivity)
  have rk : 0 ≤ ratio k := div_nonneg (by linarith) (by positivity)
  have cc : 0 ≤ c := bp.trans bc
  have step := pow_le_pow_left₀ rr (shrink pos sm up) j
  rw [mul_pow, ←Real.exp_nat_mul] at step
  rw [abs_mul _ p,abs_mul _ p,abs_of_nonneg (show 0 ≤ b * exp _ * ratio h ^ j by positivity),
     abs_of_nonneg (show 0 ≤ c * exp _ * ratio k ^ j by positivity), ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_right bc (exp_pos _).le)
    step (pow_nonneg rr j) (by positivity))
  have expo : -X*(1-h)/2 + (j:ℝ)*(-2*(h-k)) ≤ (X/2-2*n)*(h-k) + -X*(1-k)/2 := by
    have jj : (n:ℝ) ≤ j := Nat.cast_le.mpr idx
    nlinarith only [mul_nonneg (sub_nonneg.mpr jj) (sub_nonneg.mpr sm.le)]
  have z := Real.exp_le_exp.mpr expo
  rw [exp_add,exp_add] at z
  convert mul_le_mul_of_nonneg_left z (mul_nonneg cc (pow_nonneg rk j)) using 1 <;> ring

theorem tail (f g : ℕ → ℝ) (A : Finset ℕ) (bound : ℝ)
    (each : ∀ j ∈ A, |f j| ≤ bound * |g j|) :
    ∑ j ∈ A, (f j)^2 ≤ bound^2 * ∑ j ∈ A, (g j)^2 := by
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  have h := pow_le_pow_left₀ (abs_nonneg _) (each j hj) 2
  rw [sq_abs,mul_pow,sq_abs] at h
  exact h

#print axioms shrink
#print axioms mode
#print axioms tail
end
end RingLab.WidthTail
