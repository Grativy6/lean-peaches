import BrakeWork
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Instantaneous kinetic balance on the changing flow. A comparison
with uniform damping accounts for the reduced squared signal strength. -/
noncomputable section
namespace RingLab.Brake
open Real Set MeasureTheory RingLab.Mixture

def remaining (t : ℝ) :=
  π/(8*(2+2*t)^2) - amount t*π/(3+4*t)^2 + (amount t)^2*π/(8*(1+2*t)^2)

def viscous (t : ℝ) :=
  π/(2*(2+2*t)^3) - 8*amount t*π/(3+4*t)^3 + π*(amount t)^2/(2*(1+2*t)^3)

theorem actual_energy {t : ℝ} (ht : 0 ≤ t) :
    energyAt spin t = remaining t := by
  have eq : spin t = state (amount t) t := funext fun _ => rfl
  rw [energyAt,dot,eq]
  exact kinetic ht _

private theorem decrease {a v x : ℝ} (u : ℝ → ℝ) (h : HasDerivAt u v x) (p : 0<u x) :
    HasDerivAt (fun t => a/(u t)^2) (-2*a*v/(u x)^3) x := by
  convert (hasDerivAt_const x a).fun_div (h.fun_pow 2) (pow_ne_zero _ p.ne') using 1
  all_goals first | rfl | (norm_num;field_simp)

theorem balance {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt remaining (-viscous t-draw t) t := by
  have h (a b : ℝ) := ((hasDerivAt_id' t).const_mul b).const_add a
  have d := amount_rate t
  have b := decrease (a:=π/8) _ (h 2 2) (by positivity)
  have x := decrease (a:=π) _ (h 3 4) (by positivity)
  have y := decrease (a:=π/8) _ (h 1 2) (by positivity)
  have e := (b.fun_sub (d.fun_mul x)).fun_add ((d.fun_pow 2).fun_mul y)
  rw [draw_eq ht]
  convert e using 1 <;> try rfl
  · funext s
    unfold remaining
    simp only [div_div,← mul_div_assoc]
  · unfold viscous; norm_num;field_simp;ring

theorem separate {t : ℝ} (ht : 0≤t) :
    0 < viscous t ∧ 0 ≤ draw t := by
  obtain ⟨a,b⟩ := range ht
  constructor
  · unfold viscous
    have h : 8*amount t*π/(3+4*t)^3 < π/(2*(2+2*t)^3) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have k : 16*amount t*(2+2*t)^3 < (3+4*t)^3 := by
        linarith only [mul_le_mul_of_nonneg_right b (show 0≤(2+2*t)^3 by positivity),
          ht, sq_nonneg t, pow_nonneg ht 3]
      linarith only [mul_lt_mul_of_pos_left k pi_pos]
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr h) (by positivity)
  · rw [draw_eq ht]
    have r : 0≤rate t := mul_nonneg (by norm_num) (le_max_right ..)
    apply mul_nonneg (by positivity)
    apply sub_nonneg.mpr
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right b (show 0≤(3+4*t)^2 by positivity),ht,sq_nonneg t]

/-- For any uniform damper, z is the residual fraction of squared signal.
Assume the stored energy is no larger than the initial kinetic energy
times the lost fraction and the efficiency. -/
theorem uniform_limit {z j e : ℝ} (hz : 0≤z) (he : 0≤e)
    (cost : j ≤ e*(π/32)*(1-z)) : j*z ≤ e*(π/128) := by
  have q := mul_nonneg (mul_nonneg he pi_pos.le) (sq_nonneg (z-1/2))
  linarith only [q,mul_le_mul_of_nonneg_right cost hz]

theorem uniform_ninety {z j : ℝ} (hz : 0≤z)
    (cost : j ≤ 0.9*(π/32)*(1-z)) : j*z < 0.0221 := by
  apply lt_of_le_of_lt (uniform_limit hz (by norm_num) cost)
  linarith only [pi_lt_d4]

#print axioms actual_energy
#print axioms balance
#print axioms separate
#print axioms uniform_ninety
end RingLab.Brake
