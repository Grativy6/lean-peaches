import Charge
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Checks on the weighted budget and the finite-record obstruction.
The derivative formula, heat estimates and approximation are in reach.md. -/
noncomputable section
open Filter Topology MeasureTheory Set
namespace RingLab.Charge

/-- W=(1+q/R²)^(-1/2). Substitute its first and second derivatives. -/
theorem weight {q R W : ℝ} (hq : 0 ≤ q) (hR : 0 < R) (hw : 0 < W) :
    2*q*(3*W/(4*(R^2+q)^2)) + 4*(-W/(2*(R^2+q))) < 0 := by
  have D : 0 < R^2+q := by positivity
  have eq : 2*q*(3*W/(4*(R^2+q)^2)) + 4*(-W/(2*(R^2+q))) =
      -(4*R^2+q)*W/(2*(R^2+q)^2) := by
    field_simp
    ring
  rw [eq]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hw)
    (by positivity)

/-- The actual energy after the pulse is controlled by its actual payment. -/
theorem pulse {energy : ℝ → ℝ} {β A : ℝ} (pos : 0 < β)
    (down : AntitoneOn energy (Icc 0.99 1))
    (finite : IntegrableOn energy (Icc 0.99 1) volume)
    (bill : A = 100*β*∫ t in Icc 0.99 1, energy t) :
    β * energy 1 ≤ A := by
  have m : (1 : ℝ) ∈ Icc (0.99:ℝ) 1 := by constructor <;> norm_num
  have h : (∫ _t : ℝ in Icc 0.99 1, energy 1) ≤ ∫ t in Icc 0.99 1, energy t :=
    setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)) finite measurableSet_Icc
      (fun _ ht => down ht m ht.2)
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul] at h
  linarith only [mul_le_mul_of_nonneg_left h pos.le,bill]

/-- The same exact reference readings remain admissible for every sufficiently
late challenger. A zero reading needs its own hypothesis. -/
theorem hidden {J : Type*} [Finite J] {a : J → ℝ} {c : ℕ → J → ℝ}
    (nonneg : ∀ j, 0 ≤ a j)
    (conv : ∀ j, Tendsto (fun n => c n j) atTop (𝓝 (a j)))
    (zero : ∀ j, a j = 0 → ∀ n, c n j = 0) :
    ∀ᶠ n in atTop, ∀ j, 0.997 * c n j ≤ a j ∧ a j ≤ 1.003 * c n j := by
  rw [eventually_all]
  intro j
  rcases (nonneg j).eq_or_lt with h|h
  · exact Eventually.of_forall fun n => by simp [zero j h.symm n,h.symm]
  have d := conv j
  have lower := d.eventually (Ioi_mem_nhds (show a j * 0.998 < a j by linarith))
  have upper := d.eventually (Iio_mem_nhds (show a j < a j * 1.002 by linarith))
  filter_upwards [lower,upper] with n lo hi
  change a j * 0.998 < c n j at lo
  change c n j < a j * 1.002 at hi
  constructor <;> linarith

#print axioms weight
#print axioms pulse
#print axioms hidden
end RingLab.Charge
