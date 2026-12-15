import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! A cumulative work meter. A is first-stage mechanical work and D is
the additional ring work. Only the two displays are exposed to the reader. -/
noncomputable section
namespace RingLab.Charge
open MeasureTheory

def Pass (first last : ℝ) : Prop :=
  0 < first ∧ 391 * first ≤ 200 * last

structure Meter (first last A D gain : ℝ) : Prop where
  positive : 0 < gain
  firstLo : 0.997 * gain * A ≤ first
  firstHi : first ≤ 1.003 * gain * A
  lastLo : 0.997 * gain * (A+D) ≤ last
  lastHi : last ≤ 1.003 * gain * (A+D)

variable {first last A D gain : ℝ}

/-- C is the ring benchmark. The first upper bound comes from the
earliest unforced energy, the second from passive heat comparison. -/
theorem reference {C : ℝ} (h : Meter first last A D gain)
    (a : 0 < A) (early : 0.995^2 * A ≤ C) (late : 0.979 * C ≤ D) :
    Pass first last := by
  have g := h.positive
  have ga := mul_pos g a
  have ratio : 0.969 * A ≤ D := by linarith
  constructor
  · linarith only [h.firstLo, ga]
  · linarith only [h.firstHi, h.lastLo, mul_le_mul_of_nonneg_left ratio g.le, ga]

theorem payment (h : Meter first last A D gain) (p : Pass first last) :
    0 < A ∧ 0.94 * A ≤ D := by
  have g := h.positive
  have a : 0 < A := by
    by_contra! bad
    linarith only [p.1, h.firstHi, mul_nonpos_of_nonneg_of_nonpos g.le bad]
  refine ⟨a, le_of_mul_le_mul_left ?_ g⟩
  linarith only [h.firstLo, h.lastHi, p.2, mul_pos g a]

/-- Even one ring reading suffices if a suitable cap is already supplied.
Here the meter is calibrated in mechanical units. -/
theorem one_reading {y I : ℝ} (pos : 0 < I) (err : |y-D| ≤ 0.02 * I) :
    (0.99^2 * I ≤ D → 0.96 * I ≤ y) ∧ (0.96 * I ≤ y → 0.94 * I ≤ D) := by
  obtain ⟨a,b⟩ := abs_le.mp err
  constructor <;> intro <;> linarith

/-- u is the normalized angular reading on the contact rectangle.
The measure weights it by the squared reference, load and area. -/
theorem contact {T : Type*} [MeasurableSpace T] {μ : Measure T} {u : T → ℝ}
    (sq : Integrable (fun t => u t ^ 2) μ)
    (mass : Integrable (fun _ : T => (1 : ℝ)) μ)
    (base : (∫ _ : T, (1 : ℝ) ∂μ) = A)
    (work : (∫ t, u t ^ 2 ∂μ) = D)
    (pos : 0 < A) (paid : 0.94 * A ≤ D) : ∃ t, 0.969 < |u t| := by
  by_contra! small
  have h := integral_mono sq (mass.const_mul (0.969^2)) (by
    intro t
    dsimp only
    rw [mul_one]
    exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (small t) 2))
  rw [integral_const_mul, base, work] at h
  linarith

/-- The weighted post-pulse energy E, inferred from the first work A,
fits the reference budget after dividing the field by s = sqrt(A/I). -/
theorem cap {β I E E₀ : ℝ} (r : 0 < E₀) (hI : 0 < I) (ha : 0 < A)
    (cal : β * E₀ = I) (loss : β * E ≤ A) :
    0 < Real.sqrt (A/I) ∧ E ≤ Real.sqrt (A/I)^2 * E₀ := by
  have s := div_pos ha hI
  refine ⟨Real.sqrt_pos.mpr s, ?_⟩
  rw [Real.sq_sqrt s.le, div_mul_eq_mul_div, le_div_iff₀ hI]
  linarith only [congrArg (fun x => x*E) cal, mul_le_mul_of_nonneg_right loss r.le]

#print axioms reference
#print axioms payment
#print axioms one_reading
#print axioms contact
#print axioms cap
end RingLab.Charge
