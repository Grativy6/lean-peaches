/-
The form reading of the flat chart comes from the community RH proof, m279
(c8c3fcf76daf), Lib/General/Measure/QuadricDisintegration.lean, lines 424–445 and
561–596. The CLEAN PEACHES Room A comparison located the fixed-vector hypothesis.
Apache-2.0; see LICENSES/.
-/
module

public import CleanPeaches.RegularChart
import Mathlib.Tactic

/-! # Reading the point and the label together -/

@[expose] public section
noncomputable section

namespace CleanPeaches.Quadric.ChartData

open MeasureTheory Matrix
open scoped ENNReal

variable {A : Type*} [CommRing A] [StarRing A] (D : ChartData A)

/-- The form reading when just the first coordinate is free and the tail contributes q. -/
def formReading (t q s : A) : A := star s * t + star t * s + q

/-- The affine chart carries this exact correction to its usual form label. -/
theorem regular_form_value (t : Aˣ) (q : A) (p : skewAdjoint A × skewAdjoint A) :
    formReading t.val q (D.regularCoordinate t q p) =
      D.skewCoeff.val * p.1.val + star D.element * (q - star q) := by
  let x := D.skewCoeff.val * p.1.val
  let s := D.regularCoordinate t q p
  let n := star t.val * t.val
  have hx : star x = x := by simp [x, star_mul']
  have hn : star n = n := by simp [n, star_mul]
  have hs : star t.val * s = D.element * (x - q) + n * p.2.val := by
    change star t.val * (Ring.inverse (star t.val) * D.element * (x - q) + t.val * p.2.val) = _
    rw [← Units.coe_star, Ring.inverse_unit]
    dsimp only [n]
    linear_combination D.element * (x - q) * Units.mul_inv (star t)
  change star s * t.val + star t.val * s + q = x + _
  have hconj : star s * t.val = star (star t.val * s) := by rw [star_mul, star_star]
  rw [hconj, hs, star_add, star_mul', star_mul', star_sub, hx, hn, skewAdjoint.star_val_eq]
  linear_combination (x - q) * D.element_add_star

/-- The label at this particular tail is exact precisely when its scalar is self-adjoint. -/
theorem regular_form_eq_label_iff (t : Aˣ) (q : A) (p : skewAdjoint A × skewAdjoint A) :
    formReading t.val q (D.regularCoordinate t q p) = D.skewCoeff.val * p.1.val ↔ star q = q := by
  rw [D.regular_form_value, add_eq_left]
  constructor
  · intro defect
    have other := congrArg star defect
    simp only [star_mul', star_star, star_sub, star_zero] at other
    linear_combination (q - star q) * D.element_add_star - defect + other
  · intro h
    simp [h]

/-- Label-sensitive observations may be transported at arbitrary tail values by carrying
the correction along with the point. -/
theorem Measures.lintegral_labelled {D : ChartData A} [MeasurableSpace A] (V : D.Measures)
    [MeasurableMul A] [MeasurableAdd₂ A] [SFinite V.skew] [V.ambient.IsAddRightInvariant]
    (t : Aˣ) (q : A) (hstar : Measurable (star : A → A)) {f : A × A → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ b, ∫⁻ a, f (D.skewCoeff.val * b.val + star D.element * (q - star q),
      D.regularCoordinate t q (b,a)) ∂V.skew ∂V.skew) =
      ∫⁻ s, f (formReading t.val q s, s) ∂V.ambient := by
  have hform : Measurable (formReading t.val q) :=
    ((hstar.mul_const t.val).add (measurable_const_mul (star t.val))).add_const q
  have h := V.lintegral_regularCoordinate t q (hf.comp (hform.prodMk measurable_id))
  simpa only [Function.comp_apply, id_eq, D.regular_form_value] using h

end CleanPeaches.Quadric.ChartData
