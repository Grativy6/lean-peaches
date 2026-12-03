/-
The regular-coordinate change is adapted from the readable community RH proof, m279
(c8c3fcf76daf), Lib/General/Measure/QuadricDisintegration.lean 561–596. Here the receiver
reads the ambient point. We prove its pushforward measure directly from the measured split.
Apache-2.0; see LICENSES/.
-/
module

public import CleanPeaches.MeasuredSplit
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic

/-!
# One ambient coordinate from two skew coordinates

The matrix and the fixed vector enter the first coordinate of the flat chart only through
their scalar quadratic reading. The resulting affine map preserves the chosen measures
at every unit chart coordinate.
-/

@[expose] public section
noncomputable section

namespace CleanPeaches.Quadric.ChartData

open MeasureTheory Measure Set Matrix
open scoped ENNReal

variable {A : Type*} [CommRing A] [StarRing A] (D : ChartData A)

/-- A split pair of measures and the ambient scalar pushforward law at units. -/
structure Measures (D : ChartData A) [MeasurableSpace A] where
  ambient : Measure A
  skew : Measure (skewAdjoint A)
  modulus : A →* ℝ≥0∞
  modulus_star : ∀ t : Aˣ, modulus (star t.val) = modulus t.val
  ambient_map : ∀ t : Aˣ, ambient.map (fun s : A ↦ t.val * s) = (modulus t.val)⁻¹ • ambient
  split_embedding : MeasurableEmbedding D.split
  split_preserving : MeasurePreserving D.split (skew.prod skew) ambient

/-- The new ambient first coordinate for fixed scalar form reading `q` and unit `t`. -/
def regularCoordinate (t : Aˣ) (q : A) (p : skewAdjoint A × skewAdjoint A) : A :=
  Ring.inverse (star t.val) * D.element * (D.skewCoeff.val * p.1.val - q) + t.val * p.2.val

/-- The flat chart changes exactly its first coordinate in this parametrization. -/
theorem flatChart_regular {ι : Type*} [Fintype ι] (T : Matrix ι ι A) (t : Aˣ) (w : ι → A)
    (b a : skewAdjoint A) :
    D.flatChart T b t.val w a =
      ![D.regularCoordinate t (star w ⬝ᵥ T *ᵥ w) (b,a), t.val] ⊕ᵥ w := rfl

/-- Factor the regular coordinate into a rescaling on one skew copy, the split,
an ambient translation and the last ambient rescaling. -/
theorem regularCoordinate_eq_split (t : Aˣ) (q : A) (p : skewAdjoint A × skewAdjoint A) :
    D.regularCoordinate t q p = ((star t)⁻¹ : Aˣ).val *
      (D.split (p.1, skewRescale t⁻¹ p.2) - D.element * q) := by
  have hnorm : ((t⁻¹ * star t⁻¹)⁻¹ : Aˣ) = t * star t := by simp [mul_comm]
  change Ring.inverse (star t.val) * D.element * (D.skewCoeff.val * p.1.val - q) +
    t.val * p.2.val = ((star t)⁻¹ : Aˣ).val * (D.element * D.skewCoeff.val * p.1.val +
      ((t⁻¹ * star t⁻¹)⁻¹ : Aˣ).val * p.2.val - D.element * q)
  rw [← Units.coe_star, Ring.inverse_unit, hnorm, Units.val_mul]
  linear_combination -(t.val * p.2.val) * (Units.inv_mul (star t))

namespace Measures

variable {D} [MeasurableSpace A] (V : D.Measures)

theorem modulus_inv (t : Aˣ) : V.modulus t⁻¹.val = (V.modulus t.val)⁻¹ :=
  ENNReal.eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])

theorem modulus_bounds (t : Aˣ) : V.modulus t.val ≠ 0 ∧ V.modulus t.val ≠ ∞ :=
  ENNReal.isUnit_iff.mp (t.isUnit.map V.modulus)

variable [MeasurableMul A] [SFinite V.skew]

private theorem measurable_rescale (c : Aˣ) : Measurable (skewRescale c) := by
  unfold skewRescale
  fun_prop

/-- The second skew coordinate scales by the modulus of the unit used in `skewRescale`. -/
theorem map_skewRescale (c : Aˣ) : V.skew.map (skewRescale c) = V.modulus c.val • V.skew := by
  have h := D.skewRescale_map_of_split V.skew V.ambient V.modulus c V.split_embedding
    V.split_preserving (measurable_rescale c) (measurable_const_mul _)
    (V.ambient_map ((c * star c)⁻¹))
  rwa [skew_scale_factor V.modulus c (V.modulus_star c)] at h

/-- At a unit chart coordinate the opposite Jacobian factors cancel. The pair of skew
coordinates therefore has precisely the ambient pushforward measure. -/
theorem regularCoordinate_preserving [MeasurableAdd A] [V.ambient.IsAddRightInvariant]
    (t : Aˣ) (q : A) :
    MeasurePreserving (D.regularCoordinate t q) (V.skew.prod V.skew) V.ambient := by
  let d := V.modulus t.val
  let scale := skewRescale t⁻¹
  have hscale : MeasurePreserving scale V.skew (d⁻¹ • V.skew) :=
    ⟨measurable_rescale _, (V.map_skewRescale t⁻¹).trans (by rw [V.modulus_inv])⟩
  have hp := (MeasurePreserving.id V.skew).prod hscale
  rw [Measure.prod_smul_right] at hp
  let invStar := (star t)⁻¹
  have hmul : MeasurePreserving (fun y : A ↦ invStar.val * y) V.ambient (d • V.ambient) := by
    refine ⟨measurable_const_mul _, (V.ambient_map invStar).trans ?_⟩
    simp only [invStar, V.modulus_inv, Units.coe_star, V.modulus_star t, inv_inv, d]
  have hmove := (hmul.comp (measurePreserving_sub_right V.ambient (D.element * q))).comp
    V.split_preserving
  have h := (hmove.smul_measure d⁻¹).comp hp
  have hd := V.modulus_bounds t
  rw [smul_smul, ENNReal.inv_mul_cancel hd.1 hd.2, one_smul] at h
  have hfun : D.regularCoordinate t q =
      (((fun y : A ↦ invStar.val * y) ∘ (fun y : A ↦ y - D.element * q)) ∘ D.split) ∘
        Prod.map id scale := funext (D.regularCoordinate_eq_split t q)
  rwa [hfun]

/-- All measurable observations of the first ambient coordinate can be integrated in
the two skew coordinates. -/
theorem lintegral_regularCoordinate [MeasurableAdd A] [V.ambient.IsAddRightInvariant]
    (t : Aˣ) (q : A) {f : A → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ b, ∫⁻ a, f (D.regularCoordinate t q (b,a)) ∂V.skew ∂V.skew) =
      ∫⁻ s, f s ∂V.ambient := by
  have h := V.regularCoordinate_preserving t q
  exact (lintegral_prod _ (hf.comp h.measurable).aemeasurable).symm.trans (h.lintegral_comp hf)

end Measures
end CleanPeaches.Quadric.ChartData
