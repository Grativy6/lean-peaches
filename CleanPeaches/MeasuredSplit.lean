/-
The product-square argument follows the community readable edition, m279, in
Lib/General/Measure/QuadricDisintegration.lean lines 47–55 and 357–391.
Room A traced the half-power to the measured split for this CLEAN PEACHES caller.
Apache-2.0; see LICENSES/.
-/
module

public import CleanPeaches.ShiftVolume
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-! # Pricing a skew shift from the two-coordinate split -/

@[expose] public section
noncomputable section

namespace CleanPeaches.Quadric.ChartData

open MeasureTheory Measure Set
open scoped ENNReal

/-- Multiplying masses in two copies squares the one-copy scaling factor. Test that
equality on each measurable square to recover the factor for a single copy. -/
private theorem scale_from_product {S : Type*} [MeasurableSpace S] {μ ν : Measure S}
    [SFinite μ] [SFinite ν] (factor : ℝ≥0∞) (h : μ.prod μ = factor ^ 2 • ν.prod ν) :
    μ = factor • ν := by
  refine Measure.ext fun U _ ↦ (ENNReal.pow_right_strictMono two_ne_zero).injective ?_
  have square := congrArg (fun η : Measure (S × S) ↦ η (U ×ˢ U)) h
  simp only [prod_prod, smul_apply, smul_eq_mul] at square ⊢
  rwa [mul_pow, sq (μ U), sq (ν U)]

variable {A : Type*} [CommRing A] [StarRing A] (D : ChartData A)

/-- Combine two skew coordinates into one ambient coordinate. -/
def split (p : skewAdjoint A × skewAdjoint A) : A :=
  D.element * D.skewCoeff.val * p.1.val + p.2.val

/-- With an invertible skew coefficient, the trace recovers the first split coordinate
up to that unit; subtracting its contribution identifies the second. -/
theorem split_injective (hk : IsUnit D.skewCoeff.val) : Function.Injective D.split := by
  have htrace (p : skewAdjoint A × skewAdjoint A) :
      D.split p + star (D.split p) = D.skewCoeff.val * p.1.val := by
    simp only [split, star_add, star_mul', skewAdjoint.star_val_eq]
    linear_combination (D.skewCoeff.val * p.1.val) * D.element_add_star
  intro p q heq
  have hfst : p.1 = q.1 := by
    apply Subtype.ext
    apply hk.mul_left_cancel
    rw [← htrace, heq, htrace]
  exact Prod.ext hfst (by simpa [split, hfst] using heq)

variable [MeasurableSpace A] [MeasurableSpace (skewAdjoint A)]

/-- Derive the skew pushforward from the ambient scaling law and the measured
embedding of two skew coordinates. -/
theorem skewRescale_map_of_split (κ : Measure (skewAdjoint A)) [SFinite κ] (ambient : Measure A)
    (m : A →* ℝ≥0∞) (c : Aˣ) (he : MeasurableEmbedding D.split)
    (hp : MeasurePreserving D.split (κ.prod κ) ambient) (hf : Measurable (skewRescale c))
    (hg : Measurable (fun z : A ↦ ((c * star c)⁻¹ : Aˣ).val * z))
    (hscale : ambient.map (fun z : A ↦ ((c * star c)⁻¹ : Aˣ).val * z) =
      (m ((c * star c)⁻¹ : Aˣ).val)⁻¹ • ambient) :
    κ.map (skewRescale c) = m ((c * star c)⁻¹ : Aˣ).val ^ (-(1 / 2) : ℝ) • κ := by
  let u := ((c * star c)⁻¹ : Aˣ).val
  let f := skewRescale c
  have commute : D.split ∘ Prod.map f f = (u * ·) ∘ D.split := by
    funext p
    change D.element * D.skewCoeff.val * (u * p.1.val) + u * p.2.val =
      u * (D.element * D.skewCoeff.val * p.1.val + p.2.val)
    ring
  have hprod : (κ.map f).prod (κ.map f) = (m u)⁻¹ • κ.prod κ := by
    apply he.map_injective
    calc
      ((κ.map f).prod (κ.map f)).map D.split = (κ.prod κ).map (D.split ∘ Prod.map f f) := by
        rw [map_prod_map κ κ hf hf, Measure.map_map hp.measurable (by fun_prop)]
      _ = ambient.map (u * ·) := by rw [commute, ← Measure.map_map hg hp.measurable, hp.map_eq]
      _ = ((m u)⁻¹ • κ.prod κ).map D.split := by rw [hscale, (hp.smul_measure _).map_eq]
  have scale_sq : ((m u) ^ (-(1 / 2) : ℝ)) ^ 2 = (m u)⁻¹ := by
    rw [← ENNReal.rpow_mul_natCast]
    norm_num
    exact ENNReal.rpow_neg_one _
  apply scale_from_product
  change (κ.map f).prod (κ.map f) = ((m u) ^ (-(1 / 2) : ℝ)) ^ 2 • κ.prod κ
  rwa [scale_sq]

end CleanPeaches.Quadric.ChartData
