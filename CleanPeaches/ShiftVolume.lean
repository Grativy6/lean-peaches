/-
The normalization and restricted-average calculation follow the readable community RH proof,
m279 (c8c3fcf76daf), StandardQuadrics.lean 224–266 and FinitePlaceDensity.lean 118–159.
The row and its reciprocal test come from CLEAN PEACHES. See LICENSES/.
-/
module

public import CleanPeaches.FibreIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic

/-!
# Weighing the allowed shifts

The skew and ambient measures have independent normalizations. A pushforward law evaluates
an entire preimage by evaluating the law on the normalized integral set. The only use of the
row's return direction occurs in identifying the *ambient* multiplier set.
-/

@[expose] public section
noncomputable section

namespace CleanPeaches.Quadric.ChartData

open MeasureTheory Measure Set
open scoped ENNReal

variable {A ι : Type*} [CommRing A] [StarRing A] (D : ChartData A)

/-- All ambient multipliers for which every coordinate in the column becomes integral. -/
def multiplierSet (v : ι → A) : Set A := {a | ∀ j, a * v j ∈ D.integers}

/-- Integral row coefficients give the forward inclusion for all multipliers. -/
theorem multiplierSet_subset_of_row [Fintype ι] {r v : ι → A} {c : A}
    (hr : ∀ j, r j ∈ D.integers) (hrow : rowSum r v = c) :
    D.multiplierSet v ⊆ {a | c * a ∈ D.integers} :=
  fun _ ha ↦ row_implication D.integers.toSubsemiring hr hrow ha

/-- Equality of the two multiplier sets requires and is implied by the integral return
coefficients. A single multiplier, the reciprocal of the unit content, tests them all. -/
theorem multiplierSet_eq_iff_return [Fintype ι] {r v : ι → A} (c : Aˣ)
    (hr : ∀ j, r j ∈ D.integers) (hrow : rowSum r v = c.val) :
    D.multiplierSet v = {a | c.val * a ∈ D.integers} ↔ ∀ j, c⁻¹.val * v j ∈ D.integers := by
  exact Set.ext_iff.trans (all_multipliers_iff D.integers.toSubsemiring c hr hrow)

/-- The indexed content volume used by the caller. The empty infimum covers a nonunit entry. -/
def contentIndex [MeasurableSpace A] (ambient : Measure A) (i : ι) (v : ι → A) : ℝ≥0∞ :=
  ⨅ _ : IsUnit (v i), ambient (D.multiplierSet v)

private theorem measure_preimage_of_normalized_map {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → X) (s : Set X) (d : ℝ≥0∞) (hf : Measurable f)
    (hs : MeasurableSet s) (hmap : μ.map f = d • μ) (hnorm : μ s = 1) :
    μ (f ⁻¹' s) = d := by
  rw [← Measure.map_apply hf hs, hmap, smul_apply, hnorm, smul_eq_mul, mul_one]

/-- Weigh the ambient multiplier set at a unit coordinate using the return column and
the ambient pushforward law for multiplication by `c`. -/
theorem contentIndex_eq_inv_modulus [MeasurableSpace A] [Fintype ι] (ambient : Measure A) (i : ι)
    {r v : ι → A} (c : Aˣ) (d : ℝ≥0∞) (hi : IsUnit (v i)) (hr : ∀ j, r j ∈ D.integers)
    (hrow : rowSum r v = c.val) (hreturn : ∀ j, c⁻¹.val * v j ∈ D.integers)
    (hm : Measurable (fun a : A ↦ c.val * a)) (hO : MeasurableSet (D.integers : Set A))
    (hmap : ambient.map (fun a : A ↦ c.val * a) = d⁻¹ • ambient) (hnorm : ambient (D.integers : Set A) = 1) :
    D.contentIndex ambient i v = d⁻¹ := by
  rw [contentIndex, iInf_pos hi, (D.multiplierSet_eq_iff_return c hr hrow).2 hreturn]
  exact measure_preimage_of_normalized_map ambient _ _ _ hm hO hmap hnorm

/-- Multiplication on the skew part by the self-adjoint scalar `(c ⋅ star c)⁻¹`. -/
def skewRescale (c : Aˣ) (x : skewAdjoint A) : skewAdjoint A :=
  ⟨((c * star c)⁻¹ : Aˣ).val * x.val, by
    have hs : star ((c * star c)⁻¹ : Aˣ).val = ((c * star c)⁻¹ : Aˣ).val := by
      rw [← Units.coe_star, star_inv, star_mul, star_star]
    change star (_ * x.val) = -(_ * x.val)
    rw [star_mul, skewAdjoint.star_val_eq, hs]
    ring⟩

/-- The skew scaling factor of the inverse norm unit is the modulus of `c`. -/
theorem skew_scale_factor (m : A →* ℝ≥0∞) (c : Aˣ) (hs : m (star c.val) = m c.val) :
    m ((c * star c)⁻¹ : Aˣ).val ^ (-(1 / 2) : ℝ) = m c.val := by
  have h_inv (u : Aˣ) : m u⁻¹.val = (m u.val)⁻¹ :=
    ENNReal.eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
  rw [h_inv (c * star c), Units.val_mul, map_mul, Units.coe_star, hs, ← sq]
  rw [ENNReal.rpow_neg, ENNReal.inv_rpow, inv_inv, one_div]
  exact ENNReal.pow_rpow_inv_natCast (n := 2) (by decide) _

/-- Weigh K using the skew pushforward and the normalization of the integral skew lattice.
Once the content is fixed this calculation is independent of the row and return column. -/
theorem measure_allowedShifts [MeasurableSpace (skewAdjoint A)] (κ : Measure (skewAdjoint A))
    (m : A →* ℝ≥0∞) (c : Aˣ) (hs : m (star c.val) = m c.val)
    (hm : Measurable (skewRescale c)) (hO : MeasurableSet {x : skewAdjoint A | x.val ∈ D.integers})
    (hmap : κ.map (skewRescale c) = m ((c * star c)⁻¹ : Aˣ).val ^ (-(1 / 2) : ℝ) • κ)
    (hnorm : κ {x : skewAdjoint A | x.val ∈ D.integers} = 1) :
    κ (D.allowedShifts c : Set (skewAdjoint A)) = m c.val :=
  (measure_preimage_of_normalized_map κ _ _ _ hm hO hmap hnorm).trans (skew_scale_factor m c hs)

section Average

variable {σ ν : Type*} [Fintype σ] [DecidableEq σ] [Fintype ν]
variable [MeasurableSpace (skewAdjoint A)] [MeasurableSpace (σ → A)] [MeasurableAdd (σ → A)]

/-- On the allowed family, the translated total integrates to its original value times
the weight of that family. This also holds when the weight is zero or infinite. -/
theorem restricted_shift_integral (μ κ : Measure (skewAdjoint A)) (η : Measure (σ → A))
    [η.IsAddRightInvariant] (T : Matrix ν ν A) (b : skewAdjoint A) (u t : A)
    (w' : ν ⊕ σ → A) {c : Aˣ} {r : σ → A} (hr : ∀ j, r j ∈ D.integers)
    (hrow : rowSum r (fun j ↦ w' (.inr j)) = c.val)
    (hK : MeasurableSet (D.allowedShifts c : Set (skewAdjoint A))) :
    (∫⁻ x in D.allowedShifts c, D.totalMass μ η T (b+x) u t w' ∂κ) =
      D.totalMass μ η T b u t w' * κ (D.allowedShifts c : Set (skewAdjoint A)) := by
  calc _ = ∫⁻ _ in D.allowedShifts c, D.totalMass μ η T b u t w' ∂κ :=
        setLIntegral_congr_fun hK fun x hx ↦ (D.totalMass_shift μ η T b x u t w' hr hrow hx).symm
    _ = _ := setLIntegral_const _ _

/-- Dividing the restricted average by its nonzero finite weight and then integrating
over all offsets bounds the mass at the original quadric. -/
theorem totalMass_le_shiftIntegral (μ κ : Measure (skewAdjoint A)) (η : Measure (σ → A))
    [η.IsAddRightInvariant] (T : Matrix ν ν A) (b : skewAdjoint A) (u t : A)
    (w' : ν ⊕ σ → A) {c : Aˣ} {r : σ → A} (hr : ∀ j, r j ∈ D.integers)
    (hrow : rowSum r (fun j ↦ w' (.inr j)) = c.val)
    (hK : MeasurableSet (D.allowedShifts c : Set (skewAdjoint A)))
    (h0 : κ (D.allowedShifts c : Set (skewAdjoint A)) ≠ 0)
    (hfin : κ (D.allowedShifts c : Set (skewAdjoint A)) ≠ ∞) :
    D.totalMass μ η T b u t w' ≤ (κ (D.allowedShifts c : Set (skewAdjoint A)))⁻¹ *
      ∫⁻ x, D.totalMass μ η T (b+x) u t w' ∂κ := by
  let K : Set (skewAdjoint A) := D.allowedShifts c
  calc D.totalMass μ η T b u t w' = (κ K)⁻¹ * (D.totalMass μ η T b u t w' * κ K) := by
        rw [mul_left_comm, ENNReal.inv_mul_cancel h0 hfin, mul_one]
    _ = (κ K)⁻¹ * ∫⁻ x in K, D.totalMass μ η T (b+x) u t w' ∂κ := by
        rw [D.restricted_shift_integral μ κ η T b u t w' hr hrow hK]
    _ ≤ _ := by
      gcongr
      exact Measure.restrict_le_self

end Average
end CleanPeaches.Quadric.ChartData
