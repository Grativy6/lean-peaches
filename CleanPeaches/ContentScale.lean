/-
Adapted to the identity-matrix caller of the m279 community RH proof,
Lib/SiegelWeil/OneVector/FinitePlaceDensity.lean 248–298. This separates unit
scaling from the arithmetic estimate at scale one. Apache-2.0; see LICENSES/.
-/
module

public import CleanPeaches.FixedQuadric
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic

/-! # One power of scale from the content reading -/

@[expose] public section
noncomputable section

namespace CleanPeaches.Quadric.ChartData

open MeasureTheory Measure Set
open scoped ENNReal

variable {A I J : Type*} [CommRing A] [StarRing A] (D : ChartData A)

/-- Multiplying every entry changes which scalar the multiplier test sees. -/
theorem multiplierSet_scale (u : A) (v : J → A) :
    D.multiplierSet (fun j ↦ u * v j) = (u * ·) ⁻¹' D.multiplierSet v := by
  ext a
  simp only [multiplierSet, mem_ofPred_eq, mem_preimage, mul_left_comm, mul_assoc]

variable [MeasurableSpace A] [MeasurableMul A]

/-- The content reading has degree minus one under simultaneous unit scaling. This
holds also on the infinite branch of the index when the chosen coordinate is a nonunit. -/
theorem contentIndex_scale [Countable J] (ambient : Measure A) (u : Aˣ) (d : ℝ≥0∞) (hd₀ : d ≠ 0)
    (hmap : ambient.map (u.val * ·) = d • ambient) (i : J) (v : J → A)
    (hO : MeasurableSet (D.integers : Set A)) :
    D.contentIndex ambient i (fun j ↦ u.val * v j) = d * D.contentIndex ambient i v := by
  have hU : IsUnit (u.val * v i) ↔ IsUnit (v i) := by simp [IsUnit.mul_iff]
  by_cases hi : IsUnit (v i)
  · have hM : MeasurableSet (D.multiplierSet v) := by
      change MeasurableSet {a : A | ∀ j, a * v j ∈ D.integers}
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j ↦ hO.preimage (measurable_mul_const (v j))
    rw [contentIndex, iInf_pos (hU.2 hi), contentIndex, iInf_pos hi, D.multiplierSet_scale,
      ← Measure.map_apply (measurable_const_mul _) hM, hmap, smul_apply, smul_eq_mul]
  · have hn : ¬IsUnit (u.val * v i) := fun f ↦ hi (hU.1 f)
    simp [contentIndex, hi, hn, hd₀]

/-- Simultaneous unit scaling is a measurable equivalence, with inverse given coordinatewise. -/
def scaleCoordinates (u : Aˣ) : (I → A) ≃ᵐ (I → A) where
  toFun w i := u.val * w i
  invFun w i := u⁻¹.val * w i
  left_inv w := funext fun i ↦ by simp [← mul_assoc]
  right_inv w := funext fun i ↦ by simp [← mul_assoc]
  measurable_toFun := Measurable.of_eval fun i ↦ (measurable_pi_apply i).const_mul _
  measurable_invFun := Measurable.of_eval fun i ↦ (measurable_pi_apply i).const_mul _

omit [StarRing A] in
/-- The product of n copies contributes n copies of the scalar pushforward factor. -/
theorem map_scaleCoordinates [Fintype I] (ambient : Measure A) [SigmaFinite ambient] (u : Aˣ)
    (d : ℝ≥0∞) (hd : d ≠ ∞) (hmap : ambient.map (u.val * ·) = d • ambient) :
    (Measure.pi (fun _ : I ↦ ambient)).map (scaleCoordinates u) =
      d ^ Fintype.card I • Measure.pi (fun _ : I ↦ ambient) := by
  have : SigmaFinite (d • ambient) := by
    rw [← ENNReal.coe_toNNReal hd, Measure.coe_nnreal_smul]
    infer_instance
  have : SigmaFinite (ambient.map (u.val * ·)) := by rwa [hmap]
  have h := Measure.pi_map_pi (μ := fun _ : I ↦ ambient) (f := fun _ : I ↦ (u.val * ·))
    (fun _ ↦ (measurable_const_mul u.val).aemeasurable)
  change (Measure.pi (fun _ : I ↦ ambient)).map (fun w i ↦ u.val * w i) = _
  rw [h, hmap]
  apply Measure.pi_eq
  intro s _
  simp [smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

/-- The full box costs one power per coordinate. The paired content gives one power
back. All arithmetic about the unit box stays on the right as a single integral. -/
theorem content_box_scale [Fintype I] [Countable J] (ambient : Measure A) [SigmaFinite ambient]
    (u : Aˣ) (d : ℝ≥0∞) (hd₀ : d ≠ 0) (hd : d ≠ ∞) (hmap : ambient.map (u.val * ·) = d • ambient)
    (coord : J → I) (i : J) (hO : MeasurableSet (D.integers : Set A)) :
    (∫⁻ x in D.box u.val, D.contentIndex ambient i (fun j ↦ x (coord j))
      ∂Measure.pi (fun _ : I ↦ ambient)) =
      d ^ (Fintype.card I - 1) *
        ∫⁻ x in D.box 1, D.contentIndex ambient i (fun j ↦ x (coord j))
          ∂Measure.pi (fun _ : I ↦ ambient) := by
  let μ := Measure.pi (fun _ : I ↦ ambient)
  let W (x : I → A) := D.contentIndex ambient i (fun j ↦ x (coord j))
  let e : (I → A) ≃ᵐ (I → A) := scaleCoordinates u
  have hb (v : A) : MeasurableSet (D.box (ι := I) v) := D.measurableSet_box v hO
  have hmove (x : I → A) :
      (D.box 1).indicator W (e x) = d * (D.box u.val).indicator W x := by
    have he : e x ∈ D.box 1 ↔ x ∈ D.box u.val := by simp [e, scaleCoordinates, box]
    by_cases hx : x ∈ D.box u.val
    · rw [Set.indicator_of_mem (he.2 hx), Set.indicator_of_mem hx]
      exact D.contentIndex_scale ambient u d hd₀ hmap i (fun j ↦ x (coord j)) hO
    · rw [Set.indicator_of_notMem (fun h ↦ hx (he.1 h)), Set.indicator_of_notMem hx, mul_zero]
  have h := lintegral_map_equiv (μ := μ) ((D.box 1).indicator W) e
  change (∫⁻ x, (D.box 1).indicator W x ∂μ.map (scaleCoordinates u)) = _ at h
  rw [map_scaleCoordinates ambient u d hd hmap, lintegral_smul_measure, smul_eq_mul,
    lintegral_indicator (hb 1)] at h
  simp_rw [hmove] at h
  rw [lintegral_const_mul' d _ hd, lintegral_indicator (hb u.val)] at h
  have hcard : Fintype.card I - 1 + 1 = Fintype.card I := by
    have := Fintype.card_pos_iff.mpr (show Nonempty I from ⟨coord i⟩)
    omega
  have hpow : d ^ Fintype.card I = d * d ^ (Fintype.card I - 1) := by
    calc _ = d ^ (Fintype.card I - 1 + 1) := congrArg (d ^ ·) hcard.symm
      _ = _ := by rw [pow_succ, mul_comm]
  change (∫⁻ x in D.box u.val, W x ∂μ) = d ^ _ * ∫⁻ x in D.box 1, W x ∂μ
  calc _ = d⁻¹ * (d * ∫⁻ x in D.box u.val, W x ∂μ) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hd₀ hd, one_mul]
    _ = _ := by rw [← h, hpow, mul_assoc d, ← mul_assoc, ENNReal.inv_mul_cancel hd₀ hd, one_mul]

end CleanPeaches.Quadric.ChartData
