/-
The comparison at a fixed regular coordinate comes from the readable community RH proof,
m279 (c8c3fcf76daf), Lib/SiegelWeil/OneVector/StandardQuadrics.lean 195–279.
The order exchange was also identified in the CLEAN PEACHES Room B handoff.
Here the ambient observer reads membership of the point. Apache-2.0; see LICENSES/.
-/
module

public import CleanPeaches.RegularChart
import Mathlib.Tactic

/-! # The box bound on a single quadric -/

@[expose] public section
noncomputable section

namespace CleanPeaches.Quadric.ChartData

open MeasureTheory Measure Matrix Function Set
open scoped ENNReal Classical

variable {A σ ν ι : Type*} [CommRing A] [StarRing A] (D : ChartData A)

/-- The ambient detector with only the first coordinate free. -/
def sectionReading (u t : A) (w : ι → A) (s : A) : ℝ≥0∞ :=
  (D.box u).indicator 1 (![s,t] ⊕ᵥ w)

/-- Once the fixed coordinates pass, the free coordinate is the only remaining box test. -/
theorem sectionReading_eq (u t : A) (w : ι → A) :
    D.sectionReading u t w = if u * t ∈ D.integers ∧ ∀ j, u * w j ∈ D.integers then
      ({s : A | u * s ∈ D.integers}.indicator 1) else 0 := by
  classical
  funext s
  have hbox : (![s,t] ⊕ᵥ w) ∈ D.box u ↔ u * s ∈ D.integers ∧
      (u * t ∈ D.integers ∧ ∀ j, u * w j ∈ D.integers) := by
    simp [box, Fin.forall_fin_two, and_assoc]
  by_cases h : u * t ∈ D.integers ∧ ∀ j, u * w j ∈ D.integers <;>
    simp [sectionReading, Set.indicator_apply, hbox, h]

variable [MeasurableSpace A] [MeasurableMul A]

theorem measurableSet_box [Countable ι] (u : A) (hO : MeasurableSet (D.integers : Set A)) :
    MeasurableSet (D.box (ι := ι) u) := by
  change MeasurableSet {w : ι → A | ∀ j, u * w j ∈ D.integers}
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j ↦ hO.preimage ((measurable_const_mul u).comp (measurable_pi_apply j))

theorem measurable_sectionReading (u t : A) (w : ι → A)
    (hO : MeasurableSet (D.integers : Set A)) : Measurable (D.sectionReading u t w) := by
  rw [D.sectionReading_eq]
  split_ifs
  · exact measurable_one.indicator (hO.preimage (measurable_const_mul u))
  · exact measurable_const

namespace Measures

variable {D} (V : D.Measures)

/-- Integrating both skew coordinates recovers the ambient box section, for any fixed
matrix and any fixed tail. An observer who also reads the form label needs its value at that tail. -/
theorem lintegral_fibreMass [SFinite V.skew] [MeasurableAdd A] [V.ambient.IsAddRightInvariant]
    [Fintype σ] [DecidableEq σ] [Fintype ν] (T : Matrix ν ν A) (u : A) (t : Aˣ)
    (w' : ν ⊕ σ → A) (w : σ → A) (hO : MeasurableSet (D.integers : Set A)) :
    (∫⁻ β, D.fibreMass V.skew T β u t.val w' w ∂V.skew) =
      ∫⁻ s, D.sectionReading u t.val (w ⊕ᵥ w') s ∂V.ambient :=
  V.lintegral_regularCoordinate t (star (w ⊕ᵥ w') ⬝ᵥ hyperbolicGram σ T *ᵥ (w ⊕ᵥ w'))
    (D.measurable_sectionReading u t.val (w ⊕ᵥ w') hO)

/-- A unit scale and a normalized ambient integer lattice give the absolute mass of the
ambient section when the tail passes. A failed fixed coordinate makes the whole mass zero. -/
theorem ambient_section_mass (u : Aˣ) (t : A) (w : ι → A)
    (hO : MeasurableSet (D.integers : Set A)) (hA : V.ambient (D.integers : Set A) = 1) :
    (∫⁻ s, D.sectionReading u.val t w s ∂V.ambient) =
      if u.val * t ∈ D.integers ∧ ∀ j, u.val * w j ∈ D.integers then
        (V.modulus u.val)⁻¹ else 0 := by
  rw [D.sectionReading_eq]
  split_ifs
  · change (∫⁻ s, (((u.val * ·) ⁻¹' (D.integers : Set A)).indicator 1) s ∂V.ambient) = _
    rw [lintegral_indicator_one (hO.preimage (measurable_const_mul u.val))]
    change V.ambient ((u.val * ·) ⁻¹' (D.integers : Set A)) = _
    rw [← Measure.map_apply (measurable_const_mul _) hO, V.ambient_map, smul_apply, hA,
      smul_eq_mul, mul_one]
  · simp

/-- After integrating over all quadric parameters, a unit-scaled section costs exactly
the inverse modulus when every fixed coordinate passes, and zero otherwise. -/
theorem complete_section_mass [SFinite V.skew] [MeasurableAdd A] [V.ambient.IsAddRightInvariant]
    [Fintype σ] [DecidableEq σ] [Fintype ν] (T : Matrix ν ν A) (u t : Aˣ)
    (w' : ν ⊕ σ → A) (w : σ → A) (hO : MeasurableSet (D.integers : Set A))
    (hA : V.ambient (D.integers : Set A) = 1) :
    (∫⁻ β, D.fibreMass V.skew T β u.val t.val w' w ∂V.skew) =
      if u.val * t.val ∈ D.integers ∧ ∀ j, u.val * (w ⊕ᵥ w') j ∈ D.integers
        then (V.modulus u.val)⁻¹ else 0 := by
  rw [V.lintegral_fibreMass T u.val t w' w hO, V.ambient_section_mass u t.val (w ⊕ᵥ w') hO hA]
  split_ifs <;> rfl

end Measures

section Joint

variable [Fintype σ] [DecidableEq σ] [Fintype ν] [MeasurableAdd₂ A]

private theorem measurable_tail_form (T : Matrix ν ν A) (w' : ν ⊕ σ → A)
    (hstar : Measurable (star : A → A)) :
    Measurable fun w : σ → A ↦ star (w ⊕ᵥ w') ⬝ᵥ hyperbolicGram σ T *ᵥ (w ⊕ᵥ w') := by
  simp_rw [hyperbolic_value]
  have h₁ : Measurable fun w : σ → A ↦ star w ⬝ᵥ (fun j ↦ w' (.inr j)) :=
    Finset.measurable_fun_sum Finset.univ fun j _ ↦ (hstar.comp (measurable_pi_apply j)).mul_const _
  have h₂ : Measurable fun w : σ → A ↦ star (fun j ↦ w' (.inr j)) ⬝ᵥ w :=
    Finset.measurable_fun_sum Finset.univ fun j _ ↦ (measurable_pi_apply j).const_mul _
  exact (h₁.add h₂).add_const _

/-- Joint measurability of the box reading at variable offset, outer coordinate and fibre
coordinate. The frozen tail and the unit chart coordinate are fixed parameters. -/
theorem measurable_boxReading [MeasurableSub₂ A] (T : Matrix ν ν A) (u : A) (t : Aˣ) (w' : ν ⊕ σ → A)
    (hO : MeasurableSet (D.integers : Set A)) (hstar : Measurable (star : A → A)) :
    Measurable (fun z : (skewAdjoint A × (σ → A)) × skewAdjoint A ↦
      D.boxReading T z.1.1 u t.val w' z.1.2 z.2) := by
  apply (measurable_one.indicator (D.measurableSet_box u hO)).comp
  apply Measurable.of_eval
  intro i
  rcases i with j | (j | k)
  · fin_cases j
    · have hw : Measurable (fun z : (skewAdjoint A × (σ → A)) × skewAdjoint A ↦ z.1.2) :=
        measurable_snd.comp measurable_fst
      have hq := (measurable_tail_form T w' hstar).comp hw
      change Measurable fun z : (skewAdjoint A × (σ → A)) × skewAdjoint A ↦
        Ring.inverse (star t.val) * D.element *
        (D.skewCoeff.val * z.1.1.val - star (z.1.2 ⊕ᵥ w') ⬝ᵥ
          hyperbolicGram σ T *ᵥ (z.1.2 ⊕ᵥ w')) + t.val * z.2.val
      exact ((((measurable_subtypeVal.comp (measurable_fst.comp measurable_fst)).const_mul
        D.skewCoeff.val).sub hq).const_mul _).add
          ((measurable_subtypeVal.comp measurable_snd).const_mul t.val)
    · exact measurable_const
  · exact (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)
  · exact measurable_const

end Joint

/-- Tonelli swaps the two integrations. Removing the one fixed translation then spends
its measure-preservation on the skew variable. -/
private theorem swap_translated {B W : Type*} [Add B] [MeasurableSpace B] [MeasurableSpace W]
    (κ : Measure B) (η : Measure W) [SFinite κ] [SFinite η] (F : B → W → ℝ≥0∞) (b : B)
    (hF : Measurable (uncurry F)) (hb : MeasurePreserving (fun x : B ↦ b + x) κ κ) :
    (∫⁻ x, ∫⁻ w, F (b+x) w ∂η ∂κ) = ∫⁻ w, ∫⁻ β, F β w ∂κ ∂η := by
  have hm : Measurable (fun p : B × W ↦ (b + p.1, p.2)) :=
    (hb.measurable.comp measurable_fst).prodMk measurable_snd
  have hxy : AEMeasurable (uncurry fun x w ↦ F (b+x) w) (κ.prod η) := (hF.comp hm).aemeasurable
  calc _ = ∫⁻ w, ∫⁻ x, F (b+x) w ∂κ ∂η := lintegral_lintegral_swap hxy
    _ = _ := lintegral_congr fun w ↦ hb.lintegral_comp (hF.comp (measurable_id.prodMk measurable_const))

namespace Measures

variable {D} (V : D.Measures) [SFinite V.skew]
variable [Fintype σ] [DecidableEq σ] [Fintype ν] [MeasurableAdd₂ A] [MeasurableSub₂ A]

/-- The integral on a fixed quadric is at most the ambient box integral weighted by the
content index of the paired tail. The return column is used to price the coefficient.
Only preservation of the particular skew translation by `b` is required here. -/
theorem fixedQuadric_box_le [V.ambient.IsAddRightInvariant] (η : Measure (σ → A))
    [SFinite η] [η.IsAddRightInvariant] (T : Matrix ν ν A) (b : skewAdjoint A) (u : A)
    (t : Aˣ) (w' : ν ⊕ σ → A) (i : σ) {c : Aˣ} {r : σ → A}
    (hi : IsUnit (w' (.inr i))) (hr : ∀ j, r j ∈ D.integers)
    (hrow : rowSum r (fun j ↦ w' (.inr j)) = c.val)
    (hreturn : ∀ j, c⁻¹.val * w' (.inr j) ∈ D.integers)
    (hO : MeasurableSet (D.integers : Set A)) (hstar : Measurable (star : A → A))
    (hA : V.ambient (D.integers : Set A) = 1)
    (hB : V.skew {x : skewAdjoint A | x.val ∈ D.integers} = 1)
    (hb : MeasurePreserving (fun x : skewAdjoint A ↦ b + x) V.skew V.skew) :
    D.totalMass V.skew η T b u t.val w' ≤
      ∫⁻ w, ∫⁻ s, D.sectionReading u t.val (w ⊕ᵥ w') s *
        D.contentIndex V.ambient i (fun j ↦ w' (.inr j)) ∂V.ambient ∂η := by
  let F := fun β w ↦ D.fibreMass V.skew T β u t.val w' w
  let weight := D.contentIndex V.ambient i (fun j ↦ w' (.inr j))
  let K : Set (skewAdjoint A) := D.allowedShifts c
  have hW : weight = (V.modulus c.val)⁻¹ :=
    D.contentIndex_eq_inv_modulus V.ambient i c _ hi hr hrow hreturn (measurable_const_mul _)
      hO (V.ambient_map c) hA
  have hrescale : Measurable (skewRescale c) := by unfold skewRescale; fun_prop
  have hskewO : MeasurableSet {x : skewAdjoint A | x.val ∈ D.integers} :=
    hO.preimage measurable_subtypeVal
  have hK : MeasurableSet K := hskewO.preimage hrescale
  have hmass : V.skew K = V.modulus c.val := by
    apply D.measure_allowedShifts V.skew V.modulus c (V.modulus_star c) hrescale hskewO _ hB
    rw [skew_scale_factor V.modulus c (V.modulus_star c)]
    exact V.map_skewRescale c
  have hd := V.modulus_bounds c
  have hfin : weight ≠ ∞ := by rw [hW]; simpa using hd.1
  have hF : Measurable (uncurry F) :=
    (D.measurable_boxReading T u t w' hO hstar).lintegral_prod_right'
  have hexchange : (∫⁻ x, ∫⁻ w, F (b+x) w ∂η ∂V.skew) =
      ∫⁻ w, ∫⁻ β, F β w ∂V.skew ∂η := swap_translated V.skew η F b hF hb
  calc D.totalMass V.skew η T b u t.val w'
      ≤ (V.skew K)⁻¹ * ∫⁻ x, ∫⁻ w, F (b+x) w ∂η ∂V.skew :=
        D.totalMass_le_shiftIntegral V.skew V.skew η T b u t.val w' hr hrow hK
          (hmass.trans_ne hd.1) (hmass.trans_ne hd.2)
    _ = weight * ∫⁻ w, ∫⁻ β, F β w ∂V.skew ∂η := by rw [hmass, hW, hexchange]
    _ = _ := by
      rw [← lintegral_const_mul' _ _ hfin]
      refine lintegral_congr fun w ↦ ?_
      rw [lintegral_mul_const' _ _ hfin, mul_comm weight]
      exact congrArg (· * weight) (V.lintegral_fibreMass T u t w' w hO)

end Measures
end CleanPeaches.Quadric.ChartData
