/-
The outer integrations follow the community RH proof, m279 (c8c3fcf76daf),
Lib/SiegelWeil/OneVector/StandardQuadrics.lean 291–357. The role of the two
regular coordinates was traced by CLEAN PEACHES Room B. Apache-2.0; see LICENSES/.
-/
module

public import CleanPeaches.UnitBox
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-! # From a regular chart to a bound on the whole box -/

@[expose] public section
noncomputable section

namespace CleanPeaches.Quadric.ChartData

open MeasureTheory Measure Matrix Function Set Fintype
open scoped ENNReal

variable {A : Type*} [MeasurableSpace A]

/-- Volume of a vector is the finite product of the specified one-coordinate measure. -/
abbrev vectorMeasure (ambient : Measure A) (I : Type*) [Fintype I] : Measure (I → A) :=
  Measure.pi (fun _ : I ↦ ambient)

private theorem join_vectors {I J : Type*} [Fintype I] [Fintype J]
    (ambient : Measure A) [SigmaFinite ambient] :
    MeasurePreserving (fun y : (I → A) × (J → A) ↦ y.1 ⊕ᵥ y.2)
      ((vectorMeasure ambient I).prod (vectorMeasure ambient J)) (vectorMeasure ambient (I ⊕ J)) :=
  measurePreserving_sumPiEquivProdPi_symm (fun _ : I ⊕ J ↦ ambient)

private theorem join_pair {I : Type*} [Fintype I] (ambient : Measure A) [SigmaFinite ambient] :
    MeasurePreserving (fun y : A × A × (I → A) ↦ ![y.1,y.2.1] ⊕ᵥ y.2.2)
      (ambient.prod (ambient.prod (vectorMeasure ambient I))) (vectorMeasure ambient (Fin 2 ⊕ I)) := by
  exact ((join_vectors ambient).comp ((measurePreserving_finTwoArrow ambient).symm.prod
    (.id _))).comp (measurePreserving_prodAssoc ambient ambient (vectorMeasure ambient I)).symm

/-- Separate the scalar and the two tail blocks, with the movable row block innermost. -/
private theorem split_integral {I J : Type*} [Fintype I] [Fintype J]
    (ambient : Measure A) [SigmaFinite ambient] {g : A × (I ⊕ J → A) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ p, g p ∂ambient.prod (vectorMeasure ambient (I ⊕ J))) =
      ∫⁻ t, ∫⁻ w', ∫⁻ w, g (t, w ⊕ᵥ w') ∂vectorMeasure ambient I ∂vectorMeasure ambient J ∂ambient := by
  rw [lintegral_prod _ hg.aemeasurable]
  refine lintegral_congr fun t ↦ ?_
  have ht : Measurable fun y : I ⊕ J → A ↦ g (t,y) := hg.comp (measurable_const.prodMk measurable_id)
  rw [← (join_vectors ambient).lintegral_comp ht]
  exact lintegral_prod_symm' _ (ht.comp (join_vectors ambient).measurable)

variable [CommRing A] [StarRing A] (D : ChartData A)
variable {ι σ ν : Type*} [Fintype ι]

/-- The ambient point on which the box detector operates, with scalar, tail and skew input. -/
def chartPoint (T : Matrix ι ι A) (b : skewAdjoint A) (z : (A × (ι → A)) × skewAdjoint A) :=
  D.flatChart T b z.1.1 z.1.2 z.2

/-- The image of the product measure through the chart for b, defined at every matrix. -/
def chartMeasure (ambient : Measure A) (κ : Measure (skewAdjoint A)) (T : Matrix ι ι A)
    (b : skewAdjoint A) : Measure (Fin 2 ⊕ ι → A) :=
  ((ambient.prod (vectorMeasure ambient ι)).prod κ).map (D.chartPoint T b)

variable [MeasurableMul₂ A] [MeasurableAdd₂ A] [MeasurableSub₂ A]

theorem measurable_chartPoint (T : Matrix ι ι A) (b : skewAdjoint A)
    (hstar : Measurable (star : A → A)) (hinv : Measurable (Ring.inverse : A → A)) :
    Measurable (D.chartPoint T b) := by
  let Z := (A × (ι → A)) × skewAdjoint A
  have ht : Measurable (fun p : Z ↦ p.1.1) := measurable_fst.comp measurable_fst
  have hv j : Measurable (fun p : Z ↦ p.1.2 j) :=
    (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)
  have hq : Measurable (fun p : Z ↦ star p.1.2 ⬝ᵥ T *ᵥ p.1.2) := by
    apply Finset.measurable_fun_sum Finset.univ
    intro j _
    apply (hstar.comp (hv j)).mul
    exact Finset.measurable_fun_sum Finset.univ fun k _ ↦ (hv k).const_mul (T j k)
  apply Measurable.of_eval
  rintro (j | j)
  · fin_cases j
    · exact ((((hinv.comp (hstar.comp ht)).mul_const D.element).mul
        (measurable_const.sub hq)).add (ht.mul (measurable_subtypeVal.comp measurable_snd)))
    · exact ht
  · exact hv j

omit [MeasurableAdd₂ A] [MeasurableSub₂ A] in
/-- The infinite branch at a nonunit and the multiplier-volume branch together are measurable. -/
theorem measurable_contentIndex (ambient : Measure A) [SFinite ambient] (i : ι)
    (hO : MeasurableSet (D.integers : Set A)) (hU : MeasurableSet {a : A | IsUnit a}) :
    Measurable (D.contentIndex ambient i) := by
  classical
  unfold contentIndex
  simp_rw [iInf_eq_if]
  have htest : MeasurableSet {z : A × (ι → A) | ∀ j, z.1 * z.2 j ∈ D.integers} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j ↦ hO.preimage (measurable_fst.mul
      ((measurable_pi_apply j).comp measurable_snd))
  exact .ite (hU.preimage (measurable_pi_apply i)) (measurable_measure_prodMk_right htest) measurable_const

namespace Measures

variable {D} (V : D.Measures)

/-- Concrete measurements and regularity needed in passing from the fixed chart to the box.
Each entry can be supplied independently by the ring and its chosen measures. -/
structure BoxInputs (V : D.Measures) : Prop where
  integers_measurable : MeasurableSet (D.integers : Set A)
  units_measurable : MeasurableSet {a : A | IsUnit a}
  measurable_star : Measurable (star : A → A)
  measurable_inverse : Measurable (Ring.inverse : A → A)
  almostEverywhere_unit : ∀ᵐ a ∂V.ambient, IsUnit a
  integers_volume : V.ambient (D.integers : Set A) = 1
  skew_integers_volume : V.skew {a : skewAdjoint A | a.val ∈ D.integers} = 1

variable [Fintype σ] [DecidableEq σ] [Fintype ν] [SigmaFinite V.ambient] [SFinite V.skew]
variable [V.ambient.IsAddRightInvariant]

/-- The row bound on regular inputs controls the chart measure of the full box.
Only the integral of the paired content over the ordinary box remains. -/
theorem chartBox_le_weightedBox (P : V.BoxInputs) (T : Matrix ν ν A) (b : skewAdjoint A) (u : A)
    (i : σ) (rows : ∀ v : σ → A, IsUnit (v i) → D.HasSignedContent v)
    (hb : MeasurePreserving (fun a ↦ b + a) V.skew V.skew) :
    D.chartMeasure V.ambient V.skew (hyperbolicGram σ T) b (D.box u) ≤
      ∫⁻ x in D.box u, D.contentIndex V.ambient i (fun j : σ ↦ x (.inr (.inr (.inr j))))
        ∂vectorMeasure V.ambient (Fin 2 ⊕ σ ⊕ ν ⊕ σ) := by
  classical
  let H := hyperbolicGram σ T
  let S := D.box (ι := Fin 2 ⊕ σ ⊕ ν ⊕ σ) u
  let ind : (Fin 2 ⊕ σ ⊕ ν ⊕ σ → A) → ℝ≥0∞ := S.indicator 1
  have hS : MeasurableSet S := D.measurableSet_box u P.integers_measurable
  have hi : Measurable ind := measurable_one.indicator hS
  let F (p : A × (σ ⊕ ν ⊕ σ → A)) := ∫⁻ a, ind (D.chartPoint H b (p,a)) ∂V.skew
  have hchart := D.measurable_chartPoint H b P.measurable_star P.measurable_inverse
  have hF : Measurable F := (hi.comp hchart).lintegral_prod_right'
  let W (x : Fin 2 ⊕ σ ⊕ ν ⊕ σ → A) :=
    D.contentIndex V.ambient i (fun j : σ ↦ x (.inr (.inr (.inr j))))
  have hW : Measurable W := (D.measurable_contentIndex V.ambient i P.integers_measurable
    P.units_measurable).comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
  let Φ (x : Fin 2 ⊕ σ ⊕ ν ⊕ σ → A) := ind x * W x
  have hΦ : Measurable Φ := hi.mul hW
  let M (p : A × (σ ⊕ ν ⊕ σ → A)) := ∫⁻ s, Φ (![s,p.1] ⊕ᵥ p.2) ∂V.ambient
  have hpair := hΦ.comp (join_pair V.ambient).measurable
  have hM : Measurable M := hpair.lintegral_prod_left'
  have hleft : D.chartMeasure V.ambient V.skew H b S =
      ∫⁻ p, F p ∂V.ambient.prod (vectorMeasure V.ambient (σ ⊕ ν ⊕ σ)) := by
    rw [← lintegral_indicator_one hS, chartMeasure, lintegral_map hi hchart]
    exact lintegral_prod (fun z ↦ ind (D.chartPoint H b z)) (hi.comp hchart).aemeasurable
  have hright : (∫⁻ p, M p ∂V.ambient.prod (vectorMeasure V.ambient (σ ⊕ ν ⊕ σ))) =
      ∫⁻ x in S, W x ∂vectorMeasure V.ambient (Fin 2 ⊕ σ ⊕ ν ⊕ σ) := by
    calc _ = ∫⁻ z : A × A × (σ ⊕ ν ⊕ σ → A), Φ (![z.1,z.2.1] ⊕ᵥ z.2.2)
            ∂V.ambient.prod (V.ambient.prod (vectorMeasure V.ambient (σ ⊕ ν ⊕ σ))) :=
              (lintegral_prod_symm' _ hpair).symm
      _ = ∫⁻ x, Φ x ∂vectorMeasure V.ambient (Fin 2 ⊕ σ ⊕ ν ⊕ σ) :=
            (join_pair V.ambient).lintegral_comp hΦ
      _ = _ := by
        rw [← lintegral_indicator hS]
        apply lintegral_congr
        intro x
        by_cases hx : x ∈ S <;> simp [Φ, ind, hx]
  rw [hleft, ← hright, split_integral V.ambient hF, split_integral V.ambient hM]
  apply lintegral_mono_ae
  filter_upwards [P.almostEverywhere_unit] with z hz
  obtain ⟨t, rfl⟩ := hz
  apply lintegral_mono_ae
  have htail : ∀ᵐ w' ∂vectorMeasure V.ambient (ν ⊕ σ), IsUnit (w' (.inr i)) :=
    (Measure.quasiMeasurePreserving_eval (fun _ : ν ⊕ σ ↦ V.ambient) (.inr i)).ae
      P.almostEverywhere_unit
  filter_upwards [htail] with w' hw
  obtain ⟨c,r,hr,hrow,hret⟩ := rows (fun j ↦ w' (.inr j)) hw
  exact V.fixedQuadric_box_le (vectorMeasure V.ambient σ) T b u t w' i hw hr hrow hret
    P.integers_measurable P.measurable_star P.integers_volume P.skew_integers_volume hb

/-- Complete coordinate-box estimate at the exponent earned by the selected dimension.
The ideal series and the scalar law carry the two numerical factors. -/
theorem chartBox_le_idealSeries (P : V.BoxInputs) (T : Matrix ν ν A) (b : skewAdjoint A) (u : Aˣ)
    (i : σ) (rows : ∀ v : σ → A, IsUnit (v i) → D.HasSignedContent v)
    (principal : D.HasPrincipalIndices V.modulus)
    (hb : MeasurePreserving (fun a ↦ b + a) V.skew V.skew) :
    D.chartMeasure V.ambient V.skew (hyperbolicGram σ T) b (D.box u.val) ≤
      idealSeries D.integers (Fintype.card σ - 1) *
        (V.modulus u.val)⁻¹ ^ (2 * Fintype.card σ + Fintype.card ν + 1) := by
  classical
  let axes : (Fin 2 ⊕ σ ⊕ ν) ⊕ σ ≃ Fin 2 ⊕ σ ⊕ ν ⊕ σ :=
    (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) (Equiv.sumAssoc _ _ _))
  let j (k : σ) := axes (.inr k)
  have regular : ∀ᵐ x ∂vectorMeasure V.ambient (Fin 2 ⊕ σ ⊕ ν ⊕ σ),
      x ∈ D.box 1 → IsUnit (x (j i)) :=
    ((Measure.quasiMeasurePreserving_eval _ (j i)).ae P.almostEverywhere_unit).mono
      fun _ hx _ ↦ hx
  have unit := D.unitBox_content_le V.ambient axes i V.modulus V.ambient_map P.integers_measurable
    P.integers_volume regular (fun v _ hv ↦ rows v hv) principal
  let d := (V.modulus u.val)⁻¹
  have d₀ : d ≠ 0 := by simpa [d] using (V.modulus_bounds u).2
  have dfin : d ≠ ∞ := by simpa [d] using (V.modulus_bounds u).1
  have scale := D.content_box_scale V.ambient u d d₀ dfin (V.ambient_map u) j i P.integers_measurable
  have degree : card (Fin 2 ⊕ σ ⊕ ν ⊕ σ) - 1 = 2 * card σ + card ν + 1 := by
    simp only [card_sum, card_fin]
    omega
  rw [degree] at scale
  apply (V.chartBox_le_weightedBox P T b u.val i rows hb).trans
  exact scale.le.trans ((mul_le_mul_right unit _).trans_eq (mul_comm _ _))

end Measures

end CleanPeaches.Quadric.ChartData
