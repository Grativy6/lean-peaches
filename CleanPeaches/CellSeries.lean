module

public import CleanPeaches.ZetaBridge
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! # Exact arithmetic cost of all reciprocal cells -/

@[expose] public section
noncomputable section
namespace CleanPeaches

open Set MeasureTheory

/-- Cell i has positive integer address i+1. -/
def reciprocalCell (i : ℕ) : Set ℝ := Ioc (1 / ((i : ℝ) + 2)) (1 / ((i : ℝ) + 1))

private lemma cell_subset (i : ℕ) : reciprocalCell i ⊆ Ioc (0 : ℝ) 1 := by
  apply Ioc_subset_Ioc (by positivity)
  apply (div_le_iff₀ (by positivity)).mpr
  simp

private lemma cell_width (i : ℕ) :
    cellMeasure.real (reciprocalCell i) = 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) := by
  have ordered : 1 / ((i : ℝ) + 2) ≤ 1 / ((i : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have sub : Ioc (1 / ((i : ℝ) + 2)) (1 / ((i : ℝ) + 1)) ⊆ Ioc (0 : ℝ) 1 := cell_subset i
  unfold reciprocalCell
  rw [measureReal_restrict_apply measurableSet_Ioc, inter_eq_left.mpr sub,
    Real.volume_real_Ioc_of_le ordered]
  field_simp
  ring

theorem mem_reciprocalCell_iff {i : ℕ} {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    x ∈ reciprocalCell i ↔ ⌊x⁻¹⌋₊ = i + 1 := by
  change 1 / ((i : ℝ) + 2) < x ∧ x ≤ 1 / ((i : ℝ) + 1) ↔ _
  rw [Nat.floor_eq_iff (inv_nonneg.mpr hx.1.le), ← one_div x,
    le_div_iff₀ hx.1, div_lt_iff₀ hx.1, div_lt_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  push_cast
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> nlinarith

private lemma cell_cover : (⋃ i : ℕ, reciprocalCell i) = Ioc 0 1 := by
  apply Subset.antisymm (iUnion_subset cell_subset)
  intro x hx
  have pos : 0 < ⌊x⁻¹⌋₊ := Nat.floor_pos.mpr ((one_le_inv₀ hx.1).mpr hx.2)
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  exact mem_iUnion.mpr ⟨i, (mem_reciprocalCell_iff hx).2 hi⟩

private lemma cell_disjoint : Pairwise (Function.onFun Disjoint reciprocalCell) := by
  intro i j different
  apply Set.disjoint_left.mpr
  intro x hi hj
  have hx := cell_subset i hi
  have h₁ := (mem_reciprocalCell_iff hx).1 hi
  have h₂ := (mem_reciprocalCell_iff hx).1 hj
  omega

namespace ResidueRow

/-- Rational squared discrepancy at positive address i+1 times the exact cell length. -/
def cellCharge (r : ResidueRow) (i : ℕ) : ℚ :=
  (1 - r.value (i + 1)) ^ 2 / (((i : ℚ) + 1) * ((i : ℚ) + 2))

private theorem cell_integral (r : ResidueRow) (i : ℕ) :
    (∫ x in reciprocalCell i, ‖(cellConstant - r.vector) x‖ ^ 2 ∂cellMeasure) =
      (r.cellCharge i : ℝ) := by
  have eq : (fun x : ℝ ↦ ‖(cellConstant - r.vector) x‖ ^ 2) =ᵐ[cellMeasure.restrict (reciprocalCell i)]
      fun _ ↦ (1 - (r.value (i + 1) : ℝ)) ^ 2 := by
    filter_upwards [ae_restrict_of_ae r.residual_ae,
      ae_restrict_mem (μ := cellMeasure) (measurableSet_Ioc (a := 1 / ((i : ℝ) + 2))
        (b := 1 / ((i : ℝ) + 1)))] with x hr hcell
    have address := (mem_reciprocalCell_iff (cell_subset i hcell)).1 hcell
    rw [hr, address, show (1 : ℂ) - (r.value (i + 1) : ℂ) = ((1 - r.value (i + 1) : ℚ) : ℂ) by simp,
      Complex.norm_ratCast, sq_abs]
    simp
  rw [integral_congr_ae eq, setIntegral_const, cell_width, smul_eq_mul]
  simp [cellCharge, div_eq_inv_mul, mul_comm]

/-- Summing the rational charges is exactly the physical L² energy on (0,1]. -/
theorem hasSum_cellCharges (r : ResidueRow) :
    HasSum (fun i : ℕ ↦ (r.cellCharge i : ℝ)) r.energy := by
  have hi := (memLp_two_iff_integrable_sq_norm
    (Lp.aestronglyMeasurable (cellConstant - r.vector))).mp (Lp.memLp _)
  have hs := hasSum_integral_iUnion (s := reciprocalCell) (fun _ ↦ measurableSet_Ioc)
    cell_disjoint hi.integrableOn
  have target : (∫ x in ⋃ i, reciprocalCell i, ‖(cellConstant - r.vector) x‖ ^ 2 ∂cellMeasure)
      = r.energy := by
    rw [cell_cover, energy, norm_sq_cells]
    change (∫ x, _ ∂(volume.restrict (Ioc (0 : ℝ) 1)).restrict (Ioc 0 1)) = _
    rw [Measure.restrict_restrict_of_subset (Subset.rfl)]
  rw [target] at hs
  exact hs.congr_fun (fun i ↦ (r.cell_integral i).symm)

end ResidueRow

open Finset Filter
open scoped Topology

/-- A signed cell series with a lower envelope loses at most B/(K+1) after its first K entries. -/
theorem tail_lower {f : ℕ → ℝ} {S B : ℝ} (hf : HasSum f S)
    (lower : ∀ i : ℕ, -(B/(((i:ℝ)+1)*(i+2))) ≤ f i) (K : ℕ) :
    (∑ i ∈ range K, f i) - B/((K:ℝ)+1) ≤ S := by
  let paid (n : ℕ) := ∑ i ∈ range n, f i
  have grows : Monotone (fun n : ℕ ↦ paid n - B/((n:ℝ)+1)) := by
    apply monotone_nat_of_le_succ
    intro n
    have tel : B/((n:ℝ)+1) - B/(n+2) = B/(((n:ℝ)+1)*(n+2)) := by field_simp; ring
    dsimp [paid]
    rw [sum_range_succ]
    push_cast
    rw [show (n:ℝ)+1+1 = n+2 by ring]
    linarith only [tel, lower n]
  have small := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul B
  have limit : Tendsto (fun n : ℕ ↦ paid n-B/((n:ℝ)+1)) atTop (𝓝 S) := by
    simpa [paid,div_eq_mul_inv] using hf.tendsto_sum_nat.sub small
  exact le_of_tendsto_of_tendsto tendsto_const_nhds limit (eventually_atTop.2 ⟨K, fun _ n ↦ grows n⟩)

end CleanPeaches
