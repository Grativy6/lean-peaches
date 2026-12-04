module

public import CleanPeaches.Ledger
public import CleanPeaches.CriticalLine
public import CleanPeaches.ResidueMellin
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# Finite signed rows and the Riemann zeta function

Each row retains its positive integer labels and rational coefficients. The same
finite linear combination can be read at an integer address or by a continuous
Mellin measurement. This applies the row transport from the first keystone to the
reciprocal-cell obstruction in Pang and Hearthline's PAL-RH construction.
-/

@[expose] public section
noncomputable section

namespace CleanPeaches

open Complex Filter Set MeasureTheory
open scoped BigOperators Topology

/-- The coefficients are indexed by the labels actually carried by the row. -/
structure ResidueRow where
  support : Finset ℕ
  positive : ∀ d ∈ support, 0 < d
  weight : (d : ↥support) → ℚ

namespace ResidueRow

/-- The reading at integer address k, before passing to functions on the unit interval. -/
def value (r : ResidueRow) (k : ℕ) : ℚ :=
  rowSum r.weight (fun d ↦ ((k % d.val : ℕ) : ℚ) / d.val)

/-- The same finite signed row in the square-integrable reciprocal-cell space. -/
def vector (r : ResidueRow) : CellSpace :=
  rowSum (fun d ↦ (r.weight d : ℂ)) (fun d ↦ cellSensor d.val (r.positive _ d.property))

/-- Every positive address up to the given cutoff reads exactly one. -/
def FitsThrough (r : ResidueRow) (H : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ H → r.value k = 1

/-- Squared discrepancy over the whole unit interval, including the cells past the cutoff. -/
def energy (r : ResidueRow) : ℝ := ‖cellConstant - r.vector‖ ^ 2

/-- The signed arithmetic reading is the representative of the same Hilbert-space row. -/
theorem residual_ae (r : ResidueRow) :
    ⇑(cellConstant - r.vector) =ᵐ[cellMeasure]
      fun x : ℝ ↦ (1 : ℂ) - (r.value ⌊x⁻¹⌋₊ : ℂ) := by
  let v (d : ↥r.support) := cellSensor d.val (r.positive _ d.property)
  have one : ⇑cellConstant =ᵐ[cellMeasure] fun _ ↦ (1 : ℂ) := MemLp.coeFn_toLp _
  have pieces (d : ↥r.support) :
      ⇑((r.weight d : ℂ) • v d) =ᵐ[cellMeasure]
        fun x ↦ (r.weight d : ℂ) * sensor d.val x := by
    have hd : ⇑(v d) =ᵐ[cellMeasure] sensor d.val := MemLp.coeFn_toLp _
    filter_upwards [Lp.coeFn_smul (r.weight d : ℂ) (v d), hd] with x hx hdx
    simp only [hx, Pi.smul_apply, smul_eq_mul, hdx]
  filter_upwards [Lp.coeFn_sub cellConstant r.vector, one, ae_all_iff.mpr pieces,
    Lp.coeFn_fun_finsetSum Finset.univ (fun d : ↥r.support ↦ (r.weight d : ℂ) • v d)]
    with x hsub hone hall hsum
  have total : r.vector x = ∑ d : ↥r.support, ((r.weight d : ℂ) • v d) x := hsum
  rw [hsub, Pi.sub_apply, hone, total]
  simp only [hall, value, rowSum, smul_eq_mul, Rat.cast_sum, Rat.cast_mul, Rat.cast_div,
    Rat.cast_natCast, sensor]

/-- At a zeta zero the Mellin measurement kills every coefficient of a finite residue row. -/
theorem moment_eq_zero (r : ResidueRow) {s : ℂ} (hs : 1 / 2 < s.re)
    (hs1 : s ≠ 1) (hz : riemannZeta s = 0) : cellMoment hs r.vector = 0 := by
  change (cellMoment hs).toLinearMap (rowSum _ _) = 0
  rw [map_rowSum]
  apply Finset.sum_eq_zero
  intro d _
  have h := moment_sensor hs hs1 (r.positive d.val d.property)
  rw [hz, mul_zero] at h
  have hs0 : s ≠ 0 := ne_zero_of_re_pos (by linarith)
  exact smul_eq_zero_of_right _ ((mul_eq_zero.mp h).resolve_left hs0)

/-- An off-line zero charges every exact initial fit a power of its cutoff in total energy. -/
theorem energy_lower_bound (r : ResidueRow) {H : ℕ} (fit : r.FitsThrough H)
    {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) (hz : riemannZeta s = 0) :
    ((2 * s.re - 1) * ‖1 / s‖ ^ 2) * ((H : ℝ) + 1) ^ (2 * s.re - 1) ≤ r.energy := by
  let u := 1 / ((H : ℝ) + 1)
  have hu : 0 < u := by dsimp [u]; positivity
  have hu1 : u ≤ 1 := by
    dsimp [u]
    apply (div_le_iff₀ (by positivity)).mpr
    simp
  have localizes : ∀ᵐ x ∂cellMeasure, u < x → (cellConstant - r.vector) x = 0 := by
    filter_upwards [r.residual_ae,
      ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))]
      with x hx inside
    intro above
    have pos : 0 < ⌊x⁻¹⌋₊ := Nat.floor_pos.mpr ((one_le_inv₀ inside.1).mpr inside.2)
    have bound : ⌊x⁻¹⌋₊ < H + 1 := by
      apply (Nat.floor_lt (inv_nonneg.mpr inside.1.le)).mpr
      rw [inv_lt_iff_one_lt_mul₀ inside.1]
      have h := (div_lt_iff₀ (show 0 < (H : ℝ) + 1 by positivity)).mp above
      push_cast
      nlinarith
    rw [hx, fit _ pos (by omega), Rat.cast_one, sub_self]
  have cap := localized_moment hs hu hu1 (cellConstant - r.vector) localizes
  rw [map_sub, moment_constant, r.moment_eq_zero hs hs1 hz, sub_zero] at cap
  have base : 0 < (H : ℝ) + 1 := by positivity
  have invpow : u ^ (2 * s.re - 1) = (((H : ℝ) + 1) ^ (2 * s.re - 1))⁻¹ := by
    dsimp only [u]
    rw [one_div, Real.inv_rpow base.le]
  rw [invpow] at cap
  exact (le_div_iff₀ (Real.rpow_pos_of_pos base _)).mp
    (show (2 * s.re - 1) * ‖1 / s‖ ^ 2 ≤ r.energy / ((H : ℝ) + 1) ^ (2 * s.re - 1) by
      simpa only [energy, div_eq_inv_mul] using cap)

end ResidueRow

/-- One power law on arbitrarily long exact prefixes. Its constant is uniform in the cutoff. -/
def RowEnergyAtPower (β : ℝ) : Prop :=
  ∃ C : ℝ, ∀ K : ℕ, ∃ (H : ℕ) (r : ResidueRow),
    K ≤ H ∧ r.FitsThrough H ∧ r.energy ≤ C * ((H : ℝ) + 1) ^ β

/-- A row energy exponent β excludes the zeros whose required exponent is larger than β. -/
theorem zeta_ne_zero_of_row_power {β : ℝ} (price : RowEnergyAtPower β) {s : ℂ}
    (hs : 1 / 2 < s.re) (gain : β < 2 * s.re - 1) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  intro hz
  obtain ⟨C, rows⟩ := price
  let a := 2 * s.re - 1 - β
  let c := (2 * s.re - 1) * ‖1 / s‖ ^ 2
  have ha : 0 < a := sub_pos.mpr gain
  have hs0 : s ≠ 0 := ne_zero_of_re_pos (by linarith)
  have hc : 0 < c := mul_pos (by linarith) (sq_pos_of_pos (norm_pos_iff.mpr (one_div_ne_zero hs0)))
  have base : Tendsto (fun H : ℕ ↦ (H : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun H : ℕ ↦ show (H : ℝ) ≤ (H : ℝ) + 1 by linarith)
      tendsto_natCast_atTop_atTop
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop ha).comp base).eventually_gt_atTop (C / c))
  obtain ⟨H, r, large, fit, upper⟩ := rows K
  have far : C / c < ((H : ℝ) + 1) ^ a := by
    simpa only [Function.comp_apply] using hK H large
  have paid := (r.energy_lower_bound fit hs hs1 hz).trans upper
  change c * ((H : ℝ) + 1) ^ (2 * s.re - 1) ≤ _ at paid
  rw [show 2 * s.re - 1 = a + β by dsimp [a]; ring, Real.rpow_add (by positivity),
    ← mul_assoc] at paid
  have capped : c * ((H : ℝ) + 1) ^ a ≤ C :=
    le_of_mul_le_mul_right paid (Real.rpow_pos_of_pos (by positivity) _)
  linarith [(div_lt_iff₀ hc).mp far]

/-- For each positive exponent, arbitrarily long exact initial fits can be made at the stated
whole-interval cost. The finite row and its support may be chosen anew at each cutoff. -/
def SubpowerRowEnergy : Prop :=
  ∀ α : ℝ, 0 < α → ∀ K : ℕ, ∃ (H : ℕ) (r : ResidueRow),
    K ≤ H ∧ r.FitsThrough H ∧ r.energy ≤ ((H : ℝ) + 1) ^ α

/-- The remaining quantitative hypothesis suffices for Mathlib's ordinary Riemann hypothesis. -/
theorem rh_of_subpower_row_energy (can : SubpowerRowEnergy) : RiemannHypothesis := by
  apply rh_of_right
  intro s hs hs1
  let α := (2 * s.re - 1) / 2
  have hα : 0 < α := by dsimp [α]; linarith
  have price : RowEnergyAtPower α := by
    refine ⟨1, fun K ↦ ?_⟩
    obtain ⟨H, r, large, fit, cost⟩ := can α hα K
    exact ⟨H, r, large, fit, by simpa only [one_mul] using cost⟩
  exact zeta_ne_zero_of_row_power price hs (by dsimp [α]; linarith) hs1

end CleanPeaches
