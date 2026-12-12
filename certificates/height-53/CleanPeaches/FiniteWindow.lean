module

public import CleanPeaches.CellSeries
import Mathlib.Tactic

/-! Turn the subpower obligation into a genuinely finite rational test per candidate.
The row's weights determine how far to count. A large correction increases that horizon. -/
@[expose] public section
noncomputable section
namespace CleanPeaches
open Finset Filter
open scoped Topology

namespace ResidueRow

def amplitude (r : ResidueRow) : ℚ := 1 + ∑ d, |r.weight d|
def window (r : ResidueRow) (H : ℕ) := max H ⌈r.amplitude^2⌉₊
def bill (r : ResidueRow) (H : ℕ) : ℚ := ∑ i ∈ range (r.window H), r.cellCharge i

theorem amplitude_bounds (r : ResidueRow) (k : ℕ) : |1-r.value k| ≤ r.amplitude := by
  calc
    |1-r.value k| ≤ |(1:ℚ)| + |r.value k| := by simpa using abs_sub_le (1:ℚ) 0 (r.value k)
    _ ≤ 1 + ∑ d, |r.weight d| := by
      rw [abs_one]
      apply add_le_add_right
      unfold value rowSum
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro d _
      have h := r.positive d.val d.property
      have ratio : |((k%d.val : ℕ) : ℚ) / d.val| ≤ 1 := by
        rw [abs_of_nonneg (by positivity), div_le_one (by exact_mod_cast h)]
        exact_mod_cast (Nat.mod_lt k h).le
      simpa only [smul_eq_mul, abs_mul, mul_one] using
        mul_le_mul_of_nonneg_left ratio (abs_nonneg (r.weight d))

theorem bill_nonneg (r : ResidueRow) (H : ℕ) : 0 ≤ r.bill H := by
  apply sum_nonneg
  intro i _
  unfold cellCharge
  positivity

theorem bill_encloses (r : ResidueRow) (H : ℕ) :
    (r.bill H : ℝ) ≤ r.energy ∧ r.energy ≤ (r.bill H : ℝ)+1 := by
  let M := r.window H
  have hn : ⌈r.amplitude^(2:ℕ)⌉₊ ≤ M := le_max_right _ _
  have capQ : r.amplitude^2 ≤ (M : ℚ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  have cap : (r.amplitude : ℝ)^2 ≤ (M : ℝ) := by exact_mod_cast capQ
  have small : (r.amplitude : ℝ)^2/((M:ℝ)+1) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).2; linarith
  have lower (i : ℕ) : -((r.amplitude:ℝ)^2/(((i:ℝ)+1)*(i+2))) ≤ -(r.cellCharge i : ℝ) := by
    apply neg_le_neg
    have square : (1-r.value (i+1))^2 ≤ r.amplitude^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (r.amplitude_bounds (i+1)) 2
    unfold cellCharge
    exact_mod_cast (div_le_div_of_nonneg_right square (by positivity : (0:ℚ) ≤ ((i:ℚ)+1)*(i+2)))
  have hi := tail_lower r.hasSum_cellCharges.neg lower M
  have named : (r.bill H : ℝ) = ∑ i ∈ range M, (r.cellCharge i : ℝ) := by simp [bill,M]
  rw [named]
  constructor
  · rw [← r.hasSum_cellCharges.tsum_eq]
    exact r.hasSum_cellCharges.summable.sum_le_tsum _ (fun i _ ↦ by unfold cellCharge; positivity)
  · simp only [sum_neg_distrib] at hi
    linarith

end ResidueRow

/-- Each witness can be tested using finitely many rational operations. The
universal late-cutoff and power quantifiers are the remaining arithmetic problem. -/
def FiniteWindowBudget : Prop :=
  ∀ m : ℕ, 0 < m → ∀ K : ℕ, ∃ (H : ℕ) (r : ResidueRow),
    K ≤ H ∧ r.FitsThrough H ∧ (r.bill H)^m ≤ (H:ℚ)+1

theorem finiteWindow_iff_subpower : FiniteWindowBudget ↔ SubpowerRowEnergy := by
  constructor
  · intro finite α hα K
    obtain ⟨m,hm⟩ := exists_nat_gt (2/α)
    have hmR : 0 < (m:ℝ) := lt_trans (by positivity) hm
    have exponent : 1/(m:ℝ) ≤ α/2 := by
      apply (div_le_iff₀ hmR).2
      nlinarith [(div_lt_iff₀ hα).1 hm]
    have base : Tendsto (fun n : ℕ ↦ (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun n ↦ show (n:ℝ) ≤ n+1 by linarith) tendsto_natCast_atTop_atTop
    have growing := (tendsto_rpow_atTop (show 0 < α/2 by positivity)).comp base
    obtain ⟨L,large⟩ := eventually_atTop.mp (growing.eventually_ge_atTop 2)
    obtain ⟨H,r,late,fit,paid⟩ := finite m (by exact_mod_cast hmR) (max K L)
    let x : ℝ := H+1
    have hx : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg H)
    have cost : 0 ≤ (r.bill H : ℝ) := by exact_mod_cast r.bill_nonneg H
    have power : (r.bill H : ℝ)^m ≤ x := by dsimp [x]; exact_mod_cast paid
    have root := Real.rpow_le_rpow (pow_nonneg cost m) power (show 0 ≤ 1/(m:ℝ) by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul cost] at root
    rw [show (m:ℝ)*(1/m) = 1 by field_simp, Real.rpow_one] at root
    have bound := root.trans (Real.rpow_le_rpow_of_exponent_le hx exponent)
    have two : 2 ≤ x^(α/2) := large H ((le_max_right K L).trans late)
    have sq : x^α = (x^(α/2))^2 := by
      conv_lhs => rw [show α=α/2+α/2 by ring, Real.rpow_add (by linarith : 0<x)]
      ring
    refine ⟨H,r,(le_max_left K L).trans late,fit,(r.bill_encloses H).2.trans ?_⟩
    change (r.bill H : ℝ)+1 ≤ x^α
    rw [sq]
    nlinarith [sq_nonneg (x^(α/2)-1)]
  · intro sub m hm K
    have hmR : (0:ℝ) < m := by exact_mod_cast hm
    obtain ⟨H,r,late,fit,energy⟩ := sub (1/m) (by positivity) K
    have nonneg : 0 ≤ (r.bill H : ℝ) := by exact_mod_cast r.bill_nonneg H
    have pow_bound := pow_le_pow_left₀ nonneg ((r.bill_encloses H).1.trans energy) m
    have back : (((H:ℝ)+1)^(1/(m:ℝ)))^m = (H:ℝ)+1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (H:ℝ)+1)]
      rw [show (1/(m:ℝ))*m=1 by field_simp, Real.rpow_one]
    rw [back] at pow_bound
    exact ⟨H,r,late,fit,by exact_mod_cast pow_bound⟩

theorem rh_of_finite_windows (h : FiniteWindowBudget) : _root_.RiemannHypothesis :=
  rh_of_subpower_row_energy (finiteWindow_iff_subpower.mp h)

end CleanPeaches
