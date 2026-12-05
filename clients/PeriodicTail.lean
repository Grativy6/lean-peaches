import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Reading a reciprocal-weighted tail from one period mean

Use the mean as a constant on each block. The measured and constant charges lie
between the same two endpoint prices. The gaps telescope across blocks.
The reciprocal-width calculation follows the earlier CLEAN PEACHES CorrectionCost file. -/

namespace CleanPeaches.PeriodicTail
open Finset Filter
open scoped Topology

noncomputable def width (k : ℕ) : ℝ := 1 / ((k : ℝ)*(k+1))

private theorem width_anti {s t : ℕ} (hs : 0 < s) (hst : s ≤ t) : width t ≤ width s := by
  unfold width
  apply div_le_div_of_nonneg_left zero_le_one (by positivity)
  gcongr

private theorem width_sum {K : ℕ} (hK : 0 < K) :
    HasSum (fun i : ℕ ↦ width (K+i)) (1/(K : ℝ)) := by
  let v (i : ℕ) : ℝ := 1/(((K+i : ℕ) : ℝ))
  have drop (i : ℕ) : width (K+i) = v i - v (i+1) := by
    have hs : 0 < (((K+i : ℕ) : ℝ)) := by positivity
    change 1/((((K+i : ℕ) : ℝ))*(((K+i : ℕ) : ℝ)+1)) =
      1/(((K+i : ℕ) : ℝ)) - 1/(((K+(i+1) : ℕ) : ℝ))
    rw [show K+(i+1) = (K+i)+1 by omega, Nat.cast_add_one]
    field_simp
    ring
  have far : Tendsto (fun i : ℕ ↦ ((K+i : ℕ) : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun i ↦ show (i : ℝ) ≤ ((K+i : ℕ) : ℝ) by simp) tendsto_natCast_atTop_atTop
  have zero : Tendsto v atTop (𝓝 0) := by
    simpa [v, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp far
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun i ↦ by unfold width; positivity) _).2
  simp_rw [drop, sum_range_sub']
  simpa [v] using (tendsto_const_nhds (x := v 0)).sub zero

/-- The charge of a full block, before applying cell weights, is L times M.
At a positive address K, replacing the rest of the sequence by M incurs at
most one block's charge times the width of that first cell. -/
theorem enclosure {f : ℕ → ℝ} {M : ℝ} {L K : ℕ} (hL : 0 < L) (hK : 0 < K)
    (positive : ∀ k, 0 ≤ f k)
    (mass : ∀ s, ∑ r ∈ range L, f (s+r) = (L : ℝ)*M) :
    Summable (fun i : ℕ ↦ f (K+i)*width (K+i)) ∧
      |(∑' i : ℕ, f (K+i)*width (K+i)) - M/K| ≤ (L : ℝ)*M*width K := by
  let V : ℝ := (L : ℝ)*M
  have hV : 0 ≤ V := by
    change 0 ≤ (L : ℝ)*M
    rw [← mass 0]
    exact sum_nonneg (fun i _ ↦ positive (0+i))
  have hM : 0 ≤ M := nonneg_of_mul_nonneg_right hV (Nat.cast_pos.mpr hL)
  have bounded (k : ℕ) : f k ≤ V := by
    have h := single_le_sum (s := range L) (f := fun r ↦ f (k+r))
      (fun r _ ↦ positive (k+r)) (mem_range.mpr hL)
    simpa only [Nat.add_zero, mass] using h
  have norms := (width_sum hK).mul_left V
  have series : Summable (fun i : ℕ ↦ f (K+i)*width (K+i)) :=
    Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (positive _) (by unfold width; positivity))
      (fun i ↦ mul_le_mul_of_nonneg_right (bounded _) (by unfold width; positivity)) norms.summable
  refine ⟨series, ?_⟩
  have block {s : ℕ} (hs : 0 < s) :
      |∑ r ∈ range L, (f (s+r)*width (s+r) - M*width (s+r))| ≤
        V * (width s - width (s+L)) := by
    have trap (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) (total : ∑ r ∈ range L, g r = V) :
        V * width (s+L) ≤ ∑ r ∈ range L, g r * width (s+r) ∧
        ∑ r ∈ range L, g r * width (s+r) ≤ V * width s := by
      rw [← total, sum_mul, sum_mul]
      constructor
      · apply sum_le_sum
        intro r hr
        exact mul_le_mul_of_nonneg_left
          (width_anti (by omega) (Nat.add_le_add_left (mem_range.mp hr).le s)) (hg r)
      · exact sum_le_sum (fun r _ ↦ mul_le_mul_of_nonneg_left (width_anti hs (by omega)) (hg r))
    have actual := trap (fun r ↦ f (s+r)) (fun r ↦ positive _) (mass s)
    have flat := trap (fun _ ↦ M) (fun _ ↦ hM) (by simp [V])
    rw [sum_sub_distrib, abs_le, mul_sub]
    constructor <;> linarith only [actual.1, actual.2, flat.1, flat.2]
  let d (i : ℕ) := f (K+i)*width (K+i) - M*width (K+i)
  have blocks (n : ℕ) : |∑ i ∈ range (n*L), d i| ≤ V*(width K-width (K+n*L)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul, sum_range_add]
      have next : |∑ r ∈ range L, d (n*L+r)| ≤
          V*(width (K+n*L)-width (K+(n*L+L))) := by
        simpa only [d, Nat.add_assoc] using block (s := K+n*L) (by omega)
      exact (abs_add_le ..).trans (by linarith only [ih,next])
  have subseq : Tendsto (fun n : ℕ ↦ n*L) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_right n hL) tendsto_id
  have lim := ((series.hasSum.sub ((width_sum hK).mul_left M)).tendsto_sum_nat.comp subseq).abs
  have cap : ∀ n, |∑ i ∈ range (n*L), d i| ≤ V*width K := fun n ↦ (blocks n).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (by unfold width; positivity)) hV)
  apply le_of_tendsto (by simpa only [Function.comp_apply, mul_one_div] using lim)
  exact Eventually.of_forall cap

end CleanPeaches.PeriodicTail
