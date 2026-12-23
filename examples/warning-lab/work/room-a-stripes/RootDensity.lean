import LogDeficit
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
namespace Stripes.Density
open Window.Roots Filter Topology
open scoped Classical

def bits (k : ℕ) := k.log2+1

theorem bits_top : Tendsto bits atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (2^b)] with k le
  have pos := Nat.two_pow_pos b
  have h := (Nat.le_log2 (by omega : k ≠ 0)).mpr le
  exact h.trans (Nat.le_succ _)

theorem power_over_input (p : ℕ) :
    Tendsto (fun k : ℕ => (bits k:ℝ)^p/k) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt p
    (by norm_num : (1:ℝ)<2)).comp bits_top
  have bound : Tendsto (fun k => 2*((bits k:ℝ)^p/2^bits k)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using h.const_mul 2
  refine squeeze_zero' (Eventually.of_forall (by intro;positivity)) ?_ bound
  filter_upwards [eventually_gt_atTop 0] with k pos
  have cap : (2:ℝ)^bits k ≤ 2*k := by
    have a := Nat.mul_le_mul_left 2 (Nat.log2_self_le pos.ne')
    rw [bits,pow_succ']
    exact_mod_cast a
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left cap (by positivity : 0 ≤ (bits k:ℝ)^p)).trans
    (by apply le_of_eq;ring)

theorem root_cap (k : ℕ) : (places k).card ≤ k :=
  (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (binary_degree k).le)

theorem missing_fraction :
    Tendsto (fun k : ℕ => ((k-(places k).card:ℕ):ℝ)/k) atTop (𝓝 0) := by
  have top : Tendsto (fun k => 11*((bits k:ℝ)/k)) atTop (𝓝 0) := by
    simpa using (power_over_input 1).const_mul 11
  refine squeeze_zero' (Eventually.of_forall (by intro;positivity)) ?_ top
  apply Eventually.of_forall
  intro k
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast eleven_per_bit k) (by positivity)

/-- Nearly all the degree survives as distinct roots, even though the
    number missing is unbounded in every arithmetic progression. -/
theorem root_fraction :
    Tendsto (fun k : ℕ => ((places k).card:ℝ)/k) atTop (𝓝 1) := by
  have h : Tendsto (fun k : ℕ => 1-((k-(places k).card:ℕ):ℝ)/k) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub missing_fraction
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with k pos
  rw [Nat.cast_sub (root_cap k),sub_div,div_self (by positivity : (k:ℝ) ≠ 0)]
  ring

/-- For any fixed positive tolerance, the number missing is eventually
    at most (2 + tolerance) times the number of binary digits. -/
theorem two_per_bit {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ((k-(places k).card : ℕ):ℝ) ≤ (2+ε)*bits k := by
  have small : Tendsto (fun k => 8*((bits (bits k):ℝ)^2/(bits k:ℝ))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((power_over_input 2).comp bits_top).const_mul 8
  filter_upwards [small.eventually (gt_mem_nhds pos)] with k price
  change 8*((bits (bits k):ℝ)^2/(bits k:ℝ)) < ε at price
  have positive : 0 < (bits k:ℝ) := by unfold bits;positivity
  rw [← mul_div_assoc,div_lt_iff₀ positive] at price
  have e : Nat.clog 2 (bits k) ≤ bits (bits k) := Nat.clog_le_of_le_pow Nat.lt_log2_self.le
  have strong : k-(places k).card ≤ 2*bits k+8*(bits (bits k))^2 :=
    (logarithmic k).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e 2)) _)
  have bound : ((k-(places k).card:ℕ):ℝ) ≤ 2*bits k+8*(bits (bits k):ℝ)^2 := by
    exact_mod_cast strong
  linarith

end Stripes.Density
