import Pack29
import Lib.Analytic.Primes

/-! Two choices on one scale. The smaller exponent is used only to
supply a denser sparse set. Neither proof of a price nor any zero
criterion is an input. -/
namespace TwoTotals
open New Data Finset Real Filter
variable {P : Parameters}

/-- For any two fixed exponents in the stated range, every sufficiently
large integer has data with the smaller place ratio at the larger cutoff. -/
theorem supply (P : Parameters) {η ε : ℝ} (pos : 0 < η) (lt : η < ε) (limit : ε < 1/100) :
    ∀ᶠ x : ℕ in atTop, ∃ D : Data P,
      D.natX = x ∧ D.natX₁ = ⌊exp ((x:ℝ)^(ε/6))⌋₊ ∧
      D.logB ∈ Set.Icc ((x:ℝ)^ε) ((x:ℝ)^ε + 1) ∧
      (#D.aPlaces:ℝ) ≤ #D.bPlaces * (x:ℝ)^η ∧ Ready D := by
  obtain ⟨n,high⟩ := P.exists_eventually_isLargeScale (pos.trans lt) limit
  obtain ⟨j,low⟩ := P.exists_eventually_isLargeScale pos (lt.trans limit)
  have hε := pos.trans lt
  have h_four : 4 ∣ P.q₀ * P.d := Dvd.dvd.mul_right (.trans (by norm_num) P.dvd_q₀) P.d
  have tendsto_natCast_rpow_atTop {y : ℝ} (hy : 0 < y) :
      Tendsto (fun x : ℕ ↦ (x : ℝ) ^ y) atTop atTop :=
    (tendsto_rpow_atTop hy).comp tendsto_natCast_atTop_atTop
  have W := tendsto_natCast_rpow_atTop (show 0 < ε/6 by positivity)
  have g := tendsto_natCast_rpow_atTop (sub_pos.mpr lt)
  filter_upwards [high,low,W.eventually (exists_prime_modEq_one_log_mem
    (P.q₀*P.d) (n+7) h_four),g.eventually (eventually_ge_atTop 2),eventually_gt_atTop 0]
    with x h l primes big hx
  have factor : 2 * ((x:ℝ)^(η/6))^6 ≤ ((x:ℝ)^(ε/6))^6 := by
    rw [rpow_div_six_pow_six,rpow_div_six_pow_six]
    exact (mul_le_mul_of_nonneg_right big (rpow_nonneg (Nat.cast_nonneg _) η)).trans_eq
      (by rw [← rpow_add (Nat.cast_pos.mpr hx),sub_add_cancel])
  obtain ⟨D,a,b,c,d,r⟩ := h.twice29 primes l factor
  rw [rpow_div_six_pow_six] at c d
  exact ⟨D,a,b,c,d,r⟩

theorem paired (P : Parameters) {η ε : ℝ} (pos : 0 < η) (lt : η < ε) (limit : ε < 1/100) :
    ∀ᶠ x : ℕ in atTop, ∃ D E : Data P,
      D.natX = x ∧ D.natX₁ = ⌊exp ((x:ℝ)^(ε/6))⌋₊ ∧
      D.logB ∈ Set.Icc ((x:ℝ)^ε) ((x:ℝ)^ε + 1) ∧
      (#D.aPlaces:ℝ) ≤ #D.bPlaces * (x:ℝ)^η ∧ Neighbor D E := by
  filter_upwards [supply P pos lt limit] with x ⟨D,a,b,c,d,r⟩
  obtain ⟨E,h⟩ := neighbor D r
  exact ⟨D,E,a,b,c,d,h⟩

end TwoTotals
