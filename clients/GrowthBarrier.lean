import clients.MinimumWindow

/-! # How much additional window a different rate would require

The unconditional finite estimate applies to all exact-prefix rows. The final
limit also states the precise classical L¹ input used in the atlas. -/

namespace CleanPeaches.MinimumWindow
open MovingPair PrefixRigidity ResidueRow Filter
open scoped Topology

/-- A solution inside a polynomial amount of extra window transfers that same
polynomial class to the ordinary balanced baseline. The constants need not be one. -/
theorem transfer_with_overhead {β C : ℝ} (power : 0 ≤ β) (nonneg : 0 ≤ C) (r : ℕ → ResidueRow)
    (fit : ∀ H, (r H).FitsThrough H)
    (premium : ∀ H, 0 < H → ((r H).window H : ℝ)-((base H).window H : ℝ) ≤ C*((H : ℝ)+1)^β) :
    Refit.OftenAtPower (fun H ↦ ((r H).bill H : ℝ)) β →
      Refit.OftenAtPower (fun H ↦ ((base H).bill H : ℝ)) β := by
  rintro ⟨D,hD,late⟩
  refine ⟨D+4*C+4,by positivity,?_⟩
  intro K
  obtain ⟨n,large,paid⟩ := late (max K 1)
  have pos : 0 < n := by omega
  have gap : ((base n).bill n : ℝ)-((r n).bill n : ℝ) <
      4*(((r n).window n : ℝ)-((base n).window n : ℝ)+1) := by
    exact_mod_cast saving_lt_window pos (fit n)
  have one := Real.one_le_rpow (show (1:ℝ) ≤ (n : ℝ)+1 by linarith only [Nat.cast_nonneg (α := ℝ) n]) power
  exact ⟨n,by omega,by nlinarith only [gap,premium n pos,paid,one]⟩

private theorem tunable {H m : ℕ} (hH : 0 < H) (hm : 0 < m) {r : ResidueRow} (fit : r.FitsThrough H)
    (same : r.window H = (base H).window H) :
    |r.bill H-(base H).bill H| ≤ (m : ℚ)*((base H).bill H/H)+16/((H : ℚ)+1)+16/m := by
  have hp : 0 < (H : ℚ) := Nat.cast_pos.mpr hH
  have mp : 0 < (m : ℚ) := Nat.cast_pos.mpr hm
  apply (bill_comparison hH fit same (div_pos mp hp)).trans
  have unit : (H : ℚ)/(H+1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have scaled := mul_le_mul_of_nonneg_left unit (show 0 ≤ 16/(m : ℚ) by positivity)
  calc
    _ = (m : ℚ)*((base H).bill H/H)+16/((H : ℚ)+1)+(16/m)*(H/(H+1)) := by field_simp; ring
    _ ≤ _ := by linarith only [scaled]

/-- If the baseline's bill is sublinear, the absolute bill difference tends to zero
for every same-window exact-prefix family, including the universal strict improvements. -/
theorem vanishing_of_sublinear (r : ℕ → ResidueRow) (fit : ∀ H, (r H).FitsThrough H)
    (same : ∀ H, (r H).window H=(base H).window H)
    (small : Tendsto (fun H : ℕ ↦ ((base H).bill H : ℝ)/H) atTop (𝓝 0)) :
    Tendsto (fun H : ℕ ↦ ((r H).bill H : ℝ)-((base H).bill H : ℝ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨m,more⟩ := exists_nat_gt (32/ε)
  have mp : 0 < (m : ℝ) := (by positivity : (0:ℝ) < 32/ε).trans more
  have tiny : (16 : ℝ)/m < ε/2 := (div_lt_iff₀ mp).2 (by
    have h := (div_lt_iff₀ hε).mp more
    nlinarith only [h])
  have vanish : Tendsto (fun H : ℕ ↦ (m : ℝ)*((base H).bill H/H)+16/((H : ℝ)+1)) atTop (𝓝 0) := by
    have term := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 16
    simpa only [mul_one_div,mul_zero,add_zero] using (small.const_mul (m : ℝ)).add term
  filter_upwards [eventually_gt_atTop (0 : ℕ), (tendsto_order.mp vanish).2 (ε/2) (by positivity)]
    with n hn threshold
  have bound : |((r n).bill n : ℝ)-((base n).bill n : ℝ)| ≤
      (m : ℝ)*((base n).bill n/n)+16/((n : ℝ)+1)+16/m := by
    have q := (Rat.cast_le (K := ℝ)).mpr (tunable hn (Nat.cast_pos.mp mp) (fit n) (same n))
    push_cast at q
    exact q
  rw [Real.dist_eq,sub_zero]
  linarith only [bound,threshold,tiny]

/-- The published L¹ convergence of the balanced rows supplies the sublinear
input on paper. The Lean statement accepts that input explicitly. -/
theorem vanishing_of_meanAbs (r : ℕ → ResidueRow) (fit : ∀ H, (r H).FitsThrough H)
    (same : ∀ H, (r H).window H=(base H).window H)
    (mean : Tendsto FirstPower.meanAbsError atTop (𝓝 0)) :
    Tendsto (fun H : ℕ ↦ ((r H).bill H : ℝ)-((base H).bill H : ℝ)) atTop (𝓝 0) := by
  apply vanishing_of_sublinear r fit same
  apply squeeze_zero' _ _ mean
  · exact Eventually.of_forall fun H ↦ div_nonneg (Rat.cast_nonneg.mpr (bill_nonneg ..)) (Nat.cast_nonneg H)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with H hH
    have eq : (base H).energy = (FirstPower.balancedPrefix H).energy := by
      apply (base H).hasSum_cellCharges.unique
      simpa only [cellCharge,base_value] using (FirstPower.balancedPrefix H).hasSum_cellCharges
    exact (div_le_div_of_nonneg_right (((base H).bill_encloses H).1.trans_eq eq)
      (Nat.cast_nonneg H)).trans (FirstPower.energy_div_le_meanAbs hH)

end CleanPeaches.MinimumWindow
