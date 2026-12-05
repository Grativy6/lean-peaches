import clients.MinimumWindow

/-! # What an expanded window can change at the square budget

Compare the two errors on the old cells and charge the new row for its whole
window. The squared displacement is controlled by the amplitude increase. -/

namespace CleanPeaches.WindowInvestment
open Finset ResidueRow MovingPair PrefixRigidity MinimumWindow

theorem displacement_budget {r : ResidueRow} {H : ℕ} (hH : 0 < H) (fit : r.FitsThrough H) :
    (base H).bill H ≤ 2*r.bill H + 2*((H : ℚ)+1)*(r.amplitude-(base H).amplitude)^2 := by
  let b := base H
  let L : ℚ := H+1
  let D := r.amplitude-b.amplitude
  have nonneg : 0 ≤ D := sub_nonneg.mpr (minimum_amplitude hH fit)
  have positive : 0 < L := by dsimp [L]; positivity
  let g (i : ℕ) := b.cellCharge i - 2*r.cellCharge i
  have early (i : ℕ) (hi : i < H) : g i = 0 := by
    simp [g,cellCharge,b,base_fit H (i+1) (by omega) (by omega),fit (i+1) (by omega) (by omega)]
  have point (i : ℕ) (_ : H ≤ i) : g i ≤ 2*(L*D)^2 / (((i : ℚ)+1)*(i+2)) := by
    let rv := r.value (i+1)
    let bv := b.value (i+1)
    have movement : |rv-bv| ≤ L*D := by
      simpa only [rv,bv,L,D,b,Nat.cast_add_one] using reading_price hH fit (i+1)
    have squared := pow_le_pow_left₀ (abs_nonneg (rv-bv)) movement 2
    rw [sq_abs] at squared
    have bound : (1-bv)^2-2*(1-rv)^2 ≤ 2*(L*D)^2 := by
      nlinarith only [squared,sq_nonneg (1-rv-(rv-bv))]
    change (1-bv)^2/_ - 2*((1-rv)^2/_) ≤ _
    rw [←mul_div_assoc,←sub_div]
    exact div_le_div_of_nonneg_right bound (by positivity)
  have paid := after_prefix (by positivity : 0 ≤ 2*(L*D)^2) H (b.window H) early point
  have same : ∑ i ∈ range (b.window H), g i = b.bill H - 2*∑ i ∈ range (b.window H), r.cellCharge i := by
    simp only [g,bill,sum_sub_distrib,mul_sum]
  have covered : ∑ i ∈ range (b.window H), r.cellCharge i ≤ r.bill H :=
    sum_le_sum_of_subset_of_nonneg (range_mono (minimum_window hH fit))
      (fun i _ _ ↦ by unfold cellCharge; positivity)
  have cancel : 2*(L*D)^2 / ((H : ℚ)+1) = 2*L*D^2 := by
    change 2*(L*D)^2/L = _
    field_simp
  rw [same,cancel] at paid
  change b.bill H ≤ 2*r.bill H+2*L*D^2
  linarith only [paid,covered]

/-- Four units of squared-amplitude rounding allowance per extra window cell
bound the reading displacement, after multiplication by the cutoff plus one. -/
private theorem amplitude_premium {r : ResidueRow} {H : ℕ} (hH : 0 < H) (fit : r.FitsThrough H) :
    ((H : ℚ)+1)*(r.amplitude-(base H).amplitude) ≤
      4*((r.window H : ℚ)-((base H).window H : ℚ)+1) := by
  let A := (base H).amplitude
  let D := r.amplitude-A
  have pos : 0 ≤ D := sub_nonneg.mpr (minimum_amplitude hH fit)
  have lower := count_le_amplitude hH
  have middle : (H : ℚ)*D ≤ 2*(r.amplitude^2-A^2) := by
    have h := mul_nonneg (sub_nonneg.mpr lower) pos
    dsimp only [D,A] at *
    nlinarith only [h,sq_nonneg (r.amplitude-(base H).amplitude)]
  have high : r.amplitude^2 ≤ ((r.window H : ℕ):ℚ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have rounded : ((base H).window H : ℚ) < A^2+1 := by
    rw [base_ceiling hH]
    exact Nat.ceil_lt_add_one (sq_nonneg _)
  have one : (1 : ℚ) ≤ H := by exact_mod_cast hH
  have twice := mul_nonneg (sub_nonneg.mpr one) pos
  change ((H : ℚ)+1)*D ≤ _
  nlinarith only [middle,high,rounded,twice]

/-- For every exact-prefix candidate, the investment that can affect the
baseline's power class scales quadratically in the number of extra cells,
divided by H+1. The one-cell allowance accounts for ceiling rounding. -/
theorem quadratic_overhead {r : ResidueRow} {H : ℕ} (hH : 0 < H) (fit : r.FitsThrough H) :
    (base H).bill H ≤ 2*r.bill H +
      32*((r.window H : ℚ)-((base H).window H : ℚ)+1)^2/((H : ℚ)+1) := by
  let L : ℚ := H+1
  let D := r.amplitude-(base H).amplitude
  let G : ℚ := (r.window H : ℚ)-((base H).window H : ℚ)+1
  have lp : 0 < L := by dsimp [L]; positivity
  have dp : 0 ≤ D := sub_nonneg.mpr (minimum_amplitude hH fit)
  have bound : L*D ≤ 4*G := amplitude_premium hH fit
  apply (displacement_budget hH fit).trans
  apply add_le_add_right
  change 2*L*D^2 ≤ 32*G^2/L
  apply (le_div_iff₀ lp).2
  nlinarith only [pow_le_pow_left₀ (mul_nonneg lp.le dp) bound 2]

/-- On the same cutoffs, budgeting O((H+1)^((1+β)/2)) extra cells cannot give a
new O((H+1)^β) bill class. Constants in the budget may differ. -/
theorem rate_at_cutoff {r : ResidueRow} {H : ℕ} (hH : 0 < H) (fit : r.FitsThrough H)
    (C D β : ℝ) (overhead : (r.window H : ℝ)-((base H).window H : ℝ)+1 ≤ C*((H : ℝ)+1)^((1+β)/2))
    (paid : (r.bill H : ℝ) ≤ D*((H : ℝ)+1)^β) :
    ((base H).bill H : ℝ) ≤ (2*D+32*C^2)*((H : ℝ)+1)^β := by
  let x : ℝ := H+1
  let G : ℝ := (r.window H : ℝ)-((base H).window H : ℝ)+1
  have xp : 0 < x := by dsimp [x]; positivity
  have order : ((base H).window H : ℝ) ≤ (r.window H : ℝ) := by exact_mod_cast minimum_window hH fit
  have gp : 0 ≤ G := by dsimp [G]; linarith only [order]
  have square : (x^((1+β)/2))^2 = x*x^β := by
    rw [←Real.rpow_natCast,←Real.rpow_mul xp.le]
    rw [show (1+β)/2*((2 : ℕ) : ℝ) = 1+β by norm_num,Real.rpow_add xp,Real.rpow_one]
  have move : G ≤ C*x^((1+β)/2) := overhead
  have invest := pow_le_pow_left₀ gp move 2
  rw [mul_pow,square] at invest
  have transfer : G^2/x ≤ C^2*x^β := (div_le_iff₀ xp).2 (by nlinarith only [invest])
  have bound : ((base H).bill H : ℝ) ≤ 2*(r.bill H : ℝ)+32*G^2/x := by
    have q := (Rat.cast_le (K := ℝ)).mpr (quadratic_overhead hH fit)
    push_cast at q
    exact q
  change ((base H).bill H : ℝ) ≤ (2*D+32*C^2)*x^β
  change (r.bill H : ℝ) ≤ D*x^β at paid
  rw [mul_div_assoc] at bound
  calc
    _ ≤ _ := bound
    _ ≤ 2*(D*x^β)+32*(C^2*x^β) := add_le_add
      (mul_le_mul_of_nonneg_left paid (by norm_num)) (mul_le_mul_of_nonneg_left transfer (by norm_num))
    _ = _ := by ring

end CleanPeaches.WindowInvestment
