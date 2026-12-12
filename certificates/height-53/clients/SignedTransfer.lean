import clients.SignedCells

/-! The tent pair pays for the absolute error from the positive part of
any linear combination. Negating the coefficients exchanges the signs. -/
noncomputable section
namespace CleanPeaches.SignedTent
open Finset Tent MeasureTheory WalkScale

theorem inner {b H N : ℕ} (bp : 0 < b) (half : 2*H ≤ N) (x y : ℝ) :
    ((N:ℝ)/4) * full b x y H ≤
      ∫ t in (0:ℝ)..(N:ℝ), paired N t * |signal b x y t| := by
  have nn := Nat.cast_nonneg (α:=ℝ) N
  have hi : (H:ℝ) ≤ (N:ℝ)/2 := (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    (by rw [mul_comm]; exact_mod_cast half)
  have hp := Nat.cast_nonneg (α:=ℝ) H
  have ok (t : ℝ) : 0 ≤ paired N t * |signal b x y t| := by
    rcases lt_or_ge t 1 with h|h
    · simp [below bp x y h]
    · exact mul_nonneg (paired_bounds h N).1 (abs_nonneg _)
  rw [full,← cells b x y (fun u ↦ |u|),← intervalIntegral.integral_const_mul]
  have mul (z : ℝ) (p : 0 ≤ z) :=
    (integrable bp x y p).abs.continuousOn_mul (continuous_paired N).continuousOn
  refine le_trans ?_ (intervalIntegral.integral_mono_interval le_rfl hp
    (hi.trans (half_le_self nn)) (.of_forall ok) (mul N nn))
  apply intervalIntegral.integral_mono_on hp ((integrable bp x y hp).abs.const_mul _) (mul _ hp)
  intro t ht
  rcases lt_or_ge t 1 with h|h
  · simp [below bp x y h]
  · exact mul_le_mul_of_nonneg_right (paid h (ht.2.trans hi)) (abs_nonneg _)

theorem outer {b : ℕ} (bp : 0 < b) (N : ℕ) (x y : ℝ) :
    (∫ t in (0:ℝ)..(N:ℝ), paired N t * |signal b x y t|) ≤
      3*(N:ℝ)*side b x y N + 3*(|x| * b + |y|)*(N:ℝ)^2 := by
  let f := signal b x y
  have pos := Nat.cast_nonneg (α:=ℝ) N
  have int := integrable bp x y pos
  have p : IntervalIntegrable (fun t ↦ |f t|+f t) volume 0 (N:ℝ) := int.abs.add int
  have sum : (∫ t in (0:ℝ)..(N:ℝ), |f t|+f t) = 2 * side b x y N := by
    unfold f
    rw [cells b x y (fun u ↦ |u|+u),side,mul_sum]
    apply sum_congr rfl
    intro i _
    rcases le_total 0 (row b x y i) with le|le
    · rw [max_eq_right le,abs_of_nonneg le,two_mul]
    · rw [max_eq_left le,abs_of_nonpos le,neg_add_cancel,mul_zero]
  have wm := int.continuousOn_mul (continuous_paired N).continuousOn
  have wa := int.abs.continuousOn_mul (continuous_paired N).continuousOn
  have cmp :
      (∫ t in (0:ℝ)..(N:ℝ), paired N t * |f t|) ≤
      ∫ t in (0:ℝ)..(N:ℝ), (3*(N:ℝ)/2)*(|f t|+f t) - paired N t*f t := by
    apply intervalIntegral.integral_mono_on pos wa ((p.const_mul _).sub wm)
    intro t _
    rcases lt_or_ge t 1 with h|h
    · simp [f,below bp x y h]
    · have g := mul_le_mul_of_nonneg_right (paired_bounds h N).2
        (show 0 ≤ |f t|+f t by linarith only [neg_le_abs (f t)])
      linarith only [g]
  rw [intervalIntegral.integral_sub (p.const_mul _) wm,
    intervalIntegral.integral_const_mul,sum] at cmp
  unfold f at cmp
  linarith only [cmp,(abs_le.mp (budget bp x y N)).1]

theorem transfer {b H N : ℕ} (bp : 0 < b) (np : 0 < N) (half : 2*H ≤ N) (x y : ℝ) :
    full b x y H ≤ 12*side b x y N + 12*(|x| * b + |y|)*(N:ℝ) := by
  have h := (inner bp half x y).trans (outer bp N x y)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (N:ℝ))
  linarith only [h]

end CleanPeaches.SignedTent
