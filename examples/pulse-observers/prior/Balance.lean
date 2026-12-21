import Compare

/- The one-dimensional search is bounded independently of all ten
   ceilings. The balance point minimizes total charges, including the read. -/
noncomputable section
namespace Balance
open Personal Ten Support Gentle Basket ExamplePrice Drain Set

variable (h : ℕ → ℝ)

theorem inc {x y : ℝ} (l : x ≤ y) : W h x ≤ W h y := by
  have p (i : ℕ) : level h x i ≤ level h y i := by
    unfold level
    split
    · exact le_rfl
    · apply min_le_min le_rfl
      split
      · exact mul_le_mul_of_nonneg_left l scale_pos.le
      · exact l
  have u := speed_pos
  unfold W spread early late
  gcongr <;> apply p

theorem falls {x y : ℝ} (zx : zone x) (zy : zone y) (lt : x < y) :
    change h y < change h x := by
  have p := Compare.decreasing (tail_pos.trans_le zx.1) lt
  have q := sub_le_sub_left (inc h lt.le) halfGap
  have g : Support.slope (halfGap-W h x) ≤ Support.slope (halfGap-W h y) := by
    rcases q.eq_or_lt with e|e
    · rw [e]
    exact (Compare.decreasing (sub_pos.mpr (inside h zy)) e).le
  unfold change rate meterRate
  linarith only [mul_lt_mul_of_pos_left p Ten.price_pos,
    mul_le_mul_of_nonneg_left g Ten.noise_pos.le]

theorem lev_cont (i : ℕ) : Continuous (fun x => level h x i) := by
  by_cases j : i = 16
  · simp [level,j,continuous_const]
  by_cases k : i = 14 ∨ i = 15
  · simp only [level,j,k,ite_true,ite_false]
    fun_prop
  · simp only [level,j,k,ite_false]
    fun_prop

theorem wave_cont : Continuous (W h) := by
  have l := lev_cont h
  unfold W spread early late
  fun_prop

theorem smooth_change {w : ℝ → ℝ} {x : ℝ} (v : Continuous w)
    (p : 0 < x) (q : 0 < halfGap-w x) :
    ContinuousAt (fun y => rate y-meterRate (w y)) x := by
  unfold rate meterRate Support.slope
  fun_prop (disch := positivity)

theorem change_cont : ContinuousOn (change h) (Icc Support.tail 0.6) := by
  intro x hx
  exact (smooth_change (wave_cont h) (tail_pos.trans_le hx.1)
    (sub_pos.mpr (inside h hx))).continuousWithinAt

theorem smooth_cost {v : ℝ → ℝ} {x : ℝ} (f : Continuous v) (p : 0 < v x) :
    ContinuousAt (fun y => cost (v y)) x := by
  unfold cost
  fun_prop (disch := positivity)

theorem smooth_total {v : ℝ → ℕ → ℝ} {w : ℝ → ℝ} {x : ℝ}
    (f : ∀ i, ContinuousAt (fun y => tariff (v y) i) x) (g : Continuous w)
    (p : 0 < halfGap-w x) :
    ContinuousAt (fun y => spend (v y) + bill (w y)) x := by
  unfold spend early late bill
  fun_prop (disch := positivity)

theorem sum_cont : ContinuousOn (T h) (Icc Support.tail 0.6) := by
  intro x hx
  have r (i : ℕ) : ContinuousAt (fun y => tariff (level h y) i) x :=
    smooth_cost (lev_cont h i) (valid h hx i).1
  exact (smooth_total r (wave_cont h)
    (sub_pos.mpr (inside h hx))).continuousWithinAt

theorem meter_bounds {x : ℝ} (z : zone x) :
    0.000005 < meterRate (W h x) ∧ meterRate (W h x) < 0.000008 := by
  obtain ⟨l,u⟩ := W_bounds h z
  have p := sub_pos.mpr (inside h z)
  have lo := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 183000)
    (show 183000 ≤ halfGap - W h x by linarith [heat_bounds.1]) 3
  have hi := pow_le_pow_left₀ p.le
    (show halfGap-W h x ≤ 192000 by linarith [heat_bounds.2.1]) 3
  unfold meterRate Support.slope
  constructor <;> field_simp <;> linarith [heat_bounds.2.2.1,heat_bounds.2.2.2]

theorem turn_exists :
    ∃ x, zone x ∧ change h x = 0 := by
  have p : 0 ≤ change h Support.tail := by
    have a : 0.000008 < rate Support.tail := by
      have t := tail_pos
      have w := pow_le_pow_left₀ t.le tail_bounds.2.le 3
      unfold rate Support.slope
      field_simp
      linarith [Ten.price_pos,Leaky.currency.1]
    exact sub_nonneg.mpr ((meter_bounds h left_zone).2.trans a).le
  have n : change h 0.6 ≤ 0 := by
    have a : rate 0.6 < 0.000005 := by
      unfold rate Support.slope
      linarith [Leaky.currency.2.1]
    exact sub_nonpos.mpr (a.trans (meter_bounds h right_zone).1).le
  exact intermediate_value_Icc' left_zone.2 (change_cont h)
    (show (0:ℝ) ∈ Icc _ _ from ⟨n,p⟩)

def turn := Classical.choose (turn_exists h)

theorem inside_turn : zone (turn h) := (Classical.choose_spec (turn_exists h)).1
theorem zero : change h (turn h) = 0 := (Classical.choose_spec (turn_exists h)).2

theorem only {x : ℝ} (z : zone x) (hit : change h x = 0) : x = turn h := by
  rcases lt_trichotomy x (turn h) with l|e|r
  · linarith [falls h z (inside_turn h) l,zero h]
  · exact e
  · linarith [falls h (inside_turn h) z r,zero h]

theorem first_expensive : B 3 < T h Support.tail := by
  have s : early (tariff (level h Support.tail)) = A*65 := by
    have fix (i : ℕ) (p : i < 14) : tariff (level h Support.tail) i = 65 := by
      rw [tariff,level,ite_eq_right (by omega : i ≠ 16),
        ite_eq_right (by omega : ¬(i=14 ∨ i=15)),min_eq_right (le_max_left _ _),last_paid]
    unfold early A
    rw [fix 1 (by decide),fix 3 (by decide),fix 5 (by decide),fix 7 (by decide),
      fix 9 (by decide),fix 11 (by decide),fix 13 (by decide)]
    unfold early
    ring
  have t : 0 ≤ late (tariff (level h Support.tail)) :=
    add_nonneg (mul_nonneg (sq_nonneg _) (cost_nonneg _)) (mul_nonneg speed_pos.le (cost_nonneg _))
  have f : 0.60 < bill 0 := by
    have x := heat_bounds.1
    have u := pow_le_pow_left₀ (by linarith : 0 ≤ halfGap) heat_bounds.2.1.le 2
    rw [bill,sub_zero,lt_div_iff₀ (by nlinarith : 0 < halfGap^2)]
    linarith [heat_bounds.2.2.1]
  have q := Rival.cheaper (W_bounds h left_zone).1 (inside h left_zone)
  have lo := mul_le_mul Leaky.currency.1.le
    (show 6*65 ≤ A*65+late (tariff (level h Support.tail)) by linarith [weights.1])
    (by norm_num) Ten.price_pos.le
  rw [T,spend,s]
  linarith [base_bounds.2.1]

end Balance
