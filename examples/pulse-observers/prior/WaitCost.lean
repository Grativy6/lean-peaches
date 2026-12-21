import Meter

/- One read from an external probe, with the earlier payouts retained.
   Before the first wrap disagreement the price is P*n + A/n².
   Prove the integer minimum without rounding a continuous optimum. -/
noncomputable section
namespace WaitCost
open Meter

def bill (P A x : ℝ) : ℝ := P*x + A/x^2
def saving (A m x : ℝ) : ℝ := A/m^2 * (1/x + m/x^2)

theorem difference {P A x m : ℝ} (px : 0<x) (pm : 0<m) :
    bill P A x - bill P A m = (x-m)*(P-saving A m x) := by
  unfold bill saving
  field_simp
  ring

theorem saving_decreases {A m x y : ℝ} (a : 0<A) (r : 0<m)
    (p : 0<x) (e : x≤y) : saving A m y ≤ saving A m x := by
  unfold saving
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (one_div_le_one_div_of_le p e)
    (div_le_div_of_nonneg_left r.le (by positivity) (pow_le_pow_left₀ p.le e 2))

/-- Adjacent strict comparisons with a candidate m suffice for all
    positive integers, since the secant saving is decreasing. -/
theorem minimum {P A : ℝ} {m : ℕ} (a : 0<A) (h : 1<m)
    (before : P < saving A m ((m:ℝ)-1)) (after : saving A m ((m:ℝ)+1) < P)
    (n : ℕ) (pn : 0<n) (ne : n≠m) : bill P A m < bill P A n := by
  have x : 0<(n:ℝ) := by positivity
  have y : 0<(m:ℝ) := by positivity
  rw [← sub_pos, difference x y]
  rcases lt_or_gt_of_ne ne with l|g
  · have u : (n:ℝ)+1 ≤ m := by exact_mod_cast l
    have v : (n:ℝ) ≤ (m:ℝ)-1 := by linarith
    have z := before.trans_le (saving_decreases a y x v)
    exact mul_pos_of_neg_of_neg (by linarith) (sub_neg.mpr z)
  · have u : (m:ℝ)+1 ≤ n := by exact_mod_cast g
    have z := lt_of_le_of_lt (saving_decreases a y (by positivity) u) after
    exact mul_pos (by linarith) (sub_pos.mpr z)

/-- The same precision at a specified endpoint separation after n
    deposits, expressed in terms of the first-pulse price. -/
theorem wait_factor {h x y n : ℝ} :
    energy h (n*x) (n*y) = energy h x y / n^2 := by
  rw [energy,energy,← mul_sub,mul_pow,mul_comm (n^2)]
  simp only [div_eq_mul_inv,mul_inv,mul_assoc]

/-- A possible payout disagreement later cannot lower the minimum
    if the price of the pulses alone has already exceeded it. -/
theorem across_wrap {P A : ℝ} {m horizon : ℕ} {probe : ℕ → ℝ}
    (p : 0<P) (a : 0<A) (h : 1<m) (hm : m<horizon)
    (early : ∀ i : ℕ, 0 < i → i < horizon → probe i = A/(i:ℝ)^2)
    (nonneg : ∀ i : ℕ, horizon ≤ i → 0 ≤ probe i)
    (before : P < saving A m ((m:ℝ)-1)) (after : saving A m ((m:ℝ)+1) < P)
    (late : bill P A m < P*horizon) (n : ℕ) (pn : 0<n) (ne : n≠m) :
    P*m + probe m < P*n + probe n := by
  rw [early m (by omega) hm]
  by_cases u : n<horizon
  · rw [early n pn u]
    exact minimum a h before after n pn ne
  · have l := mul_le_mul_of_nonneg_left (show (horizon:ℝ) ≤ n by exact_mod_cast le_of_not_gt u) p.le
    exact late.trans_le (l.trans (le_add_of_nonneg_right (nonneg n (le_of_not_gt u))))

end WaitCost
