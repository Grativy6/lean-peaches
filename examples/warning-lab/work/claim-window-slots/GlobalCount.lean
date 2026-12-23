import AllAllowances
import DoubleLog
import BothEven

noncomputable section
namespace Window.Slots
open Window.K Window.Warning Window.Samples Window.Rung Finset

-- Cut the old double logarithm off at a proved threshold, then
-- pay at most 2k for the whole infinite tail.
def bands (k : ℕ) := (level k/(k-1)).log2+1
def ceiling (k : ℕ) := Difference.price k (bands k) + 2*k

theorem cover_level {k : ℕ} (hk : 16≤k) : level k ≤ Difference.height k (bands k) := by
  have lim := (Nat.div_lt_iff_lt_mul (by omega : 0<k-1)).mp
    (Nat.lt_log2_self (n:=level k/(k-1)))
  rw [mul_comm] at lim
  exact lim.le.trans (Nat.le_add_left _ _)

theorem global_bound {k : ℕ} (hk : 16≤k) (rows : Finset ℕ)
    (hits : ∀ n∈rows, Extra n k) : rows.card ≤ ceiling k := by
  let P := fun n : ℕ => n < 2^level k
  have first := Difference.envelope k (bands k) (by omega) (rows.filter P) (by
    intro n hn
    obtain ⟨mem,lt⟩ := mem_filter.mp hn
    exact ⟨lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) (cover_level hk)),hits _ mem⟩)
  have rest := tail hk (rows.filter fun n => ¬P n) (by
    intro n hn
    obtain ⟨mem,lo⟩ := mem_filter.mp hn
    have h := hits n mem
    have lt := (power_iff _ _).mp h
    exact ⟨(Nat.le_log2 (by omega : n≠0)).mpr (le_of_not_gt lo),h⟩)
  exact (card_filter_add_card_filter_not (s:=rows) P).symm.trans_le (Nat.add_le_add first rest)

-- For the two worked allowances the previous finite interval proof
-- also plugs directly into the argument with no table of simple roots.
set_option exponentiation.threshold 1200000 in
theorem sixteen_again (s : Finset ℕ) (hits : ∀ n∈s, Extra n 16) : s.card≤33 := by
  refine half_and_tail (by decide : 16≤16) ?_ s hits
  intro n h small
  exact (million_bits n (small.trans_le
    (Nat.pow_le_pow_right (by decide) (by decide : level 16≤1048572)))).mp h

set_option exponentiation.threshold 1200000 in
theorem eighteen_again (s : Finset ℕ) (hits : ∀ n∈s, Extra n 18) : s.card≤37 := by
  refine half_and_tail (by decide : 16≤18) ?_ s hits
  intro n h small
  exact (eighteen_million n (small.trans_le
    (Nat.pow_le_pow_right (by decide) (by decide : level 18≤1048578)))).mp h

theorem actual_costs :
    level 16=59136 ∧ level 18=74844 ∧ level 20=92400 ∧
    depth 16=10880 ∧ depth 18=13752 := by decide +kernel

end Window.Slots
