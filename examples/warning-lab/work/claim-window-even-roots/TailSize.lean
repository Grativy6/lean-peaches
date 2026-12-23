import Leftover
namespace Window.EvenRoot
open Finset Window.Turn

def budget (s : ℕ) (f : ℕ → ℤ) := ∑ i∈range (s+1), |f i|

theorem enough_money {s j : ℕ} {f : ℕ → ℤ} (l : j≤s) :
    |f j| ≤ budget s f :=
  single_le_sum (f:=fun i => |f i|) (fun _ _ => abs_nonneg _)
    (mem_range.mpr (Nat.lt_succ_of_le l))

theorem bound {x : ℤ} {f : ℕ → ℤ} {s j : ℕ}
    (xp : 1≤x) (init : ∀ i<j, f i=0) :
    |form s f x| ≤ budget s f * x^(s-j) := by
  have non : 0≤x := by omega
  rw [form,budget,sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul,abs_pow,abs_of_nonneg non]
  rcases lt_or_ge i j with l|l
  · rw [init i l,abs_zero,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ xp (by omega)) (abs_nonneg _)

-- Retain the leading term and bound all the others at once. Multiplying
-- the error by x avoids a negative exponent for a constant polynomial.
theorem off_head {x : ℤ} {f : ℕ → ℤ} {s j : ℕ}
    (xp : 1≤x) (l : j≤s) (init : ∀ i<j, f i=0) :
    x*|form s f x-f j*x^(s-j)| ≤ budget s f * x^(s-j) := by
  have non : 0≤x := by omega
  have dec := sum_erase_add (range (s+1)) (fun i => f i*x^(s-i))
    (mem_range.mpr (Nat.lt_succ_of_le l))
  rw [form,←dec,add_sub_cancel_right,←abs_of_nonneg non,←abs_mul,abs_of_nonneg non,mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [budget,sum_mul]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (erase_subset j (range (s+1))) (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro i hi
  have ne := (mem_erase.mp hi).1
  have sm := mem_range.mp (mem_of_mem_erase hi)
  rcases lt_or_ge i j with a|a
  · simp [init i a]
  rw [abs_mul,abs_of_nonneg non,abs_mul,abs_pow,abs_of_nonneg non,mul_left_comm,←pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ xp (by omega)) (abs_nonneg _)

theorem half_unit {x : ℤ} {f : ℕ → ℤ} {s j : ℕ}
    (xp : 1≤x) (l : j≤s) (init : ∀ i<j, f i=0) (paid : 2*budget s f≤x) :
    2*|form s f x-f j*x^(s-j)| ≤ x^(s-j) := by
  have a := off_head xp l init
  apply le_of_mul_le_mul_left _ (by omega : 0<x)
  have g := mul_le_mul_of_nonneg_right paid (show 0≤x^(s-j) from pow_nonneg (by omega) _)
  linarith only [a,g]

theorem signed {x : ℤ} {f : ℕ → ℤ} {s j : ℕ}
    (xp : 1≤x) (l : j≤s) (init : ∀ i<j, f i=0) (nz : f j≠0) (paid : 2*budget s f≤x) :
    (form s f x>0 ↔ f j>0) ∧ (form s f x<0 ↔ f j<0) := by
  have a := half_unit xp l init paid
  have p : 0<x^(s-j) := pow_pos (by omega) _
  have v := le_abs_self (form s f x-f j*x^(s-j))
  have w := neg_le_abs (form s f x-f j*x^(s-j))
  rcases lt_or_gt_of_ne nz with neg|pos
  · have := mul_le_mul_of_nonneg_right (by omega : f j ≤ -1) p.le
    omega
  · have := mul_le_mul_of_nonneg_right (by omega : 1 ≤ f j) p.le
    omega

end Window.EvenRoot
