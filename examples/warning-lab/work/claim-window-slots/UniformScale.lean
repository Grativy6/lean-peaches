import LongSuffix

namespace Window.Slots
open Window.Difference

-- One closed threshold across all allowances from 16 upward.
def level (k : ℕ) := 33*k*samples k

theorem funded {k : ℕ} (hk : 16≤k) : threshold k ≤ level k := by
  have low : k≤samples k := by rw [sample_eq];omega
  have big := Nat.mul_le_mul_right (samples k) hk
  unfold threshold depth price level
  nlinarith

theorem comparison {k : ℕ} (hk : 21≤k) :
    (16*k+38)*(33*k) + (16*k+1)*(16*k+2) < 27*(k-1)*(33*k) := by
  have h := Nat.mul_le_mul_right k hk
  have e : (k-1)*k + k = k*k := by
    rw [←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  nlinarith

theorem uniform {k : ℕ} (hk : 16≤k) : Paid k 0 (level k) := by
  refine ⟨le_trans (by have := fee_paid k;omega : cost k+0≤threshold k) (funded hk),?_⟩
  by_cases big : 21≤k
  · have small : 3*(16*k+1)+allowance k ≤ (16*k+1)*(16*k+2)*samples k := by
      have bill : (16*k+2)*(cost k+2)+6 ≤ (16*k+2)*samples k := by
        rw [sample_eq]
        nlinarith
      have a := Nat.mul_le_mul_left (16*k+1) bill
      unfold allowance
      nlinarith only [a]
    have pos : 0<samples k := by rw [sample_eq];omega
    have edge := Nat.mul_lt_mul_of_pos_right (comparison big) pos
    unfold level
    nlinarith only [small,edge]
  · interval_cases k <;> decide +kernel

-- Optimal integer multiplier for THESE sufficient inequalities.
-- This says nothing about optimality of the actual hit bound.
theorem multiplier_iff (c : ℕ) :
    (∀ k : ℕ, 16≤k → Paid k 0 (c*k*samples k)) ↔ 33≤c := by
  constructor
  · intro h
    by_contra! fail
    have pay := (h 16 le_rfl).later le_rfl
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 16 (by omega : c≤32)))
    exact (by decide +kernel :
      ¬ ((16*16+38)*(32*16*samples 16)+3*(16*16+1)+allowance 16 <
        27*((16-1)*(32*16*samples 16)))) pay.spare
  · intro le k hk
    exact (uniform hk).later hk (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ le))

end Window.Slots
