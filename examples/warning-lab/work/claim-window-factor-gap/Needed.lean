import LargeFactor
noncomputable section
namespace Window.FactorGap
open Finset Window.K Window.Warning Window.Center

variable {n k t a : ℕ}

theorem from_scale (ht : 1≤t) (enough : t*k≤n) : t^k≤n.choose k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ] at enough
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    have u := ih (show t*k≤m by omega)
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
    rw [←Nat.add_one_mul_choose_eq,pow_succ,mul_assoc,mul_comm (m+1)]
    rw [←Nat.mul_succ] at enough
    exact Nat.mul_le_mul u enough

theorem step6 (k : ℕ) (large : 16≤k) :
    6*(3*k).choose k ≤ (3*(k+1)).choose (k+1) := by
  have r : 6*((2*k+1)*(2*k+2)) ≤ 3*(3*k+1)*(3*k+2) := by
    nlinarith [Nat.mul_le_mul_right k large]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2*k+1)*(2*k+2) by positivity)
  rw [reference_step,←mul_assoc,mul_comm _ 6]
  exact Nat.mul_le_mul_right _ r

theorem close_size (large : 16≤k) : 2^(5*k)≤((3*k).choose k)^2 := by
  induction k,large using Nat.le_induction with
  | base =>
    rw [←standard_choose,←show (along (3*16) 16).1 = choose (3*16) 16 by rw [along_exact]]
    decide +kernel
  | succ k le ih =>
    rw [Nat.mul_succ,pow_add,mul_comm]
    have e := Nat.pow_le_pow_left (step6 k le) 2
    rw [mul_pow] at e
    exact (Nat.mul_le_mul (by decide) ih).trans e

theorem minimum (kn : 16≤k) (h : 3*k≤n) (q : n.choose k≤2^a) : 5*k≤2*a := by
  have hi := Nat.pow_le_pow_left ((Nat.choose_le_choose k h).trans q) 2
  rw [←pow_mul,mul_comm a 2] at hi
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp ((close_size kn).trans hi)

theorem distant (ok : 2^t*k≤n) (q : n.choose k≤2^a) : t*k≤a := by
  have l := (from_scale (Nat.two_pow_pos t) ok).trans q
  rw [←pow_mul] at l
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp l

end Window.FactorGap
