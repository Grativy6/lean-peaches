import StripeInterpolation

noncomputable section
namespace Stripes.Mirror
open Polynomial

/-- A cleared regular sum as a polynomial in the *allowance*.
    The scale M! clears the falling-factorial weights simultaneously. -/
def regularPoly (M a : ℕ) : ℕ → ℤ[X]
  | 0 => C (M.factorial:ℤ)
  | i+1 => C ((a:ℤ)-((i:ℤ)+1)) * regularPoly M a i +
      C ((-2:ℤ)^(i+1)*(M.factorial / (i+1).factorial:ℕ)*(base i).eval (a:ℤ)) * base i

theorem base_eval (k i : ℕ) :
    (base i).eval (k:ℤ) = (k.choose (i+1):ℤ)*(i+1).factorial := by
  by_cases lt : i < k
  · apply mul_right_cancel₀ (show ((k-(i+1)).factorial:ℤ)≠0 by simp [Nat.factorial_ne_zero])
    rw [base_later i k lt]
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial lt).symm
  rw [base_zero i k (by omega),Nat.choose_eq_zero_of_lt (by omega : k < i+1)]
  simp

theorem regular_at (k a M n : ℕ) (le : n ≤ M) :
    (regularPoly M a n).eval (k:ℤ) = M.factorial * (segment k n).eval (a:ℤ) := by
  induction n with
  | zero => simp [regularPoly,segment]
  | succ i ih =>
    have fact := congrArg (Nat.cast : ℕ → ℤ) (Nat.div_mul_cancel (Nat.factorial_dvd_factorial le))
    rw [Nat.cast_mul] at fact
    rw [regularPoly,eval_add,eval_mul,eval_C,ih (by omega),eval_mul,eval_C,base_eval k i,
      segment,eval_add,eval_mul,eval_sub,eval_X,eval_C,eval_mul,eval_C,w]
    linear_combination
      (-2:ℤ)^(i+1)*(base i).eval (a:ℤ)*(k.choose (i+1):ℤ)*fact

theorem base_degree (n : ℕ) : (base n).natDegree ≤ n+1 := by
  induction n with
  | zero => simp [base]
  | succ i ih =>
    rw [base]
    apply natDegree_mul_le.trans
    rw [natDegree_X_sub_C]
    omega

theorem regular_degree (M a n : ℕ) : (regularPoly M a n).natDegree ≤ n := by
  induction n with
  | zero => simp [regularPoly]
  | succ i ih =>
    rw [regularPoly]
    exact (natDegree_add_le _ _).trans (max_le
      ((natDegree_C_mul_le _ _).trans (ih.trans (Nat.le_succ _)))
      ((natDegree_C_mul_le _ _).trans (base_degree i)))

theorem slope_at (n b : ℕ) (lo : b ≤ n) :
    (derivative (base n)).eval (b:ℤ) =
      (b.factorial:ℤ)*(-1:ℤ)^(n-b)*(n-b).factorial := by
  induction n with
  | zero => simp [base,Nat.eq_zero_of_le_zero lo]
  | succ i ih =>
    rw [base,derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,
      eval_add,eval_mul,eval_sub,eval_X,eval_C]
    rcases lo.eq_or_lt with h|h
    · subst b
      rw [base_sample]
      simp
    · have l : b ≤ i := by omega
      rw [base_zero i b l,ih l,Nat.succ_sub l,pow_succ,Nat.factorial_succ,
          Nat.cast_mul,Nat.cast_succ,Nat.cast_sub l]
      ring

end Stripes.Mirror
