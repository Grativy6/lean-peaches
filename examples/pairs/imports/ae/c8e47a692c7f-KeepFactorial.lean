import BitBudget

/- The factorial can be kept at every allowance without estimating
   the individual binomial coefficients. -/
namespace EarlySignal
open Window.K
theorem first_two (x k : ℕ) :
    x^(k+1)+(k+1)*x^k ≤ (x+1)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = (x^(k+1)+(k+1)*x^k)*x + x^(k+1) := by ring
      _ ≤ (x+1)^(k+1)*x + (x+1)^(k+1) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ ih) (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by ring

theorem starts (k : ℕ) : k.factorial*2^k ≤ (k+1)^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.factorial_succ,pow_succ 2]
    calc
      _ = (k+1)*(k.factorial*2^k)*2 := by ring
      _ ≤ (k+1)*(k+1)^k*2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ih)
      _ = (k+1)^(k+1)+(k+1)*(k+1)^k := by ring
      _ ≤ _ := first_two _ _

theorem count (k n : ℕ) (fit : k≤n) :
    k.factorial*ways n k ≤ (n+1)^k := by
  induction n generalizing k with
  | zero =>
    rw [show k=0 by omega]
    decide
  | succ n ih =>
    by_cases full : k=n+1
    · subst k;rw [saturated _ _ le_rfl];exact starts _
    cases k with
    | zero => simp [zero_limit]
    | succ j =>
      rw [ways,mul_add]
      refine (Nat.add_le_add (ih (j+1) (by omega)) ?_).trans (first_two _ _)
      rw [Nat.factorial_succ,mul_assoc]
      exact Nat.mul_le_mul_left _ (ih j (by omega))

theorem charge {k n c u b : ℕ} (fit : k≤n) (pay : 2^c < k.factorial)
    (full : ways n k=2^b) (lo : n<2^u) : b+c < k*u := by
  apply (Nat.pow_lt_pow_iff_right (by decide : (1:ℕ)<2)).mp
  rw [pow_add,mul_comm k u,pow_mul,←full,mul_comm (ways n k)]
  exact (Nat.mul_lt_mul_of_pos_right pay (positive _ _)).trans_le
    ((count k n fit).trans (Nat.pow_le_pow_left lo _))
end EarlySignal
