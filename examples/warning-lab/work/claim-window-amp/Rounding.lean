import Pattern
namespace Window.Amp
open Window.Center

theorem growth {k : ℕ} (lo : 4≤k) :
    6*(3*k).choose k ≤ (3*(k+1)).choose (k+1) := by
  have le : (2*k+1)*(2*k+2)*6 ≤ 3*(3*k+1)*(3*k+2) := by
    nlinarith [Nat.mul_le_mul_left k lo]
  apply Nat.le_of_mul_le_mul_left _ (show 0<(2*k+1)*(2*k+2) by positivity)
  rw [reference_step,←mul_assoc]
  exact Nat.mul_le_mul_right _ le

theorem enough_at_three {k : ℕ} (lo : 3≤k) :
    9*k*4^k < 32*(3*k).choose k := by
  rcases lo.eq_or_lt with e|lt
  · subst k;decide
  clear lo
  induction k,lt using Nat.le_induction with
  | base => decide
  | succ k lo ih =>
    calc
      _ = (9*(k+1)*4)*4^k := by rw [pow_succ];ring
      _ ≤ 6*(9*k*4^k) := by rw [←mul_assoc 6];exact Nat.mul_le_mul_right _ (by omega)
      _ < 6*(32*(3*k).choose k) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ ≤ _ := by rw [mul_left_comm];exact Nat.mul_le_mul_left _ (growth lo)

theorem reference {k : ℕ} (lo : 2≤k) : 3*k*L k < (3*k).choose k := by
  rcases lo.eq_or_lt with e|lt
  · subst k;decide +kernel
  have h := Nat.mul_le_mul_left (3*k) (Window.Block.lcm_band k lt)
  apply Nat.lt_of_mul_lt_mul_left (a:=32)
  exact lt_of_eq_of_lt (by ring : 32*(3*k*L k)=3*k*(32*L k))
    (h.trans_lt (by rw [show 3*k*(3*4^k)=9*k*4^k by ring];exact enough_at_three lt))

theorem density {k n m : ℕ} (hk : 0<k) (lo : k≤n) (le : n≤m) :
    m*n.choose k ≤ n*m.choose k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  cases n with
  | zero => omega
  | succ n =>
    cases m with
    | zero => omega
    | succ m =>
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos j)
      rw [mul_assoc,←Nat.add_one_mul_choose_eq,mul_assoc (n+1),←Nat.add_one_mul_choose_eq,
        ←mul_assoc,←mul_assoc,mul_comm (m+1)]
      exact Nat.mul_le_mul_left _ (Nat.choose_le_choose j (by omega))

-- Resolve the strict integer endpoint. This removes the outer
-- binomial coefficient entirely from the capacity comparison.
theorem no_rounding {k n : ℕ} (hk : 0<k) (far : 3*k<n) :
    gap k n*L k < top k n := by
  rw [top_eq]
  by_cases single : k=1
  · rw [single,Nat.choose_one_right,show L 1=1 by decide +kernel,mul_one]
    unfold gap
    omega
  have a := Nat.mul_lt_mul_of_pos_left (reference (by omega : 2≤k)) (by omega : 0<n)
  have b := a.trans_le (density hk (by omega) far.le)
  apply Nat.lt_of_mul_lt_mul_left (a:=3*k)
  apply lt_of_le_of_lt _ b
  rw [mul_left_comm n]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by unfold gap;omega))

end Window.Amp
