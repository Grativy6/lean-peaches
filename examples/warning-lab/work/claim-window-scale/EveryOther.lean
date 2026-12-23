import Balanced
namespace Window.Scale
open Finset

def alt (i : ℕ) : ℤ := if i%2=0 then 1 else 0

theorem alternate (i : ℕ) : 2*alt i=1+(-1:ℤ)^i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ]
    unfold alt at *
    split <;> split at ih <;> omega

theorem half_row (n : ℕ) : 2*(∑ i∈range (n+2), ((n+1).choose i:ℤ)*alt i) = 2^(n+1) := by
  have total := congrArg (Nat.cast : ℕ → ℤ) (Nat.sum_range_choose (n+1))
  push_cast at total
  have balance := add_pow (-1:ℤ) 1 (n+1)
  rw [neg_add_cancel,zero_pow (by omega)] at balance
  simp only [one_pow,mul_one] at balance
  simp only [mul_comm ((-1:ℤ)^_)] at balance
  rw [mul_sum]
  calc
    _ = ∑ i ∈ range (n+2), (((n+1).choose i:ℤ) + ((n+1).choose i:ℤ)*(-1)^i) := by
      apply sum_congr rfl
      intro i _
      rw [mul_left_comm,alternate];ring
    _ = _ := by rw [sum_add_distrib,←balance,add_zero,total]

theorem pay_alt {n : ℕ} (hi : 1<n) : 2 ∣ weighted alt n := by
  by_cases odd : (n+1)%2=1
  · have z : weighted alt n=0 := by
      apply sum_eq_zero
      intro i it
      have l := mem_range.mp it
      unfold alt
      split <;> split <;> omega
    rw [z];exact dvd_zero _
  have e : 2*weighted alt n=2^n := by
    obtain ⟨r,eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    subst n
    have a := half_row r
    rw [←a,weighted]
    congr 1
    apply sum_congr rfl
    intro i it
    have l := mem_range.mp it
    unfold alt
    split <;> split <;> first | omega | simp
  have p : (4:ℤ) ∣ 2^n := pow_dvd_pow (2:ℤ) (by omega : 2≤n)
  omega

end Window.Scale
