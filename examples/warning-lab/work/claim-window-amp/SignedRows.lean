import TopTerm
namespace Window.Amp
open Finset Window.K

-- The polynomial value at -t. This formula only evaluates ordinary
-- binomial coefficients with nonnegative inputs of size at most t+k.
def shade (k t : ℕ) : ℤ :=
  ∑ i ∈ range (k+1), (-1:ℤ)^i * (top i (t+i-1):ℤ)

theorem at_zero (k : ℕ) : shade k 0=1 := by
  rw [shade,sum_eq_single_of_mem 0 (mem_range.mpr (by omega : 0<k+1))]
  · simp [top_eq]
  intro i _ ne
  rw [top_eq,Nat.choose_eq_zero_of_lt (by omega : 0+i-1 < i)]
  simp

theorem first (t : ℕ) : shade 0 t=1 := by simp [shade,top_eq]

theorem add_last (k t : ℕ) :
    shade (k+1) t = shade k t + (-1:ℤ)^(k+1)*((t+k).choose (k+1):ℤ) := by
  rw [shade,shade,sum_range_succ,top_eq,←Nat.add_assoc,Nat.add_sub_cancel]

theorem backwards (k t : ℕ) : shade (k+1) t=shade (k+1) (t+1)+shade k (t+1) := by
  induction k with
  | zero =>
    rw [add_last,add_last,first,first]
    simp
    ring
  | succ k ih =>
    rw [add_last,add_last (k+1) (t+1),ih,add_last k (t+1),
      show t+1+(k+1)=t+(k+1)+1 by omega,Nat.choose_succ_succ']
    push_cast
    rw [show t+1+k=t+(k+1) by omega]
    ring

theorem minus_one (k : ℕ) : shade k 1 = if Even k then 1 else 0 := by
  induction k with
  | zero => simp [first]
  | succ k ih =>
    have h := backwards k 0
    rw [at_zero,ih] at h
    by_cases q : Even k
    · simp [Nat.even_add_one,q] at h ⊢
      omega
    · simp [Nat.even_add_one,q] at h ⊢
      omega

end Window.Amp
