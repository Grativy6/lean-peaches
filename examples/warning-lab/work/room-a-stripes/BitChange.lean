import OrderTwo

namespace Stripes
open Finset

/-- Below J=2^r, all the nonconstant coefficients in Vandermonde's sum
    are divisible by one extra power of two. -/
theorem earlier_choose {n r N i : ℕ} (low : r ≤ n) (dv : 2^n ∣ N)
    (pos : 0 < i) (lt : i < 2^r) : 2^(n-r+1) ∣ N.choose i := by
  cases r with
  | zero => simp only [pow_zero] at lt; omega
  | succ r =>
    have main : 2^n ∣ i*N.choose i := by
      cases N with
      | zero => simp [Nat.choose_eq_zero_of_lt pos]
      | succ N =>
        cases i with
        | zero => omega
        | succ i =>
          rw [mul_comm,← Nat.add_one_mul_choose_eq]
          exact dvd_mul_of_dvd_left dv _
    have h := small_factor r i pos lt main
    apply Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2^r)
    rw [← pow_add,show r+(n-(r+1)+1)=n by omega]
    exact h

theorem lower_bits_odd {N n r : ℕ} (low : r ≤ n) (dv : 2^n ∣ N+1)
    (i : ℕ) (lt : i < 2^r) : ¬2 ∣ N.choose i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have even : 2 ∣ (N+1).choose (i+1) :=
      dvd_trans (dvd_pow_self _ (by omega : n-r+1 ≠ 0))
        (earlier_choose low dv (by omega) lt)
    rw [Nat.choose_succ_succ] at even
    exact fun h => ih (by omega) ((Nat.dvd_add_iff_left h).mpr even)

theorem choose_at_power {N n r : ℕ} (low : r ≤ n) (ord : OrderTwo n N) :
    OrderTwo (n-r) (N.choose (2^r)) := by
  cases N with
  | zero => exact False.elim (ord.ne_zero (by simp))
  | succ N =>
    have dv : 2^n ∣ N+1 := by exact_mod_cast ord.lower
    have pos : 0 < 2^r := by positivity
    have odd : ¬(2:ℤ) ∣ (N.choose (2^r-1):ℤ) := by
      exact_mod_cast lower_bits_odd low dv _ (by omega : 2^r-1<2^r)
    have eq := Nat.add_one_mul_choose_eq N (2^r-1)
    rw [Nat.sub_add_cancel pos] at eq
    have c := congrArg (Nat.cast : ℕ → ℤ) eq
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at c
    have h := ord.mul (OrderTwo.unit odd)
    rw [c,mul_comm,show n+0=r+(n-r) by omega] at h
    exact (OrderTwo.pow r).cancel h

theorem choose_middle (k : ℕ) {N n r : ℕ} (low : r ≤ n) (dv : 2^n ∣ N) :
    ∃ t : ℕ, 2^(n-r+1) ∣ t ∧
    (N+k).choose (2^r) = N.choose (2^r) + t + k.choose (2^r) := by
  have pos : 0 < 2^r := by positivity
  rw [Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ']
  simp only [Nat.choose_zero_right,one_mul,Nat.sub_zero]
  generalize h : 2^r = j at *
  cases j with
  | zero => omega
  | succ j =>
    rw [sum_range_succ, Nat.sub_self,Nat.choose_zero_right,mul_one,add_comm _ (N.choose _)]
    refine ⟨_,?_,rfl⟩
    apply dvd_sum
    intro i hi
    have le := mem_range.mp hi
    exact dvd_mul_of_dvd_left (earlier_choose low dv (by omega) (by omega : i+1<2^r)) _

/-- Exact change in the special weight when k is increased by N. -/
theorem special_change (k : ℕ) {N n r : ℕ} (low : r ≤ n) (ord : OrderTwo n N) :
    OrderTwo (2^r+(n-r)) (w (N+k) (2^r) - w k (2^r)) := by
  have dv : 2^n ∣ N := by exact_mod_cast ord.lower
  obtain ⟨t,ht,eq⟩ := choose_middle k low dv
  have high : (2:ℤ)^(n-r+1) ∣ (t:ℤ) := by exact_mod_cast ht
  rw [w,w,← mul_sub,eq,Nat.cast_add,Nat.cast_add,add_sub_cancel_right]
  exact (OrderTwo.signed_pow _).mul ((choose_at_power low ord).add high)

end Stripes
