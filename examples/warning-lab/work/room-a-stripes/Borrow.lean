import Prescribe

namespace Stripes.Lift
open Finset

theorem choose_order {N i r n : ℕ} (ord : OrderTwo n N) (hi : OrderTwo r i)
    (low : r ≤ n) (bound : i ≤ 2^n) : OrderTwo (n-r) (N.choose i) := by
  cases N with
  | zero => exact False.elim (ord.ne_zero (by simp))
  | succ N =>
    cases i with
    | zero => exact False.elim (hi.ne_zero (by simp))
    | succ i =>
      have dv : 2^n ∣ N+1 := by exact_mod_cast ord.lower
      have odd : ¬(2:ℤ) ∣ (N.choose i:ℤ) := by
        exact_mod_cast lower_bits_odd le_rfl dv i bound
      have h := ord.mul (OrderTwo.unit odd)
      rw [← Nat.cast_mul, Nat.add_one_mul_choose_eq,Nat.cast_mul,mul_comm,
        show n+0 = r+(n-r) by omega] at h
      exact hi.cancel h

theorem choose_high {N i r n : ℕ} (ord : OrderTwo n N) (low : r ≤ n)
    (nd : ¬ 2^r ∣ i) : (2:ℤ)^(n-r+1) ∣ (N.choose i : ℤ) := by
  obtain ⟨e,eq⟩ := OrderTwo.exists_of_ne (show (i:ℤ) ≠ 0 by
    intro bad
    have : i = 0 := by omega
    exact nd (by rw [this];simp))
  have lt : e < r := by
    by_contra! h
    exact nd (by exact_mod_cast dvd_trans (pow_dvd_pow (2:ℤ) h) eq.lower)
  apply eq.cancel_lower
  apply dvd_trans (pow_dvd_pow _ (by omega : e+(n-r+1) ≤ n))
  cases i with
  | zero => simp
  | succ i =>
    cases N with
    | zero => simp
    | succ N =>
      rw [mul_comm,← Nat.cast_mul,← Nat.add_one_mul_choose_eq,Nat.cast_mul]
      exact dvd_mul_of_dvd_left ord.lower _

/-- With a low block x shorter than 2^r, at most one term of
    Vandermonde can use the full r-bit divisor. -/
theorem unique_borrow {N M n r x y : ℕ} (ord : OrderTwo n N) (hit : OrderTwo r M)
    (low : r ≤ n) (bound : M ≤ 2^n) (small : x < 2^r) (part : y ≤ x)
    (unit : ¬(2:ℤ) ∣ (x.choose y:ℤ)) :
    OrderTwo (n-r) ((x+N).choose (M+y)) := by
  have dv : 2^r ∣ M := by exact_mod_cast hit.lower
  have pos : 0 < M := by have := hit.ne_zero; omega
  have big := Nat.le_of_dvd pos dv
  have mem : y ∈ range (M+y+1) := mem_range.mpr (by omega)
  rw [Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Nat.cast_sum,
      ← add_sum_erase _ _ mem, Nat.add_sub_cancel, Nat.cast_mul]
  apply OrderTwo.add
  · rw [mul_comm]
    exact (choose_order ord hit low bound).mul (OrderTwo.unit unit)
  apply dvd_sum
  intro i hi
  obtain ⟨diff,_⟩ := mem_erase.mp hi
  by_cases smaller : i ≤ x
  · have nd : ¬ 2^r ∣ M+y-i := by
      intro bad
      have h : i ≡ M+y [MOD 2^r] := (Nat.modEq_iff_dvd' (by omega : i ≤ M+y)).mpr bad
      have z : M+y ≡ y [MOD 2^r] := by
        simpa using (Nat.modEq_zero_iff_dvd.mpr dv).add_right y
      exact diff ((h.trans z).eq_of_lt_of_lt (by omega) (by omega))
    rw [Nat.cast_mul]
    exact dvd_mul_of_dvd_right (choose_high ord low nd) _
  · simp [Nat.choose_eq_zero_of_lt (by omega : x < i)]

/-- A single bit in position r after removing the low block. -/
theorem forced_bit {x b r : ℕ} (small : b < 2^r) (rem : x % 2^(r+1) = 2^r+b) :
    OrderTwo r ((x-b:ℕ):ℤ) := by
  have eq : x = 2^(r+1)*(x/2^(r+1))+(2^r+b) := by
    rw [← rem,Nat.div_add_mod]
  have sub : x-b=2^r+2^(r+1)*(x/2^(r+1)) := by omega
  rw [sub,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  exact (OrderTwo.pow _).add (dvd_mul_right _ _)

theorem forced_ge {x b r : ℕ} (rem : x % 2^(r+1) = 2^r+b) : 2^r+b ≤ x :=
  rem ▸ Nat.mod_le x (2^(r+1))

theorem bit_choose {x b r : ℕ} (small : b < 2^r) (rem : x % 2^(r+1) = 2^r+b) :
    ¬(2:ℤ) ∣ (x.choose (2^r):ℤ) := by
  have h := special_change b le_rfl (forced_bit small rem)
  have le := forced_ge rem
  rw [Nat.sub_add_cancel (by omega : b≤x),Nat.sub_self,add_zero,w,w,
    Nat.choose_eq_zero_of_lt small,Nat.cast_zero,mul_zero,sub_zero] at h
  have z : OrderTwo 0 (x.choose (2^r):ℤ) := (OrderTwo.signed_pow _).cancel h
  simpa only [zero_add,pow_one] using z.upper

end Stripes.Lift
