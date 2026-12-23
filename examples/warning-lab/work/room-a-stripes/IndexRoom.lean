import PairedDenominators

namespace Stripes.Expansion
open Window.K

variable {a b i k m p v : ℕ}

/-- The ordinary size of the address gives a second restriction
    on the same sample that was singled out by divisibility. -/
theorem force_size (small : b ≤ 1) (base : b < i) (above : i < a) (inside : a ≤ k)
    (price : 2^v ∣ ways i b) (cost : v ≤ p+2)
    (deep : (2:ℤ)^(m+i-v) ∣ (a:ℤ)-i) (low : p ≤ m)
    (top : k-b ≤ 2^(2*m-p)) (digits : m < 2^(p+1)) :
    i < 2^(p+1) := by
  have paid : 2^(m+i-v) ∣ a-i := by
    rw [← Nat.cast_sub above.le] at deep
    exact_mod_cast deep
  have gap := (Nat.le_of_dvd (by omega : 0 < a-i) paid).trans_lt
    ((by omega : a-i < k-b).trans_le top)
  have key := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp gap
  have step : i ≤ m+1 := by omega
  have less : i+1 < 2^(p+2) := by
    have pos := Nat.two_pow_pos p
    rw [show 2^(p+2)=2^(p+1)*2 by rw [← pow_succ]]
    rw [pow_succ] at *
    omega
  have narrow := (low_price small price).trans_lt (Nat.log_lt_of_lt_pow (by omega) less)
  omega

theorem no_room (base : b < i) (above : i < a) (inside : a ≤ k)
    (limit : ways i b ≤ 2^i) (low : p ≤ m) (top : k-b ≤ 2^(2*m-p)) :
    ¬ (2:ℤ)^(2*m+i-p) ∣ (ways i b:ℤ)*((a:ℤ)-i)-2^i*((k:ℤ)-b) := by
  intro pay
  have first : ways i b*(a-i) < 2^i*(k-b) :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ limit)
      (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos i))
  have last : 2^i*(k-b) ≤ 2^(2*m+i-p) := by
    rw [show 2*m+i-p=i+(2*m-p) by omega,pow_add]
    exact Nat.mul_le_mul_left _ top
  have pos := Nat.mul_pos (Window.K.positive i b) (by omega : 0 < a-i)
  rw [← Nat.cast_sub above.le,← Nat.cast_sub (by omega : b ≤ k),← Nat.cast_mul,
    show (2:ℤ)^i=↑((2:ℕ)^i) by norm_cast,← Nat.cast_mul] at pay
  have value := Int.natAbs_dvd_natAbs.mpr pay
  rw [Int.natAbs_pow] at value
  have le := Nat.le_of_dvd (Int.natAbs_pos.mpr (by omega)) value
  change 2^(2*m+i-p) ≤ _ at le
  omega

end Stripes.Expansion
