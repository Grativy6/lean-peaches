import ExponentSpace
namespace Window.Turn
open Window.K Window.Warning

theorem power_window {n : ℕ} (a : Extra n 16) (ne : n≠33) :
    shift 16 n^16 < poly 16 (shift 16 n) ∧
    poly 16 (shift 16 n) < (shift 16 n+1)^16 := by
  have high := (beyond a ne).2
  unfold bigStart at high
  have h := from16 (by omega : 1701≤n)
  rw [Inside,pow_one,line_value,one_mul] at h
  let x := shift 16 n
  have px : 18<x := by unfold x shift;omega
  have pos : 0<x := by omega
  obtain ⟨_,low,up⟩ := h
  constructor
  · apply lt_of_mul_lt_mul_left _ (pow_nonneg pos.le 16)
    rw [←mul_pow]
    exact (pow_lt_pow_left₀ (show x*x<x*x+17 by omega)
      (mul_nonneg pos.le pos.le) (by decide : 16≠0)).trans low
  · apply lt_of_mul_lt_mul_left _ (pow_nonneg pos.le 16)
    rw [←mul_pow]
    exact up.trans (pow_lt_pow_left₀ (show x*x+18<x*(x+1) by rw [mul_add,mul_one];omega)
      (by positivity) (by decide : 16≠0))

-- Keeping the factor of two from the shifted coordinate saves
-- one whole exponent block in the width estimate.
theorem lower_power {n u : ℕ} (h : 2^u≤n) (hi : bigStart≤n) :
    (2:ℤ)^(16*u+15) < shift 16 n^16 := by
  have le : (2:ℤ)^u ≤ n := by exact_mod_cast h
  have bound : 31*(2:ℤ)^u≤16*shift 16 n := by
    unfold bigStart at hi
    unfold shift
    omega
  have a := pow_le_pow_left₀ (by positivity) bound 16
  rw [mul_pow,mul_pow] at a
  apply lt_of_mul_lt_mul_left _ (by decide : (0:ℤ)≤16^16)
  apply lt_of_lt_of_le _ a
  rw [pow_add,Nat.mul_comm 16 u,pow_mul]
  have t : (0:ℤ)<((2:ℤ)^u)^16 := by positivity
  have cmp : (16:ℤ)^16*2^15<31^16 := by decide
  exact lt_of_eq_of_lt (by ring) (mul_lt_mul_of_pos_right cmp t)

theorem upper_power {n v : ℕ} (h : n<2^v) (hi : bigStart≤n) :
    (shift 16 n+1)^16 < (2:ℤ)^(16*v+16) := by
  have l : (n:ℤ)<(2:ℤ)^v := by exact_mod_cast h
  rw [show 16*v+16=(v+1)*16 by omega,pow_mul,pow_succ (2:ℤ) v]
  unfold bigStart at hi
  unfold shift
  apply pow_lt_pow_left₀
  · omega
  · omega
  · decide

theorem parsed {k n : ℕ} (a : Extra n k) :
    poly k (shift k n) = norm k*2^exponent k n := by
  obtain ⟨_,b,e⟩ := (power_iff _ _).mp a
  rw [exponent,at_center,e,Nat.log2_two_pow,Nat.cast_pow,Nat.cast_ofNat]

theorem length_gap {n m u w : ℕ} (a : Extra n 16) (b : Extra m 16)
    (na : n≠33) (nb : m≠33) (low : 2^u≤n) (high : m<2^(u+w)) :
    exponent 16 m ≤ exponent 16 n+16*w := by
  have left := (lower_power low (beyond a na).2).trans (power_window a na).1
  have right := (power_window b nb).2.trans (upper_power high (beyond b nb).2)
  rw [parsed a] at left
  rw [parsed b] at right
  have e := mul_lt_mul_of_pos_right left (show 0 < (2:ℤ)^exponent 16 m by positivity)
  have g := mul_lt_mul_of_pos_right right (show 0 < (2:ℤ)^exponent 16 n by positivity)
  rw [mul_right_comm (norm 16)] at g
  have lt := e.trans g
  rw [←pow_add,←pow_add] at lt
  have := (pow_lt_pow_iff_right₀ (by decide : (1:ℤ)<2)).mp lt
  omega

end Window.Turn
