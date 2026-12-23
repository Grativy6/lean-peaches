import PoleRest

noncomputable section
namespace Stripes.Slide
open Center Finset Polynomial Moments

variable {a b i n k J m d g H j R u : ℕ}

theorem old_sign (b : ℕ) : OrderTwo 0 ((-1:ℤ)^b) :=
  OrderTwo.unit (fun h => absurd (Int.prime_two.dvd_of_dvd_pow h) (by decide))

theorem old_reading (new : b < i) (le : i ≤ J) (price : Window.K.ways i b < 2^n) :
    ∃ t < n, Exact (rest i b J i*(den i b:ℚ)) t := by
  obtain ⟨t,ord⟩ := OrderTwo.exists_of_ne (show (Window.K.ways i b:ℤ) ≠ 0 by
    exact_mod_cast (Window.K.positive i b).ne')
  have low : t < n := by
    by_contra! high
    have zero := small_zero (dvd_trans (pow_dvd_pow _ high) ord.lower) (by simpa)
    exact ord.ne_zero zero
  refine ⟨t,low,?_⟩
  rw [without le new,pole_value new]
  simpa using Run.of_order ((old_sign b).mul ord)

theorem improve (above : J < a) (le : i ≤ J) (small : J < 2^g)
    (new : b < i) (large : b ≤ k) (dv : 2^m ∣ k-b) (dm : d ≤ m)
    (price : Window.K.ways i b < 2^n) (room : n+2*g ≤ d)
    (deep : (2:ℤ)^d ∣ (a:ℤ)-i)
    (hit : High (shortMoment k a J) H) (old : m ≤ H) (limit : u+n ≤ m) :
    (2:ℤ)^u ∣ (a:ℤ)-i := by
  obtain ⟨t,lo,fixed⟩ := old_reading new le price
  have change := mul_int (rest_shift le small (by omega) deep large
    (dvd_trans (pow_dvd_pow _ dm) dv)) (den i b)
  have moved := fixed.add (change.of_le (by omega))
  rw [mul_sub,mul_comm (rest i b J i:ℚ),add_sub_cancel] at moved
  have wlow := weight_diff large dv i
  have paid : High (w k i:ℚ) m := by
    have reduced := wlow.of_le (by have := Nat.log_le_self 2 i;omega :
      (m:ℤ) ≤ ↑(m+i-Nat.log 2 i:ℕ))
    simpa [w,Nat.choose_eq_zero_of_lt new] using reduced
  have full := hit.mul (int_high ((a:ℤ)-i))
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,unscaled le above] at full
  have high := (full.of_le (by omega : (m:ℤ) ≤ H+0)).sub paid
  rw [add_sub_cancel_left] at high
  have scaled := mul_int high (den i b)
  rw [← mul_assoc,mul_comm _ ((a:ℚ)-i),mul_assoc,mul_comm ((a:ℚ)-i)] at scaled
  have result := scaled.div moved
  rw [mul_div_cancel_left₀ _ moved.ne] at result
  rw [← high_int,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  exact result.of_le (by omega)

theorem displacement (above : J < a) (le : i ≤ J) (small : J < 2^g)
    (new : b < i) (large : b ≤ k) (dv : 2^m ∣ k-b) (um : u ≤ m)
    (deep : (2:ℤ)^u ∣ (a:ℤ)-i) (past : g ≤ u)
    (hit : High (shortMoment k a J) H) (old : u ≤ H) :
    (2:ℤ)^(2*u-2*g) ∣ (Window.K.ways i b:ℤ)*((a:ℤ)-i)-2^i*((k:ℤ)-b) := by
  have change := rest_shift le small past deep large (dvd_trans (pow_dvd_pow _ um) dv)
  have dist := high_int.mpr deep
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast] at dist
  have value := hit.mul dist
  rw [unscaled le above] at value
  have price := (value.of_le (by omega : (↑(2*u-2*g:ℕ):ℤ) ≤ H+u)).sub
    ((dist.mul change).of_le (by omega))
  rw [mul_sub,add_sub_assoc,sub_sub_cancel,without le new] at price
  have raw := mul_int price (den i b)
  have equation : (2:ℤ)^(2*u-2*g) ∣
      w k i*den i b+(-1)^b*(Window.K.ways i b:ℤ)*((a:ℤ)-i) := by
    rw [← high_int]
    convert raw using 1
    push_cast
    linear_combination -((a:ℚ)-i)*pole_value new
  have linear := pole_linear (k:=k) new
    (by rw [← Nat.cast_sub large];exact_mod_cast dv : (2:ℤ)^m ∣ (k:ℤ)-b)
  have both := dvd_sub equation (dvd_trans (pow_dvd_pow _ (by omega)) linear)
  apply (old_sign b).cancel_lower
  rw [zero_add]
  convert both using 1
  ring

end Stripes.Slide
