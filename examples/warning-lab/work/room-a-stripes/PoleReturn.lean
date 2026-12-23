import PoleDigits
import PoleLimit

noncomputable section
namespace Stripes.Stride
open Center Moments Slide

variable {b m i g J a k R t d v e H : ℕ}

/-- Retain the same calibration for both the displacement of
    the address and the coefficient of its weight. -/
theorem move_far (above : J < a) (le : i ≤ J) (small : J < 2^g)
    (new : b < i) (large : b < k) (dv : 2^m ∣ k-b) (dm : e ≤ m)
    (price : Window.K.ways i b < 2^v) (room : v+2*g ≤ e)
    (deep : (2:ℤ)^e ∣ (a:ℤ)-i)
    (hit : High (shortMoment k a J) H) (old : m ≤ H) :
    (2:ℤ)^m ∣ (a:ℤ)-i ∧ (2:ℤ)^(m+i-v) ∣ (a:ℤ)-i := by
  obtain ⟨t,lo,fixed⟩ := old_reading new le price
  have ti : t ≤ i := by
    rw [without le new,pole_value new] at fixed
    have unit : Exact ((-1:ℚ)^b) 0 := by simpa using Run.of_order (old_sign b)
    have smallPrice := (fixed.div unit).high
    rw [mul_div_cancel_left₀ _ unit.ne,sub_zero] at smallPrice
    have pay : 2^t ∣ Window.K.ways i b := by
      rw [← Int.cast_natCast,high_int] at smallPrice
      exact_mod_cast smallPrice
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
      ((Nat.le_of_dvd (Window.K.positive _ _) pay).trans (row_size new.le))
  have change := mul_int (rest_shift le small (by omega) deep large.le
    (dvd_trans (pow_dvd_pow _ dm) dv)) (den i b)
  have correction := mul_int hit (den i b)
  have moved := fixed.add ((change.sub (correction.of_le (by omega))).of_le (by omega))
  have high : High (-((den i b:ℚ)*(w k i:ℚ))) ↑(m+i:ℕ) := by
    have whole := dvd_trans (pow_dvd_pow (2:ℤ) (Nat.le_add_right _ _))
      (weight_precision new large dv (by omega) (le.trans_lt small))
    have part : (2:ℤ)^(m+i) ∣ (-1:ℤ)^b*2^i*((k:ℤ)-b) := by
      rw [add_comm,pow_add,mul_assoc]
      exact dvd_mul_of_dvd_right (mul_dvd_mul (dvd_refl _) (by
        rw [← Nat.cast_sub large.le];exact_mod_cast dv)) _
    have paid : (2:ℤ)^(m+i) ∣ w k i*den i b := (dvd_add_left part).mp whole
    rw [mul_comm] at paid
    simpa only [Int.cast_mul] using (high_int.mpr paid).neg
  have rw0 : (rest i b J i*(den i b:ℚ)+
      ((den i b:ℚ)*(rest a k J i-rest i b J i)-(den i b:ℚ)*shortMoment k a J))*
      ((a:ℚ)-i)= -((den i b:ℚ)*(w k i:ℚ)) := by
    linear_combination -(den i b:ℚ)*unscaled le above k
  rw [← rw0] at high
  constructor <;> rw [← high_int,Int.cast_sub,Int.cast_natCast,Int.cast_natCast] <;>
    exact ((mul_scale moved).mp high).of_le (by omega)

/-- The i-bit gain survives addition of every other term.
    The contribution from the old sample costs less than v digits. -/
theorem retain (above : J < a) (le : i ≤ J) (small : J < 2^g)
    (new : b < i) (live : b < k) (dv : 2^m ∣ k-b)
    (near : (2:ℤ)^m ∣ (a:ℤ)-i) (deep : (2:ℤ)^(m+i-v) ∣ (a:ℤ)-i)
    (wide : v+2*g ≤ m)
    (hit : High (shortMoment k a J) H) (old : m ≤ H) :
    (2:ℤ)^(2*m+i-(v+2*g)) ∣ (Window.K.ways i b:ℤ)*((a:ℤ)-i)-2^i*((k:ℤ)-b) := by
  have change := rest_shift le small (by omega) near live.le dv
  have dist := high_int.mpr deep
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast] at dist
  have value := hit.mul dist
  rw [unscaled le above] at value
  have reduced := (value.of_le (by omega : (↑(2*m+i-(v+2*g):ℕ):ℤ) ≤ H+↑(m+i-v:ℕ))).sub
    ((dist.mul change).of_le (by omega))
  rw [mul_sub,add_sub_assoc,sub_sub_cancel,without le new] at reduced
  have raw := mul_int reduced (den i b)
  have equation : (2:ℤ)^(2*m+i-(v+2*g)) ∣
      w k i*den i b+(-1)^b*(Window.K.ways i b:ℤ)*((a:ℤ)-i) := by
    rw [← high_int]
    convert raw using 1
    push_cast
    linear_combination -((a:ℚ)-i)*pole_value new
  have linear := weight_precision new live dv (by omega) (le.trans_lt small)
  have both := dvd_sub equation (dvd_trans (pow_dvd_pow _ (by omega)) linear)
  apply (old_sign b).cancel_lower
  rw [zero_add]
  change (2:ℤ)^(2*m+i-(v+2*g)) ∣
    w k i*den i b+(-1)^b*(Window.K.ways i b:ℤ)*((a:ℤ)-i) -
      (w k i*den i b+(-1:ℤ)^b*2^i*((k:ℤ)-b)) at both
  convert both using 1
  ring

theorem stepped_out (new : b < i) (above : i < a) (inside : a ≤ k)
    (fit : k < 2^R) (room : R+e ≤ 2*m) :
    ¬ (2:ℤ)^(2*m+i-e) ∣
      (Window.K.ways i b:ℤ)*((a:ℤ)-i)-2^i*((k:ℤ)-b) := by
  intro deep
  have x : a-i < k-b := by omega
  have small : Window.K.ways i b*(a-i) < 2^i*(k-b) :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (row_size new.le))
      (Nat.mul_lt_mul_of_pos_left x (Nat.two_pow_pos i))
  have bound : 2^i*(k-b) < 2^(2*m+i-e) := by
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ((Nat.sub_le _ _).trans_lt fit)
      (Nat.two_pow_pos i))
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [← Nat.cast_sub above.le,← Nat.cast_sub (by omega : b ≤ k),← Nat.cast_mul,
    show (2:ℤ)^i=↑((2:ℕ)^i) by norm_cast,← Nat.cast_mul] at deep
  have eq := small_zero deep (by omega)
  omega

end Stripes.Stride
