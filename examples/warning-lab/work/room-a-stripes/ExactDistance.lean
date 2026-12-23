import RepricedTerms
import PoleReturn
import LastWeightBit

noncomputable section
namespace Stripes.Expansion
open Center Slide Stride
open Moments (high_int mul_scale)

variable {a b i J k m g p v H : ℕ}

/-- Keep the actual binary cost of the old value, rather than the
    width of the entire range, until the other denominators are known. -/
theorem precise (above : J < a) (le : i ≤ J) (limit : J < 2^g)
    (new : b < i) (large : b < k) (dv : 2^m ∣ k-b) (room : 3*g ≤ m)
    (price : Window.K.ways i b < 2^g) (deep : (2:ℤ)^(3*g) ∣ (a:ℤ)-i)
    (hit : High (shortMoment k a J) H) (old : m ≤ H) :
    ∃ v < g, 2^v ∣ Window.K.ways i b ∧ v ≤ i ∧
      High ((a:ℚ)-i) ((m:ℤ)+i-v) := by
  obtain ⟨t,lo,fixed⟩ := old_reading new le price
  have pay : 2^t ∣ Window.K.ways i b := by
    have start := fixed
    rw [without le new,pole_value new] at start
    have unit : Exact ((-1:ℚ)^b) 0 := by simpa using Run.of_order (old_sign b)
    have product := (start.div unit).high
    rw [mul_div_cancel_left₀ _ unit.ne,sub_zero,← Int.cast_natCast,high_int] at product
    exact_mod_cast product
  have ti : t ≤ i := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    ((Nat.le_of_dvd (Window.K.positive _ _) pay).trans (row_size new.le))
  have change := mul_int (rest_shift le limit (by omega) deep large.le
    (dvd_trans (pow_dvd_pow _ room) dv)) (den i b)
  have correction := mul_int hit (den i b)
  have moved := fixed.add ((change.sub (correction.of_le (by omega))).of_le (by omega))
  have high : High (-((den i b:ℚ)*(w k i:ℚ))) ↑(m+i:ℕ) := by
    have whole := dvd_trans (pow_dvd_pow (2:ℤ) (Nat.le_add_right _ _))
      (weight_precision new large dv (by omega) (le.trans_lt limit))
    have part : (2:ℤ)^(m+i) ∣ (-1:ℤ)^b*2^i*((k:ℤ)-b) := by
      rw [add_comm,pow_add,mul_assoc]
      exact dvd_mul_of_dvd_right (mul_dvd_mul (dvd_refl _) (by
        rw [← Nat.cast_sub large.le];exact_mod_cast dv)) _
    have term : (2:ℤ)^(m+i) ∣ w k i*den i b := (dvd_add_left part).mp whole
    rw [mul_comm] at term
    simpa only [Int.cast_mul] using (high_int.mpr term).neg
  rw [show -((den i b:ℚ)*(w k i:ℚ))=(rest i b J i*(den i b:ℚ)+
      ((den i b:ℚ)*(rest a k J i-rest i b J i)-(den i b:ℚ)*shortMoment k a J))*
      ((a:ℚ)-i) by linear_combination (den i b:ℚ)*unscaled le above k] at high
  exact ⟨t,lo,pay,ti,((mul_scale moved).mp high).of_le (by omega)⟩

theorem corrected (above : J < a) (le : i ≤ J) (limit : J < 2^g)
    (small : b ≤ 1) (new : b < i) (live : b < k) (dv : 2^m ∣ k-b) (wide : g ≤ m)
    (pos : 1 ≤ p) (low : p < m) (below : i < 2^(p+1))
    (cost : 2^v ∣ Window.K.ways i b) (near : (2:ℤ)^m ∣ (a:ℤ)-i)
    (deep : High ((a:ℚ)-i) ((m:ℤ)+i-v))
    (hit : High (shortMoment k a J) H) (old : m ≤ H) :
    (2:ℤ)^(2*m+i-p) ∣ (Window.K.ways i b:ℤ)*((a:ℤ)-i)-2^i*((k:ℤ)-b) := by
  have error := after_unit small new le limit wide pos below cost near deep live.le dv
  have num := ((den_low small new).mul deep).mul hit
  have price := cheap small cost below
  have all := (num.of_le (by omega : (2*(m:ℤ)+i-p) ≤ b+(↑m+i-v)+H)).sub error
  have equation : (2:ℤ)^(2*m+i-p) ∣
      w k i*den i b+(-1)^b*(Window.K.ways i b:ℤ)*((a:ℤ)-i) := by
    rw [← high_int]
    rw [without le new] at all
    have hi := all.of_le (by omega : (↑(2*m+i-p:ℕ):ℤ) ≤ 2*(m:ℤ)+i-p)
    convert hi using 1
    push_cast
    linear_combination -((a:ℚ)-i)*pole_value new - (den i b:ℚ)*unscaled le above k
  have left : b < 2^p := lt_of_le_of_lt small ((by decide : 1 < (2:ℕ)^1).trans_le
    (Nat.pow_le_pow_right (by decide) pos))
  have lin := linear_weight left new live dv low below
  have both := dvd_sub equation (show (2:ℤ)^(2*m+i-p) ∣ w k i*den i b+
      (-1:ℤ)^b*2^i*((k:ℤ)-b) from lin)
  apply (old_sign b).cancel_lower
  rw [zero_add]
  convert both using 1
  ring

end Stripes.Expansion
