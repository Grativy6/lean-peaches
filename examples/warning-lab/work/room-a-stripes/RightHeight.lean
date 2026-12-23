import PriceDenominator
import RightLabels

noncomputable section
namespace Stripes.Binary
open Center Slide SquareTest Seven Expansion

variable {m i s t b w u a h y l n : ℕ}

/-- Two block descriptions share the low bits of both offsets, even
    when the anchor is not a block boundary at the witness scale. -/
theorem offset_bits (form : right a h m y=2^(m-s)*w+u) :
    High ((u:ℚ)-y) (↑(m-max h s:ℕ)) := by
  have pair : (2:ℚ)^(m-h)*a+y=2^(m-s)*w+u := by exact_mod_cast form
  have left := ((exact_two (m-h)).high.mul (nat_high a)).of_le
    (by omega : (↑(m-max h s:ℕ):ℤ) ≤ _)
  have rightPart := ((exact_two (m-s)).high.mul (nat_high w)).of_le
    (by omega : (↑(m-max h s:ℕ):ℤ) ≤ _)
  convert left.sub rightPart using 1
  linarith

theorem offset_square (ok : Witness b m (right a h m y) i w u) (side : b ≤ 1) :
    High ((w:ℚ)-2^i.log2*shortPrice b i*y^2) (↑(m-max h i.log2:ℕ)) := by
  have change := (offset_bits ok.form).mul ((nat_high u).add (nat_high y))
  have price := (exact_short ok.large ok.low ok.hi side).high
  have first := (price.mul change).of_le (by omega : (↑(m-max h i.log2:ℕ):ℤ) ≤ _)
  convert first.sub (ok.residue.of_le (by omega)) using 1
  ring

theorem height_lower {q : ℚ} {d : ℕ} (pos : 0 < q) (bits : High q n)
    (live : 0 < d) (whole : Whole (d*q)) :
    (2:ℚ)^n ≤ d*q := by
  obtain ⟨z,eq⟩ := whole
  have large : High (z:ℚ) n := by rw [← eq];simpa using (nat_high d).mul bits
  have plus : 0 < (z:ℚ) := by rw [← eq];positivity
  have low := Int.le_of_dvd (by exact_mod_cast plus : 0 < z) (Moments.high_int.mp large)
  rw [eq]
  exact_mod_cast low

theorem height_upper {q : ℚ} {d : ℕ} (low : -(2:ℚ)^i ≤ q)
    (live : 0 < d) (cap : d ≤ 2^(3*i-5)) (small : w < 2^s) (size : y < 2^l) :
    (d:ℚ)*(w-2^s*q*y^2) < 2^(3*i-5+(s+i+2*l+1)) := by
  have bound : (w:ℚ) < 2^s := by exact_mod_cast small
  have chunk : (2:ℚ)^s ≤ 2^(s+i+2*l) :=
    pow_le_pow_right₀ (by decide) (by omega)
  have slack : (2:ℚ)^s*(-q)*y^2 ≤ 2^(s+i+2*l) := by
    rw [pow_add,pow_add,mul_comm 2 l,pow_mul]
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (show -q ≤ 2^i by linarith)
        (by positivity : 0 ≤ (2:ℚ)^s)) (sq_nonneg (y:ℚ))).trans
    have le : (y:ℚ) ≤ 2^l := by exact_mod_cast size.le
    gcongr
  have first : (w:ℚ)-2^s*q*y^2 < 2^(s+i+2*l+1) := by
    rw [pow_succ 2 (s+i+2*l)]
    linarith
  have most : (d:ℚ) ≤ 2^(3*i-5) := by exact_mod_cast cap
  calc
    _ < (d:ℚ)*2^(s+i+2*l+1) := mul_lt_mul_of_pos_left first (by positivity)
    _ ≤ (2:ℚ)^(3*i-5)*2^(s+i+2*l+1) := mul_le_mul_of_nonneg_right most (by positivity)
    _ = (2:ℚ)^(3*i-5+(s+i+2*l+1)) := by rw [← pow_add]

theorem sample_height (ok : Witness b m (right a h m y) i w u) (side : b ≤ 1)
    (size : y < 2^l) : m+4 < 4*i+i.log2+max h i.log2+2*l := by
  have big := (Nat.pow_le_pow_right (by decide : 0<2) ok.large).trans ok.low
  obtain ⟨d,pos,cap,⟨z,eq⟩⟩ := denominator big b
  obtain ⟨low,negative⟩ := price_size big b
  have small := ok.cap.trans_le (Nat.pow_le_pow_right (by decide)
    (by have := ok.large;omega : i.log2-2+1 ≤ i.log2))
  have plus : 0 < (w:ℚ)-2^i.log2*shortPrice b i*y^2 := by
    have live : 0 < (w:ℚ) := by exact_mod_cast ok.live
    have neg := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity : (0:ℚ) ≤ 2^i.log2) negative.le)
      (sq_nonneg (y:ℚ))
    linarith
  have clear : Whole ((d:ℚ)*(w-2^i.log2*shortPrice b i*y^2)) := by
    refine ⟨(d:ℤ)*w-2^i.log2*z*y^2,?_⟩
    push_cast
    rw [← eq]
    ring
  have lo := height_lower plus (offset_square ok side) pos clear
  have hi := height_upper low pos cap small size
  have limit : m-max h i.log2 < 3*i-5+(i.log2+i+2*l+1) :=
    (pow_lt_pow_iff_right₀ (by decide : (1:ℚ)<2)).mp (lo.trans_lt hi)
  omega

end Stripes.Binary
