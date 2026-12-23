import FourthWalk

noncomputable section
namespace Stripes.Seven
open Center SquareTest Slide

variable {m J l n u z : ℕ}

theorem first_correction (late : 28 ≤ m) (price : Exact (l:ℚ) ((m:ℤ)-2))
    (nval : (n:ℚ)=4*l*(u+l:ℚ)) (zval : (z:ℚ)=64*l*u)
    (pay : 2^m ∣ n) (near : High (z:ℚ) ((m:ℤ)+4)) (pos : 0 < n) (live : 0 < z)
    (span : 4*m ≤ J+7) (top : J < 2^m) (endAt : J ≤ n+1) :
    High (initialError n z J-(z:ℚ)*(760*l^2*(u:ℚ)^2)) (3*(m:ℤ)+10) := by
  have initial := calibrated late pay near pos live span top endAt
  have approx := quad_value late price u
  rw [← nval,← zval] at approx
  convert initial.add ((near.mul approx).of_le (by omega)) using 1
  rw [initialError,upper]
  ring

theorem product_correction {E : ℚ} (late : 28 ≤ m) (price : Exact (l:ℚ) ((m:ℤ)-2))
    (delta : High (E-64*l*u*(760*l^2*(u:ℚ)^2)) (3*(m:ℤ)+10)) :
    High (drift (4*l*(u+l:ℚ)) (64*l*u) 7*E+4096*l^4*(10944000*(u:ℚ)^4)) (4*(m:ℤ)+20) := by
  have d := drift_seven l u price
  have lead : High (-921600*l*u:ℚ) ((m:ℤ)+10) := by
    have a := ((((exact_two 12).high.mul (nat_high 225)).mul price.high).mul (nat_high u)).neg
    convert a.of_le (by omega : (m:ℤ)+10 ≤ (↑(12:ℕ):ℤ)+0+(m-2)+0) using 1
    push_cast
    ring
  have full : High (drift (4*l*(u+l:ℚ)) (64*l*u) 7) ((m:ℤ)+10) := by
    simpa only [sub_add_cancel] using (d.of_le (by omega : (m:ℤ)+10 ≤ 2*(m-2))).add lead
  have part := ((exact_two 6).high.mul price.high).mul (nat_high u)
  have small := ((nat_high 760).mul price.sq.high).mul ((nat_high u).mul (nat_high u))
  have extra := d.mul (part.mul small)
  convert ((full.mul delta).of_le (by omega :
    4*(m:ℤ)+20 ≤ (m+10:ℤ)+(3*m+10))).add (extra.of_le (by omega)) using 1
  push_cast
  ring

def refined (l u : ℕ) :=
  line l u+(l:ℚ)^2*((tail7 l u:ℚ)-10944000*(u:ℚ)^4)

theorem fourth_price (late : 28 ≤ m) (price : Exact (l:ℚ) ((m:ℤ)-2))
    (nval : (n:ℚ)=4*l*(u+l:ℚ)) (zval : (z:ℚ)=64*l*u)
    (pay : 2^m ∣ n) (near : High (z:ℚ) ((m:ℤ)+4)) (pos : 0 < n) (odd : Odd (n+1))
    (span : 5*m ≤ J) (top : J < 2^m) (above : J < z) (endAt : J+7 ≤ n+1) :
    High (bottom z 7*shortMoment (n+1) (z+7) (J+7) - 4096*l^2*refined l u) (4*(m:ℤ)+20) := by
  have initial := first_correction late price nval zval pay near pos (by omega)
    (by omega : 4*m ≤ J+7) top (by omega)
  rw [zval] at initial
  have part := product_correction late price initial
  rw [← nval,← zval] at part
  have corr := fourth_walk late odd near span above endAt
  have exact7 := seventh l u
  rw [← nval,← zval] at exact7
  rw [exact7] at corr
  convert corr.add part using 1
  unfold refined
  ring

end Stripes.Seven
