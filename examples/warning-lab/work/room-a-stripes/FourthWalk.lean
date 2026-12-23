import ZeroCorrection

/- Separate the exact contribution of the starting error from the
   very small endpoint terms introduced by the seven shifts. -/
noncomputable section
namespace Stripes.Seven
open Center Slide SquareTest

variable {n z m j J : ℕ}

def drift (N Z : ℚ) : ℕ → ℚ
  | 0 => 1
  | j+1 => 2*(Z+j-(N+1))*drift N Z j

def initialError (n z J : ℕ) : ℚ := z*shortMoment (n+1) z J-upper n z 0

theorem fourth_walk (late : 28 ≤ m) (odd : Odd (n+1))
    (near : High (z:ℚ) ((m:ℤ)+4)) (span : 5*m ≤ J)
    (above : J < z) (small : J+j ≤ n+1) :
    High (bottom z j*shortMoment (n+1) (z+j) (J+j) - upper n z j -
      drift n z j*initialError n z J) (4*(m:ℤ)+20) := by
  induction j with
  | zero => simp [bottom,drift,initialError,High]
  | succ j ih =>
    have a := shift_high (show J+j < z+j by omega) (by omega : J+j < n+1) odd
    have step := (bottom_high near j).mul a
    have int2 : High (2:ℚ) 0 := by simpa using nat_high 2
    have coeff := int2.mul (((nat_high z).add (nat_high j)).sub (nat_high (n+1)))
    have next := coeff.mul (ih (by omega))
    rw [bottom,upper,drift,← Nat.add_assoc,← Nat.add_assoc]
    convert (step.of_le (by omega : 4*(m:ℤ)+20 ≤ m+4+↑(J+j+1:ℕ))).add
      (next.of_le (by omega)) using 1
    push_cast
    ring

theorem drift_linear (Z N : ℚ) (low : High (Z-N) m) (j : ℕ) :
    High (drift N Z (j+2) - (-4*(Z-N))*2^j*j.factorial) (2*(m:ℤ)) := by
  induction j with
  | zero =>
    have bound := (exact_two 2).high.mul (low.mul low)
    convert bound.of_le (by omega : 2*(m:ℤ) ≤ ↑(2:ℕ)+(m+m:ℤ)) using 1
    norm_num [drift]
    ring
  | succ j ih =>
    have two : High (2:ℚ) 0 := by simpa using nat_high 2
    have four : High (-4:ℚ) 0 := by simpa using (nat_high 4).neg
    have coeff := two.mul ((low.of_le (by omega : (0:ℤ) ≤ m)).add (nat_high (j+1)))
    have first := coeff.mul ih
    have tail := (two.mul low).mul (((four.mul low).mul (exact_two j).high).mul (nat_high j.factorial))
    rw [show j+1+2=j+2+1 by omega,drift,Nat.factorial_succ,pow_succ]
    convert (first.of_le (by omega : 2*(m:ℤ) ≤ 0+(0:ℤ)+2*m)).add
      (tail.of_le (by omega)) using 1
    push_cast
    ring

theorem drift_seven (l u : ℕ) (price : Exact (l:ℚ) ((m:ℤ)-2)) :
    High (drift (4*l*(u+l:ℚ)) (64*l*u) 7 - (-921600*l*u:ℚ)) (2*((m:ℤ)-2)) := by
  have inc : High (64*l*u-4*l*(u+l:ℚ)) m := by
    have nat : High (15*u-l:ℚ) 0 := by
      convert (nat_high (15*u)).sub (nat_high l) using 1
      push_cast
      ring
    convert (((exact_two 2).high.mul price.high).mul nat).of_le
      (by omega : (m:ℤ) ≤ ↑(2:ℕ)+(m-2:ℤ)+0) using 1
    ring
  have poly := drift_linear _ _ inc 5
  have err := ((exact_two 12).high.mul (nat_high 15)).mul price.sq.high
  convert (poly.of_le (by omega : 2*((m:ℤ)-2) ≤ 2*m)).add
    (err.of_le (by omega)) using 1
  norm_num [Nat.factorial]
  ring

end Stripes.Seven
