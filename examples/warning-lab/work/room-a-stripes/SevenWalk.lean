import SevenShift
import ZeroExpansion

noncomputable section
namespace Stripes.Seven
open Center SquareTest Slide

variable {z n m u J j : ℕ}

def bottom (z : ℚ) : ℕ → ℚ
  | 0 => z
  | j+1 => (z+(j+1:ℕ))*bottom z j

def upper (N z : ℚ) : ℕ → ℚ
  | 0 => 1+2*z*(1-N+z)
  | j+1 => bottom z j+2*(z+j-(N+1))*upper N z j

def reserve (m j : ℕ) : ℤ :=
  if j<2 then 3*(m:ℤ)+3 else 4*(m:ℤ)+4

theorem bottom_high (near : High (z:ℚ) ((m:ℤ)+4)) (j : ℕ) :
    High (bottom z j) ((m:ℤ)+4) := by
  induction j with
  | zero => exact near
  | succ j ih =>
    rw [bottom]
    exact (((nat_high z).add (nat_high (j+1))).mul ih).of_le (by omega)

theorem moving_price (pay : 2^m ∣ n) (near : High (z:ℚ) ((m:ℤ)+4)) (j : ℕ) :
    High (2*((z:ℚ)+j-(n+1:ℕ))) (reserve m (j+1)-reserve m j) := by
  by_cases eq : j=1
  · subst j
    have next := (exact_two 1).high.mul ((near.of_le (by omega : (m:ℤ) ≤ m+4)).sub (power_div pay))
    simp only [Nat.cast_add,Nat.cast_one,add_sub_add_right_eq_sub]
    exact (by simpa only [pow_one,Nat.cast_one] using next :
      High (2*((z:ℚ)-n)) ((1:ℤ)+m)).of_le (by norm_num [reserve];omega)
  have all := ((nat_high z).add (nat_high j)).sub (nat_high (n+1))
  exact ((show High (2:ℚ) 0 by simpa using nat_high 2).mul all).of_le
    (by unfold reserve;split_ifs <;> omega)

theorem walk (late : 28 ≤ m) (pay : 2^m ∣ n) (odd : Odd (n+1))
    (near : High (z:ℚ) ((m:ℤ)+4)) (span : 4*m ≤ J+7) (top : J < 2^m)
    (above : J < z) (small : J+j ≤ n+1) :
    High (bottom z j*shortMoment (n+1) (z+j) (J+j) - upper n z j) (reserve m j) := by
  induction j with
  | zero =>
    simpa [bottom,upper,reserve] using start_price late pay near (by omega) span top
      (by omega : J ≤ n+1)
  | succ j ih =>
    have a := shift_high (show J+j < z+j by omega) (by omega : J+j < n+1) odd
    have step := (bottom_high near j).mul a
    have next := (moving_price pay near j).mul (ih (by omega))
    have low : reserve m (j+1) ≤ (m:ℤ)+4+↑(J+j+1:ℕ) := by unfold reserve;split <;> omega
    have remain := (step.of_le low).add (next.of_le (by omega :
      reserve m (j+1) ≤ reserve m (j+1)-reserve m j+reserve m j))
    rw [bottom,upper,← Nat.add_assoc,← Nat.add_assoc]
    convert remain using 1
    push_cast
    ring

end Stripes.Seven
