import Stages

/- The long cut pays for the endpoints. Keep the exact dependence
   on the first error, then charge the gain on changing the start. -/
noncomputable section
namespace Stripes.Group3
open Center Slide SquareTest Seven Stripes.Left
open Moments (mul_scale high_int)

variable {m z n J q i b h H j r k : ℕ}

theorem transfer_long (odd : Odd (n+1)) (near : High (z:ℚ) ((m:ℤ)+4))
    (above : J < z) (small : J+i ≤ n) :
    High (((n:ℚ)+1)*(bottom z i*shortMoment n (z+i) (J+i)) -
      gain n z i * (bottom z i*shortMoment (n+1) (z+i) (J+i)) + bottom z i) J := by
  have tail := bulk_tail (show J+i ≤ n+1 by omega)
  rw [bulk_full,Odd.neg_one_pow odd] at tail
  have delta := ((bottom_high near i).mul tail).neg
  rw [← mul_assoc,mul_comm ((n:ℚ)+1),mul_assoc,consecutive small (by omega)]
  convert delta.of_le (by omega : (J:ℤ) ≤ m+4+↑(J+i+1:ℕ)) using 1
  unfold gain
  push_cast
  ring

theorem walk_long (odd : Odd (n+1)) (near : High (z:ℚ) ((m:ℤ)+4))
    (above : J < z) (small : J+j ≤ n+1) :
    High (bottom z j*shortMoment (n+1) (z+j) (J+j) - upper n z j -
      drift n z j*initialError n z J) J := by
  induction j with
  | zero => simp [bottom,drift,initialError,High]
  | succ j ih =>
    have a := shift_high (show J+j < z+j by omega) (by omega : J+j < n+1) odd
    have step := (bottom_high near j).mul a
    have int2 : High (2:ℚ) 0 := by simpa using nat_high 2
    have coeff := int2.mul (((nat_high z).add (nat_high j)).sub (nat_high (n+1)))
    have next := coeff.mul (ih (by omega))
    rw [bottom,upper,drift,← Nat.add_assoc,← Nat.add_assoc]
    convert (step.of_le (by omega : (J:ℤ) ≤ m+4+↑(J+j+1:ℕ))).add
      (next.of_le (by omega)) using 1
    push_cast
    ring

def factor (b n z i : ℕ) := if b=0 then gain n z i else (1:ℚ)

theorem factor_price (pay : 2^m ∣ n) (near : High (z:ℚ) ((m:ℤ)+4))
    (lo : 2 ≤ i) (extra : k ≤ m) (div : 2^k ∣ i-1) (side : b=0 ∨ k=0)
    (part : 2^r ∣ (i-2).factorial) (room : i+r ≤ m) :
    High (factor b n z i * drift n z i) ((m:ℤ)+i+r+k) := by
  have first : High (factor b n z i) k := by
    rw [factor]
    split
    · exact gain_price pay near (by omega) div extra
    · have eq : k=0 := by omega
      simpa [eq] using one_exact.high
  have second := drift_price pay near part (by omega)
  rw [Nat.sub_add_cancel lo] at second
  exact (first.mul second).of_le (by omega)

theorem entry_high (late : 28 ≤ m) (slack : h+2 ≤ m) (cap : h ≤ 28)
    (pay : 2^m ∣ n) (odd : Odd (n+1)) (near : High (z:ℚ) ((m:ℤ)+q)) (large : 8 ≤ q)
    (span : 5*m ≤ J) (top : J < 2^m) (above : J < z) (small : J+i ≤ n)
    (side : b ≤ 1) (hit : High (shortMoment (n+b) (z+i) (J+i)) H)
    (spare : H ≤ J) (budget : H ≤ 4*m+q+i+r+k+h)
    (price : High (factor b n z i * drift n z i) ((m:ℤ)+i+r+k)) :
    High (entry b i n z) H := by
  have low := near.of_le (by omega : (m:ℤ)+4 ≤ m+q)
  have all := walk_long odd low above (by omega : J+i ≤ n+1)
  have shift := start_long late slack cap pay near large (by omega) (by omega) span top (by omega)
  have high := (price.mul shift).of_le (by omega : (H:ℤ) ≤ m+i+r+k+(3*m+q+h:ℤ))
  have full := ((bottom_high low i).mul hit).of_le (by omega : (H:ℤ) ≤ m+4+H)
  have step := all.of_le (by omega : (H:ℤ) ≤ J)
  rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
  · have next := (transfer_long odd low above small).of_le (by omega : (H:ℤ) ≤ J)
    have whole := (((nat_high n).add one_exact.high).mul full).of_le (by omega : (H:ℤ) ≤ 0+H)
    have moved := ((gain_whole n z i).mul step).of_le (by omega : (H:ℤ) ≤ 0+H)
    convert (next.sub whole).add (moved.add high) using 1
    simp only [entry,ite_true,factor,gain,corrected,add_zero]
    ring
  convert full.sub (step.add high) using 1
  simp only [entry,one_ne_zero,ite_false,factor,corrected]
  ring

end Stripes.Group3
