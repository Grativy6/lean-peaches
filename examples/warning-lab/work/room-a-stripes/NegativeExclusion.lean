import NegativeSlope
import SecantFactors

noncomputable section
namespace Stripes.Slide
open Finset Center Moments

variable {a b k u j e m H R J : ℕ}

def slope (a k J : ℕ) :=
  ∑ i ∈ range (J+1), (w k i:ℚ)/(((a:ℚ)-i)*(i+1))

def slopeOrder (b : ℕ) := padicValRat 2 (square b)

theorem slope_identity (lo : J < a) (k : ℕ) :
    ((a:ℚ)+1)*slope a k J=shortMoment k a J+partialAlt k J := by
  rw [slope,shortMoment,partialAlt,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have ne : (a:ℚ)-i ≠ 0 := sub_ne_zero.mpr (by
    exact_mod_cast ((mem_range_succ_iff.mp hi).trans_lt lo).ne')
  field_simp
  ring

theorem same_price (a : ℕ) (p : Exact ((j:ℚ)+1) u)
    (near : 2^(u+1) ∣ a+1) : Exact ((a:ℚ)-j) u := by
  have neg : Exact (-((j:ℚ)+1)) u :=
    ⟨neg_ne_zero.mpr p.ne, by rw [padicValRat.neg,p.eq]⟩
  have high : High ((a:ℚ)+1) ((u:ℤ)+1) := by
    rw [show (u:ℤ)+1=↑(u+1:ℕ) by simp,← Int.cast_one (R:=ℚ),← Int.cast_natCast a,← Int.cast_add,high_int]
    exact_mod_cast near
  rw [show (a:ℚ)-j= -((j:ℚ)+1)+(a+1) by ring]
  exact neg.add high

theorem slope_term (le : b ≤ k) (dv : 2^m ∣ k-b)
    (near : 2^m ∣ a+1) (p : Exact ((j:ℚ)+1) u) (deep : u < m) :
    High ((w k j:ℚ)/(((a:ℚ)-j)*(j+1))+(w b j:ℚ)/((j:ℚ)+1)^2) ((m:ℤ)-3*u) := by
  have q := same_price a p (dvd_trans (pow_dvd_pow _ deep) near)
  have differ : High ((w k j:ℚ)-(w b j:ℚ)) m :=
    (weight_diff le dv j).of_le (by have := Nat.log_le_self 2 j;omega)
  have high : High ((a:ℚ)+1) m := by
    rw [← Int.cast_one (R:=ℚ),← Int.cast_natCast a,← Int.cast_add,high_int]
    exact_mod_cast near
  have weightHigh : High (w b j:ℚ) (↑(0:ℕ)) := high_int.mpr (by simp)
  have first := differ.div (q.mul p)
  have last := (weightHigh.mul high).div (q.mul p.sq)
  convert (first.of_le (by omega : (m:ℤ)-3*u ≤ m-(↑u+↑u))).add (last.of_le (by omega)) using 1
  have qn := q.ne
  field_simp
  ring

theorem near_square (le : b ≤ J) (cut : J < a) (inside : a ≤ k)
    (same : 2^m ∣ k-b) (near : 2^m ∣ a+1) (small : J+1 < 2^e)
    (room : e ≤ m) :
    High (slope a k J+square b) ((m:ℤ)-3*e) := by
  rw [slope,square_pad le,← sum_add_distrib]
  apply High.sum
  intro j hj
  have lo := mem_range_succ_iff.mp hj
  obtain ⟨u,price,p⟩ := positive_price j
  have lt := price.trans_lt (Nat.log_lt_of_lt_pow (by omega) (by omega : j+1 < 2^e))
  exact (slope_term (by omega : b ≤ k) same near p
    (by omega)).of_le (by omega)

/-- A high reading at an address near -1 is impossible for an odd
    allowance near b. Only the slope of the fixed base row enters. -/
theorem negative_exclusion (le : b ≤ J) (cut : J < a) (inside : a ≤ k)
    (odd : Odd k) (top : k < 2^R) (tail : H+R ≤ J+1)
    (small : J+1 < 2^e) (room : e ≤ m)
    (strong : slopeOrder b < (m:ℤ)-3*e) (high : slopeOrder b < (H:ℤ)-R)
    (same : 2^m ∣ k-b) (near : 2^m ∣ a+1) :
    ¬ High (shortMoment k a J) H := by
  intro hit
  have off := near_square le cut inside same near small room
  have mul := hit.add (alt_tail odd (by omega) top tail)
  rw [← slope_identity cut,mul_comm] at mul
  obtain ⟨t,lt,p⟩ := positive_price a
  have price := lt.trans ((Nat.log_mono_right (by omega : a+1 ≤ 2^R)).trans
    (Nat.log_pow (by decide) R).le)
  have one := mul.div p
  rw [mul_div_cancel_right₀ _ p.ne] at one
  have big := (off.of_le (by omega : slopeOrder b+1 ≤ (m:ℤ)-3*e)).sub
    (one.of_le (by omega))
  rw [add_sub_cancel_left] at big
  have known : Exact (square b) (slopeOrder b) := ⟨(square_positive b).ne',rfl⟩
  have := known.le big
  omega

end Stripes.Slide
