import HalfMoment

/- The coefficient left after removing the pole at zero is exactly
   twice a sum over the odd reciprocals. Grouping terms in pairs pays
   a second copy of the divisibility of the length. -/
noncomputable section
namespace Stripes.Seven
open Finset Center Slide SquareTest
open Moments (high_int)

variable {n m t j k J : ℕ}

def denom (j : ℕ) : ℚ := 2*j+1
def odds (n : ℕ) := ∑ j ∈ range n, (1:ℚ)/denom j
def pair (n j : ℕ) := denom j*(2*n-denom j)
def zeroRest (k J : ℕ) := ∑ j ∈ range J, -(w k (j+1):ℚ)/((j:ℚ)+1)

theorem one_exact : Exact (1:ℚ) 0 := by simpa using exact_two 0

theorem power_div (cost : 2^m ∣ n) : High (n:ℚ) m := by
  rw [← Int.cast_natCast,high_int]
  exact_mod_cast cost

theorem even_part (n : ℕ) : High (2*(n:ℚ)) 1 := by
  simpa using (exact_two 1).high.mul (nat_high n)

theorem odds_exact (j : ℕ) : Exact (denom j) 0 := by
  rw [denom,add_comm]
  exact one_exact.add (even_part _)

theorem other_exact (n j : ℕ) : Exact (2*(n:ℚ)-denom j) 0 := by
  have neg : Exact (-(denom j)) 0 :=
    ⟨neg_ne_zero.mpr (odds_exact j).ne,by rw [padicValRat.neg,(odds_exact j).eq]⟩
  rw [sub_eq_add_neg,add_comm]
  exact neg.add (even_part n)

theorem pair_exact (n j : ℕ) : Exact (pair n j) 0 :=
  (odds_exact j).mul (other_exact n j)

theorem pair_move (n j : ℕ) (cost : 2^m ∣ t) :
    High (1/pair n (t+j)-1/pair n j) ((m:ℤ)+1) := by
  have step : High (2*(t:ℚ)) ((m:ℤ)+1) := by
    simpa only [pow_one,Nat.cast_one,add_comm] using (exact_two 1).high.mul (power_div cost)
  have units := ((odds_exact (t+j)).high.add (odds_exact j).high).sub ((even_part n).of_le (by decide))
  have diff : High (pair n j-pair n (t+j)) ((m:ℤ)+1) := by
    convert (step.mul units).of_le (by omega : (m:ℤ)+1 ≤ m+1+0) using 1
    unfold pair denom
    push_cast
    ring
  rw [one_div,one_div,inv_sub_inv (pair_exact n (t+j)).ne (pair_exact n j).ne]
  exact (diff.div ((pair_exact n _).mul (pair_exact n _))).of_le (by omega)

theorem pair_sum (n : ℕ) (cost : 2^m ∣ t) :
    High (∑ j ∈ range t, 1/pair n j) m := by
  induction m generalizing t with
  | zero =>
    exact High.sum fun j _ => (one_exact.div (pair_exact n j)).high
  | succ m ih =>
    rw [pow_succ'] at cost
    obtain ⟨d,hd⟩ := cost
    rw [mul_assoc] at hd
    let l := 2^m*d
    change t=2*l at hd
    have dv : 2^m ∣ l := dvd_mul_right _ _
    have two : High (2*(∑ j ∈ range l, 1/pair n j)) (↑(m+1:ℕ)) := by
      simpa only [pow_one,Nat.cast_add,Nat.cast_one,add_comm] using
        (exact_two 1).high.mul (ih dv)
    have step := High.sum (s:=range l) fun j _ => pair_move n j dv
    rw [sum_sub_distrib] at step
    rw [hd,two_mul,sum_range_add]
    push_cast at two ⊢
    convert two.add step using 1
    ring

theorem odds_pair (n : ℕ) : odds n = n*(∑ j ∈ range n, 1/pair n j) := by
  have eq : odds n+odds n = 2*(n:ℚ)*(∑ j ∈ range n, 1/pair n j) := by
    unfold odds
    conv_lhs => rhs; rw [← sum_range_reflect]
    rw [← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro j mem
    have low := mem_range.mp mem
    have rev : denom (n-1-j)=2*n-denom j := by
      unfold denom
      rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
      ring
    rw [rev,pair]
    have a := (odds_exact j).ne
    have b := (other_exact n j).ne
    field_simp
    ring
  linear_combination eq/2

theorem odds_high (cost : 2^m ∣ n) : High (odds n) (2*(m:ℤ)) := by
  rw [odds_pair,two_mul]
  exact (power_div cost).mul (pair_sum n cost)

theorem rest_step (k : ℕ) : zeroRest (k+1) (k+1)-zeroRest k k=2*partialAlt k k := by
  have pad : zeroRest k k=zeroRest k (k+1) := by
    rw [zeroRest,zeroRest,sum_range_succ]
    simp [w]
  rw [pad,zeroRest,zeroRest,partialAlt,← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [w,w,w,pow_succ,Nat.choose_succ_succ]
  push_cast
  ring

theorem even_alt (n : ℕ) : 2*partialAlt (2*n) (2*n)=2/denom n := by
  have alt := Locator.alternate_zero (2*n)
  rw [pow_succ,Even.neg_one_pow (show Even (2*n) from even_two_mul _)] at alt
  rw [full_alt,denom]
  push_cast at alt
  field_simp
  linear_combination alt/2

theorem even_rest (n : ℕ) : zeroRest (2*n) (2*n)=2*odds n := by
  induction n with
  | zero => simp [odds,zeroRest]
  | succ n ih =>
    have add := rest_step (2*n+1)
    rw [vanishes (by exact ⟨n,rfl⟩),mul_zero] at add
    have step := rest_step (2*n)
    rw [← sub_eq_zero.mp add,even_alt,ih] at step
    rw [Nat.mul_succ,odds,sum_range_succ]
    unfold odds at step
    linear_combination step

theorem odd_rest (n : ℕ) : zeroRest (2*n+1) (2*n+1)=2*odds n+2/denom n := by
  have step := rest_step (2*n)
  rw [even_alt,even_rest] at step
  linear_combination step

end Stripes.Seven
