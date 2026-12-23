import MirrorBound
import SquareChoice

noncomputable section
namespace Stripes.Binary
open Center Slide SquareTest Seven Expansion

variable {m u y z : ℕ}

/-- The square test at i=16 in the second quarter
    of block two. The size test for an actual split is separate. -/
structure Mirror (m y : ℕ) : Prop where
  odd : Odd y
  floor : 2^(m-6) ≤ y
  top : y < 2^(m-5)
  test : Reads m y

theorem first_solution (late : 28 ≤ m) :
    ∃ u : ℕ, u < 2^(m-6) ∧ Odd u ∧ Reads m u := by
  have low : 3 ≤ m-5 := by omega
  obtain ⟨u,size,odd,bits⟩ := (leading_iff (by decide : 4 ≤ 4)
    (by decide : 2^4 ≤ 16) (by decide) (by decide : 0 ≤ 1)
    (by decide) low (a:=1)).mpr (by decide)
  refine ⟨u,by rwa [show m-6=m-5-1 by omega],odd,?_⟩
  rw [show m-5+1=m-4 by omega,Nat.cast_one,mul_one] at bits
  exact bits

theorem reflected (late : 28 ≤ m) (small : u < 2^(m-6)) (odd : Odd u)
    (test : Reads m u) : Mirror m (2^(m-6)+u) ∧ Mirror m (2^(m-5)-u) := by
  have step : 2^(m-5)=2*2^(m-6) := by rw [← pow_succ',show m-6+1=m-5 by omega]
  have pos := odd.pos
  have left : 2 ∣ 2^(m-6) := by
    simpa only [pow_one] using pow_dvd_pow (2:ℕ) (by omega : 1 ≤ m-6)
  have firstOdd : Odd (2^(m-6)+u) := (even_iff_two_dvd.mpr left).add_odd odd
  have secondOdd : Odd (2^(m-5)-u) := by
    rw [← Nat.not_even_iff_odd,even_iff_two_dvd]
    have no : ¬2 ∣ u := by rw [← even_iff_two_dvd,Nat.not_even_iff_odd];exact odd
    omega
  have price := first_cost.high.mul (exact_two (m-6)).high
  have tail := (exact_two (m-6)).high.of_le (by omega : (1:ℤ) ≤ ↑(m-6:ℕ))
  have even := even_part u
  have mid : High (2*(2:ℚ)^(m-6)) 1 := by
    simpa using even_part (2^(m-6))
  refine ⟨⟨firstOdd,by omega,by omega,?_⟩,⟨secondOdd,by omega,by omega,?_⟩⟩
  · unfold Reads at test ⊢
    convert test.add ((price.mul (tail.add even)).of_le (by omega)) using 1
    push_cast
    ring
  unfold Reads at test ⊢
  have extra := (nat_high 2).mul (mid.sub even)
  convert test.add ((price.mul extra).of_le (by omega)) using 1
  rw [Nat.cast_sub (by omega),step]
  push_cast
  ring

theorem pair_exists (late : 28 ≤ m) :
    ∃ y z : ℕ, Mirror m y ∧ Mirror m z ∧ y+z=3*2^(m-6) ∧ y ≠ z := by
  obtain ⟨u,size,odd,bits⟩ := first_solution late
  have both := reflected late size odd bits
  have step : 2^(m-5)=2*2^(m-6) := by rw [← pow_succ',show m-6+1=m-5 by omega]
  have paid : 4 ∣ 2^(m-6) := pow_dvd_pow 2 (by omega : 2 ≤ m-6)
  have no : ¬2 ∣ u := by rw [← even_iff_two_dvd,Nat.not_even_iff_odd];exact odd
  exact ⟨_,_,both.1,both.2,by omega,by omega⟩

theorem mirror_fit (late : 28 ≤ m) (top : y < 2^(m-5)) :
    right 1 3 m y ≤ 2^(m-1) := by
  rw [right,mul_one,show 2^(m-1)=4*2^(m-3) by
    change 2^(m-1)=2^2*2^(m-3)
    rw [← pow_add,show 2+(m-3)=m-1 by omega]]
  have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : m-5 ≤ m-3)
  omega

theorem pair_full (late : 28 ≤ m) (one : Mirror m y) (two : Mirror m z)
    (align : y+z=3*2^(m-6)) :
    Full m (right 1 3 m y) ∨ Full m (right 1 3 m z) := by
  by_contra! none
  obtain ⟨large,lo,hi⟩ := gap_small late one.test (mirror_fit late one.top) none.1 one.floor one.top
  obtain ⟨_,lower,upper⟩ := gap_small late two.test (mirror_fit late two.top) none.2 two.floor two.top
  have div : 2^(m-m.log2) ∣ right 1 3 m y+right 1 3 m z := by
    have factor : 2^(m-m.log2) ∣ 2^(m-3)*1 :=
      dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
    rw [right,right,add_add_add_comm,align]
    exact dvd_add (dvd_add factor factor)
      (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)
  have read := Nat.mod_eq_zero_of_dvd div
  rw [Nat.add_mod,Nat.mod_eq_of_lt (by omega)] at read
  omega

end Stripes.Binary
