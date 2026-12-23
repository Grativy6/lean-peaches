import TwoDigits

namespace Stripes.Left
open Seven Center SquareTest Slide Expansion Finset

variable {b i : ℕ}

theorem first_sum (above : i < 8) (b : ℕ) :
    SquareTest.velocity b i 7 = ∑ j ∈ range 8, slopeWeight b j/((i:ℚ)-j) := by
  rw [SquareTest.velocity,sum_erase_eq_sub (mem_range.mpr above)]
  simp

theorem reject {v : ℚ} {d x : ℤ} (bad : ¬4 ∣ x) (eq : (d:ℚ)*v=(x:ℚ)) :
    ¬ High v 2 := by
  intro cost
  have paid := (int_high d).mul cost
  rw [eq] at paid
  exact bad ((Moments.high_int (h:=2)).mp paid)

set_option maxHeartbeats 1200000 in
theorem cheap_test (small : b ≤ 1) (low : 4 ≤ i) (above : i < 8)
    (fit : High (firstPrice b i-1) 2) : i=7 ∨ b=0 ∧ i=5 := by
  by_contra bad
  apply absurd fit
  rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
  · rcases (show i=4 ∨ i=6 by omega) with rfl|rfl
    · apply reject (d:=35) (by decide : ¬ (4:ℤ) ∣ 7219)
      rw [firstPrice,first_sum above,start_zero]
      norm_num [combine,slopeWeight,den,slopePair,harmonic,oldSquare,w,sum_range_succ]
    · apply reject (d:=105) (by decide : ¬ (4:ℤ) ∣ 16778)
      rw [firstPrice,first_sum above,start_zero]
      norm_num [combine,slopeWeight,den,slopePair,harmonic,oldSquare,w,sum_range_succ]
  · rcases (show i=4 ∨ i=5 ∨ i=6 by omega) with rfl|rfl|rfl
    · apply reject (d:=175) (by decide : ¬ (4:ℤ) ∣ 2703)
      rw [firstPrice,first_sum above,start_one]
      norm_num [combine,slopeWeight,den,slopePair,harmonic,oldSquare,w,sum_range_succ]
    · apply reject (d:=105) (by decide : ¬ (4:ℤ) ∣ 1697)
      rw [firstPrice,first_sum above,start_one]
      norm_num [combine,slopeWeight,den,slopePair,harmonic,oldSquare,w,sum_range_succ]
    · apply reject (d:=735) (by decide : ¬ (4:ℤ) ∣ -586)
      rw [firstPrice,first_sum above,start_one]
      norm_num [combine,slopeWeight,den,slopePair,harmonic,oldSquare,w,sum_range_succ]

end Stripes.Left
