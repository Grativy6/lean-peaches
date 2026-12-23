import SevenSeed

/- Only two digits of the square condition are needed to discard
   five of the eight possible first-block labels. -/
noncomputable section
namespace Stripes.Left
open Seven Center SquareTest Slide Expansion Finset Stride
open Moments (high_int)
open Window.K (ways)

variable {m b i u p J : ℕ}

def firstPrice (b i : ℕ) : ℚ :=
  combine (2^2) (2^i) ((-1)^b) (den i b) (ways i b) (slopePair b i)
    (SquareTest.velocity b i 7) (oldSquare b i)

theorem slope_cut (small : b ≤ 1) (above : i < 8) (old : 7 ≤ J) :
    High (SquareTest.velocity b i J-SquareTest.velocity b i 7) 2 := by
  have part : (range (7+1)).erase i ⊆ (range (J+1)).erase i := by
    intro j mem
    obtain ⟨diff,fit⟩ := mem_erase.mp mem
    exact mem_erase.mpr ⟨diff,range_mono (by omega : 7+1 ≤ J+1) fit⟩
  rw [SquareTest.velocity,SquareTest.velocity,← sum_sdiff_eq_sub part]
  apply High.sum
  intro j mem
  obtain ⟨inside,out⟩ := mem_sdiff.mp mem
  have diff := (mem_erase.mp inside).1.symm
  have high : 8 ≤ j := by
    by_contra! bad
    exact out (mem_erase.mpr ⟨diff.symm,mem_range.mpr bad⟩)
  obtain ⟨v,lim,cost⟩ := natural_difference diff
  rw [max_eq_right (by omega : i ≤ j)] at lim
  have := two_spare j high
  exact ((strong_slope small _).div cost).of_le (by omega)

theorem price_cut (large : 4 ≤ p) (small : b ≤ 1) (low : 4 ≤ i) (above : i < 8) :
    High (priceAt p 2 b i-firstPrice b i) 2 := by
  obtain ⟨d,ord⟩ := OrderTwo.exists_of_ne (show (ways i b:ℤ) ≠ 0 by
    exact_mod_cast (Window.K.positive _ _).ne')
  have dv : 2^d ∣ ways i b := by exact_mod_cast ord.lower
  have bound := cheap small dv (by exact above : i < 2^(2+1))
  have exactD : Exact (ways i b:ℚ) d := by simpa using Run.of_order ord
  have sign : High ((-1:ℚ)^b) 0 := by simpa using int_high ((-1)^b)
  have factor := (((exact_two 2).high.mul sign).mul (den_low small (by omega : b < i))).div exactD
  have size := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ p+3)
  have rest := slope_cut small above (by unfold lastIndex;omega : 7 ≤ lastIndex p)
  convert (factor.mul rest).of_le (by omega : (2:ℤ) ≤ (↑(2:ℕ)+0+b-d)+2) using 1
  unfold priceAt firstPrice combine
  ring

theorem odd_price_target (late : 28 ≤ m) (small : b ≤ 1) (low : 4 ≤ i) (above : i < 8)
    (test : High (priceAt m.log2 2 b i*(u:ℚ)^2-1) (↑(m-2:ℕ))) :
    High (firstPrice b i-1) 2 := by
  have C := (price_parts small (by omega : b < i) (by decide : 1 ≤ 2) above m.log2).2.2
  have odd : Odd u := by
    rcases Nat.even_or_odd u with even|odd
    · have pay : High (u:ℚ) 1 := by
        simpa using power_div (show 2^1 ∣ u by simpa [even_iff_two_dvd] using even)
      have first : High (priceAt m.log2 2 b i*(u:ℚ)^2) 1 := by
        rw [sq]
        exact (C.mul (pay.mul pay)).of_le (by decide)
      have diff : High (1:ℚ) 1 :=
        by simpa using first.sub (test.of_le (by omega : (1:ℤ) ≤ ↑(m-2:ℕ)))
      have := one_exact.le diff
      omega
    exact odd
  have square : High ((u:ℚ)^2-1) 2 := by
    obtain ⟨x,rfl⟩ := odd
    convert power_div (show 2^2 ∣ 4*(x*x+x) from dvd_mul_right 4 _) using 1
    push_cast
    ring
  have first := (C.mul square).of_le (by decide : (2:ℤ) ≤ 0+2)
  have cut := price_cut (covers late).1 small low above
  convert ((test.of_le (by omega : (2:ℤ) ≤ ↑(m-2:ℕ))).sub first).sub cut using 1
  ring

end Stripes.Left
