import LeadingZeros

noncomputable section
namespace Stripes.Group3
open Seven Center SquareTest Slide Expansion Finset
open Moments (high_int)
open Window.K (ways)

variable {p b i J j w m u : ℕ}

def localPrice (b i : ℕ) : ℚ :=
  combine (2^3) (2^i) ((-1)^b) (den i b) (ways i b) (slopePair b i)
    (SquareTest.velocity b i 15) (oldSquare b i)

theorem late_term (low : 16 ≤ j) : 2*Nat.log 2 j+3 ≤ j := by
  have number (p : ℕ) (ok : 4 ≤ p) : 2*p+3 ≤ 2^p := by
    induction p,ok using Nat.le_induction with
    | base => decide
    | succ p _ ih => rw [pow_succ];omega
  exact (number _ (Nat.le_log_of_pow_le (by decide) (show 2^4 ≤ j by omega))).trans
    (Nat.pow_log_le_self _ (by omega))

theorem slope_prefix (small : b ≤ 1) (above : i < 16) (old : 15 ≤ J) :
    High (SquareTest.velocity b i J-SquareTest.velocity b i 15) 3 := by
  have part : (range (15+1)).erase i ⊆ (range (J+1)).erase i := by
    intro j mem
    obtain ⟨diff,fit⟩ := mem_erase.mp mem
    exact mem_erase.mpr ⟨diff,range_mono (by omega : 15+1 ≤ J+1) fit⟩
  rw [SquareTest.velocity,SquareTest.velocity,← sum_sdiff_eq_sub part]
  apply High.sum
  intro j mem
  obtain ⟨inside,out⟩ := mem_sdiff.mp mem
  have diff := (mem_erase.mp inside).1.symm
  have high : 16 ≤ j := by
    by_contra! bad
    exact out (mem_erase.mpr ⟨diff.symm,mem_range.mpr bad⟩)
  obtain ⟨v,lim,cost⟩ := natural_difference diff
  rw [max_eq_right (by omega : i ≤ j)] at lim
  have := late_term high
  exact ((strong_slope small _).div cost).of_le (by omega)

theorem price_prefix (large : 4 ≤ p) (small : b ≤ 1) (low : 8 ≤ i) (above : i < 16) :
    High (priceAt p 3 b i-localPrice b i) 3 := by
  obtain ⟨d,ord⟩ := OrderTwo.exists_of_ne (show (ways i b:ℤ) ≠ 0 by
    exact_mod_cast (Window.K.positive _ _).ne')
  have dv : 2^d ∣ ways i b := by exact_mod_cast ord.lower
  have bound := cheap small dv (by exact above : i < 2^(3+1))
  have exactD : Exact (ways i b:ℚ) d := by simpa using Run.of_order ord
  have sign : High ((-1:ℚ)^b) 0 := by simpa using int_high ((-1)^b)
  have factor := (((exact_two 3).high.mul sign).mul (den_low small (by omega : b < i))).div exactD
  have size := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ p+3)
  have rest := slope_prefix small above (by unfold lastIndex;omega : 15 ≤ lastIndex p)
  convert (factor.mul rest).of_le (by omega : (3:ℤ) ≤ (↑(3:ℕ)+0+b-d)+3) using 1
  unfold priceAt localPrice combine
  ring

theorem square_unit (odd : Odd u) : High ((u:ℚ)^2-1) 3 := by
  obtain ⟨v,rfl⟩ := odd
  have consecutive : 2 ∣ v*(v+1) := by
    rcases Nat.even_or_odd v with even|odd
    · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp even) _
    · exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp (by simpa using odd.add_odd (by decide : Odd (1:ℕ)))) _
  have pay : 2^3 ∣ 4*(v*(v+1)) := mul_dvd_mul (dvd_refl 4) consecutive
  convert power_div pay using 1
  push_cast
  ring

theorem block_price (late : 28 ≤ m) (small : b ≤ 1) (low : 8 ≤ i) (above : i < 16)
    (left : 0 < w) (right : w < 4)
    (test : High (priceAt m.log2 3 b i*(u:ℚ)^2-w) (↑(m-3:ℕ))) :
    High (localPrice b i-w) 3 := by
  have C := (price_parts small (by omega : b < i) (by decide : 1 ≤ 3) above m.log2).2.2
  have odd : Odd u := by
    rcases Nat.even_or_odd u with even|odd
    · have pay : High (u:ℚ) 1 := by
        simpa using power_div (show 2^1 ∣ u by simpa [even_iff_two_dvd] using even)
      have first : High (priceAt m.log2 3 b i*(u:ℚ)^2) 2 := by
        rw [sq]
        exact (C.mul (pay.mul pay)).of_le (by decide)
      have diff : High ((w:ℤ):ℚ) (↑(2:ℕ)) :=
        by simpa using first.sub (test.of_le (by omega : (2:ℤ) ≤ ↑(m-3:ℕ)))
      have bad : 2^2 ∣ w := by exact_mod_cast (high_int.mp diff)
      omega
    exact odd
  have first := (C.mul (square_unit odd)).of_le (by decide : (3:ℤ) ≤ 0+3)
  have cut := price_prefix (covers late).1 small low above
  convert ((test.of_le (by omega : (3:ℤ) ≤ ↑(m-3:ℕ))).sub first).sub cut using 1
  ring

theorem full_sum (above : i < 16) (b : ℕ) :
    SquareTest.velocity b i 15 = ∑ j ∈ range 16, slopeWeight b j/((i:ℚ)-j) := by
  rw [SquareTest.velocity,sum_erase_eq_sub (mem_range.mpr above)]
  simp

theorem reduce_block {x d : ℤ} (hit : High (localPrice b i-w) 3)
    (eq : (d:ℚ)*localPrice b i=(x:ℚ)) : (8:ℤ) ∣ x-d*w := by
  apply (high_int (h:=3)).mp
  have bound := (int_high d).mul hit
  rw [mul_sub,eq] at bound
  push_cast
  exact bound

end Stripes.Group3
