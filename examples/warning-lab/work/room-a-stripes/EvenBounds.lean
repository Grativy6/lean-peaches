import EvenQuotient

namespace Stripes.Left

variable {l u j : ℤ}

theorem tail_five (div : 65536 ∣ l) (square : u^2 ≡ 59729 [ZMOD 65536]) :
    tailFive l u ≡ 22405 [ZMOD 65536] := by
  have zero := Int.modEq_zero_iff_dvd.mpr div
  have clean : tailFive l u ≡ tailFive 0 u [ZMOD 65536] := by unfold tailFive;gcongr
  have fourth : u^4 ≡ 59729^2 [ZMOD 65536] := by simpa only [← pow_mul] using square.pow 2
  have eq : tailFive 0 u = -273+2254350*u^2-619438296*u^4 := by simp [tailFive]
  rw [eq] at clean
  apply clean.trans
  apply Int.ModEq.trans (b:=-273+2254350*59729-619438296*59729^2)
  · gcongr
  · decide

theorem bound_five (large : 65536 ≤ l) (pos : 0 < u) (short : 31*u < l)
    (form : 6241*u^2+14658*l*u+79=l^2*j) : 0 < j ∧ j ≤ 479 := by
  have positive : 0<l := by omega
  have low : 0<l^2*j := by rw [← form];positivity
  have first := mul_lt_mul_of_pos_right short pos
  have second := mul_lt_mul_of_pos_right short positive
  have reserve : 65536 ≤ l^2 := by nlinarith
  have top : l^2*j < l^2*480 := by
    nlinarith only [form,first,second,reserve,large,mul_le_mul_of_nonneg_left large positive.le]
  exact ⟨pos_of_mul_pos_right low (by positivity),by
    have := lt_of_mul_lt_mul_left top (by positivity : 0 ≤ l^2);omega⟩

theorem no_five (large : 65536 ≤ l) (dyadic : ∃ n : ℕ, l=2^n) (div : 65536 ∣ l)
    (pos : 0 < u) (short : 31*u < l) : ¬ l^2*65536 ∣ payFive l u := by
  intro hit
  have odd : ¬(2:ℤ) ∣ 21*(237+36922*l*u)*9 := by
    rw [← even_iff_two_dvd,Int.not_even_iff_odd]
    exact ((show Odd (21:ℤ) by decide).mul ((show Odd (237:ℤ) by decide).add_even
      (((show Even (36922:ℤ) by decide).mul_right l).mul_right u))).mul (by decide)
  have eq : 9*(6241*u^2+14658*l*u+79) =
      237*(3+237*u^2)+mixed 3 237 1024 36922*l*u := by unfold mixed;ring
  obtain ⟨sq,j,form,co⟩ := carry (by omega) dyadic div odd eq hit
  have square := low_square (w:=59729) (by decide) sq (by decide)
  have final : j ≡ 53327 [ZMOD 65536] :=
    reduce_price square (tail_five div square) (by decide) co (by decide)
  obtain ⟨low,hi⟩ := bound_five large pos short form
  rw [Int.modEq_iff_dvd] at final
  omega

theorem tail_seven (div : 65536 ∣ l) (square : u^2 ≡ 18057 [ZMOD 65536]) :
    tailSeven l u ≡ 2615 [ZMOD 65536] := by
  have zero := Int.modEq_zero_iff_dvd.mpr div
  have clean : tailSeven l u ≡ tailSeven 0 u [ZMOD 65536] := by unfold tailSeven;gcongr
  have fourth : u^4 ≡ 18057^2 [ZMOD 65536] := by simpa only [← pow_mul] using square.pow 2
  have eq : tailSeven 0 u = -5481+820620108*u^2-584276541516*u^4 := by simp [tailSeven]
  rw [eq] at clean
  apply clean.trans
  apply Int.ModEq.trans (b:=-5481+820620108*18057-584276541516*18057^2)
  · gcongr
  · decide

theorem bound_seven (large : 65536 ≤ l) (pos : 0 < u) (short : 127*u < l)
    (form : 2048917*u^2+4608630*l*u+5955=l^2*j) : 0 < j ∧ j ≤ 36415 := by
  have positive : 0<l := by omega
  have low : 0<l^2*j := by rw [← form];positivity
  have first := mul_lt_mul_of_pos_right short pos
  have second := mul_lt_mul_of_pos_right short positive
  have reserve : 65536 ≤ l^2 := by nlinarith
  have top : l^2*j < l^2*36416 := by
    nlinarith only [form,first,second,reserve,large,mul_le_mul_of_nonneg_left large positive.le]
  exact ⟨pos_of_mul_pos_right low (by positivity),by
    have := lt_of_mul_lt_mul_left top (by positivity : 0 ≤ l^2);omega⟩

theorem no_seven (large : 65536 ≤ l) (dyadic : ∃ n : ℕ, l=2^n) (div : 65536 ∣ l)
    (pos : 0 < u) (short : 127*u < l) : ¬ l^2*65536 ∣ paySeven l u := by
  intro hit
  have odd : ¬(2:ℤ) ∣ 21*(15483+12676820*l*u)*117 := by
    rw [← even_iff_two_dvd,Int.not_even_iff_odd]
    exact ((show Odd (21:ℤ) by decide).mul ((show Odd (15483:ℤ) by decide).add_even
      (((show Even (12676820:ℤ) by decide).mul_right l).mul_right u))).mul (by decide)
  have eq : 117*(2048917*u^2+4608630*l*u+5955) =
      15483*(45+15483*u^2)+mixed 45 15483 71670 12676820*l*u := by unfold mixed;ring
  obtain ⟨sq,j,form,co⟩ := carry (by omega) dyadic div odd eq hit
  have square := low_square (w:=18057) (by decide) sq (by decide)
  have final : j ≡ 45811 [ZMOD 65536] :=
    reduce_price square (tail_seven div square) (by decide) co (by decide)
  obtain ⟨low,hi⟩ := bound_seven large pos short form
  rw [Int.modEq_iff_dvd] at final
  omega

end Stripes.Left
