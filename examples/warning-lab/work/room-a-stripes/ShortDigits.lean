import RightLabels

noncomputable section
namespace Stripes.Binary
open Center Seven Slide SquareTest Expansion Finset

variable {i s b j m t u w r y h a : ℕ}

def digits (r s b i : ℕ) :=
  (2:ℚ)^r*harmonic ((i-b-1)/2^(s-r)) -
    2^s*(shiftPayment i b 0+shiftPayment i b 1)

/-- Two local denominators and at most seven harmonic terms give three bits.
    At the leading samples they give four bits with at most seven terms. -/
theorem short_digits (large : 4 ≤ s) (base : 2^s ≤ i)
    (last : i < 2^(s+1)) (side : b ≤ 1) (near : r ≤ 2+debit i b s) :
    High (2^s*shortPrice b i-digits r s b i) (↑(r+1:ℕ)) := by
  have top := (harmonic_level large base last side).2
  have small : debit i b s ≤ 1 := by unfold debit;split <;> omega
  have low := (Nat.pow_le_pow_right (by decide : 0<2) large).trans base
  have tail : High (adjustment b i-(shiftPayment i b 0+shiftPayment i b 1))
      (3-(↑(s-debit i b s:ℕ):ℤ)) := by
    rw [show shiftPayment i b 0+shiftPayment i b 1 =
      ∑ j ∈ range 2, shiftPayment i b j by simp [sum_range_succ]]
    change High ((∑ j ∈ range (i-b-1), shiftPayment i b j) - _) _
    rw [← sum_sdiff_eq_sub (range_mono (by omega : 2 ≤ i-b-1))]
    apply High.sum
    intro j mem
    obtain ⟨inside,out⟩ := mem_sdiff.mp mem
    exact (payment_price side top inside).2 (Nat.le_of_not_gt (mt mem_range.mpr out))
  have piece := harmonic_digits (show r ≤ s by omega) (i-b-1)
  have adjust := ((exact_two s).high.mul tail).of_le (by omega : (↑(r+1:ℕ):ℤ) ≤ _)
  have rest := (base_price large base last side).of_le (by omega : (↑(r+1:ℕ):ℤ) ≤ 4)
  convert rest.add (piece.sub adjust) using 1
  unfold digits
  ring

theorem leading_payment (large : 4 ≤ s) (base : 2^s ≤ i) (side : b ≤ 1)
    (edge : i ≤ 2^s+b) (small : j ≤ 1) : High (shiftPayment i b j) 0 := by
  have low := (Nat.pow_le_pow_right (by decide : 0<2) large).trans base
  have m4 : 4 ∣ 2^s := pow_dvd_pow 2 (by omega : 2 ≤ s)
  have cap : ¬ 4 ∣ i-(j+b+1) := by omega
  obtain ⟨d,ord⟩ := OrderTwo.exists_of_ne (show (↑(i-(j+b+1):ℕ):ℤ) ≠ 0 by omega)
  have short : d ≤ 1 := by
    by_contra! bad
    exact cap (by exact_mod_cast dvd_trans (pow_dvd_pow (2:ℤ) (by omega : 2 ≤ d)) ord.lower)
  have diff : Exact ((i:ℚ)-(j+b+1:ℕ)) d := by
    simpa [Nat.cast_sub (show j+b+1 ≤ i by omega)] using Run.of_order ord
  obtain ⟨v,den,_,slack,_⟩ := side_cost side j
  exact ((exact_two (j+b+1)).div (den.mul diff)).high.of_le (by omega)

theorem leading_digits (large : 4 ≤ s) (base : 2^s ≤ i)
    (last : i < 2^(s+1)) (side : b ≤ 1) (edge : i ≤ 2^s+b) :
    High (2^s*shortPrice b i-2) 4 := by
  have bits := short_digits large base last side
    (by simp [debit,edge] : 3 ≤ 2+debit i b s)
  have power : 2^s=8*2^(s-3) := by
    change 2^s=2^3*2^(s-3)
    rw [← pow_add,Nat.add_sub_of_le (by omega)]
  have low := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1 ≤ s-3)
  have cut : (i-b-1)/2^(s-3)=7 :=
    Nat.div_eq_of_lt_le (by omega) (by omega)
  have pay := (exact_two s).high.mul ((leading_payment large base side edge
    (by decide : 0 ≤ 1)).add (leading_payment large base side edge (by decide : 1 ≤ 1)))
  have fixed : High (2^3*harmonic 7-2) 4 := by
    convert (power_div (by decide : 2^4 ∣ 656)).div (odds_exact 17) using 1
    · norm_num [harmonic,sum_range_succ,denom]
    · decide
  rw [digits,cut] at bits
  convert (bits.add fixed).sub (pay.of_le (by omega)) using 1
  ring

end Stripes.Binary
