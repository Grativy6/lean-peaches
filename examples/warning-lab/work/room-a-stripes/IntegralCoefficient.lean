import PreciseProducts
import PreciseSum

noncomputable section
namespace Stripes.SquareTest
open Center Finset Slide Expansion
open Moments (high_int)
open Window.K (ways)

variable {b i v p J : ℕ}

theorem cost_one (small : b ≤ 1) (rate : 2^v ∣ ways i b)
    (short : i < 2^(p+1)) (J : ℕ) :
    High (velocity b i J) ((v:ℤ)-p-b) := by
  apply High.sum
  intro j mem
  have diff := (mem_erase.mp mem).1.symm
  obtain ⟨u,_,cost⟩ := natural_difference diff
  have div : (2:ℤ)^u ∣ (i:ℤ)-j :=
    high_int.mp (by rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast];exact cost.high)
  have := shared_cost small rate short diff div
  exact ((strong_slope small j).div cost).of_le (by omega)

theorem cost_two (small : b ≤ 1) (rate : 2^v ∣ ways i b)
    (before : b < i) (pos : 1 ≤ p) :
    High (oldSquare b i) (2*(v:ℤ)-i-p-b) := by
  apply High.sum
  intro j mem
  have le := mem_range_succ_iff.mp mem
  obtain ⟨u,_,cost⟩ := natural_difference (le.trans_lt before).ne'
  have div : (2:ℤ)^u ∣ (i:ℤ)-j :=
    high_int.mp (by rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast];exact cost.high)
  have := double_cost small rate pos le before div
  exact ((weight le).div cost.sq).high.of_le (by omega)

theorem coefficients (small : b ≤ 1) (before : b < i) (pos : 1 ≤ p)
    (short : i < 2^(p+1)) :
    High (slopePair b i) (-(p:ℤ)) ∧
    High (((-1:ℚ)^b*(den i b:ℚ)/(ways i b:ℚ))*velocity b i (lastIndex p)) (-(p:ℤ)) ∧
    High (((-1:ℚ)^b*(den i b:ℚ)*2^i/(ways i b:ℚ)^2)*oldSquare b i) (-(p:ℤ)) := by
  obtain ⟨t,price⟩ := OrderTwo.exists_of_ne (show (ways i b:ℤ) ≠ 0 by
    exact_mod_cast (Window.K.positive i b).ne')
  have low : 2^t ∣ ways i b := by exact_mod_cast price.lower
  have d : Exact (ways i b:ℚ) t := by simpa using Run.of_order price
  have sig : High ((-1:ℚ)^b) 0 := by simpa using int_high ((-1)^b)
  have prod := sig.mul (den_low small before)
  refine ⟨(harmonic_low (before.trans short)).sub (harmonic_low (by omega)),?_,?_⟩
  · exact ((prod.div d).mul (cost_one small low short _)).of_le (by omega)
  · exact (((prod.mul (exact_two i).high).div d.sq).mul
      (cost_two small low before pos)).of_le (by omega)

theorem integral (small : b ≤ 1) (before : b < i) (pos : 1 ≤ p)
    (short : i < 2^(p+1)) : High (coefficient p b i) 0 := by
  obtain ⟨a,b,c⟩ := coefficients small before pos short
  exact ((exact_two p).high.mul ((a.neg.add b).sub c)).of_le (by omega)

end Stripes.SquareTest
