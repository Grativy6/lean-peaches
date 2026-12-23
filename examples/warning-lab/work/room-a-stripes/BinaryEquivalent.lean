import BinaryCorrection

noncomputable section
namespace Stripes.Binary
open Center Slide SquareTest Expansion Seven
open Window.K (ways)

variable {m s i b u w : ℕ}

theorem level_size (_late : 28 ≤ m) (above : i < 2^(s+1)) (le : s ≤ m.log2) :
    i < 2^(m.log2+1) ∧ i ≤ lastIndex m.log2 := by
  have high := above.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : s+1 ≤ m.log2+1))
  have eq : 2^(m.log2+3)=4*2^(m.log2+1) := by rw [show m.log2+3=2+(m.log2+1) by omega,pow_add];rfl
  exact ⟨high,by unfold lastIndex;rw [eq];omega⟩

theorem stable (late : 28 ≤ m) (big : 16 ≤ i) (above : i < 2^(s+1))
    (le : s ≤ m.log2) (side : b ≤ 1) :
    High (priceAt m.log2 s b i-2^s*shortPrice b i) m := by
  obtain ⟨high,fit⟩ := level_size late above le
  obtain ⟨first,second,last⟩ := long_price late high
  have principal := last.mul (exact_two i).high
  have useful : High ((2:ℚ)^i*U (lastIndex m.log2-i)) (↑(m+2:ℕ)) := by
    rw [mul_comm]
    exact principal.of_le (by omega)
  rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
  · rw [shortPrice,ite_eq_left rfl,close_zero (by omega) fit]
    exact ((exact_two s).high.mul (first.neg.add useful)).of_le (by omega)
  rw [shortPrice,ite_eq_right one_ne_zero,close_one (by omega) fit]
  obtain ⟨v,lim,den⟩ := positive_price i
  have cap := lim.trans ((Nat.log_mono_right (show i+1 ≤ 2^(s+1) by omega)).trans
    (Nat.log_pow (by decide) _).le)
  have left := (((nat_high i).sub one_exact.high).mul first).of_le
    (by omega : (↑(m+2:ℕ):ℤ) ≤ 0+↑(m+2:ℕ))
  have whole : High (2*(i:ℚ)) 0 := by simpa using nat_high (2*i)
  have right := (whole.mul second).of_le (by omega : (↑(m+2:ℕ):ℤ) ≤ 0+↑(m+2:ℕ))
  exact ((exact_two s).high.mul (((left.sub right).add useful).div den)).of_le (by omega)

theorem finite_square (late : 28 ≤ m) (big : 16 ≤ i) (above : i < 2^(s+1))
    (le : s ≤ m.log2) (side : b ≤ 1)
    (square : High (priceAt m.log2 s b i*(u:ℚ)^2-w) (↑(m-s:ℕ))) :
    High (2^s*shortPrice b i*(u:ℚ)^2-w) (↑(m-s:ℕ)) := by
  have weight : High ((u:ℚ)^2) 0 := by rw [sq];exact (nat_high u).mul (nat_high u)
  have step := ((stable late big above le side).mul weight).of_le
    (by omega : (↑(m-s:ℕ):ℤ) ≤ m+0)
  convert square.sub step using 1
  ring

end Stripes.Binary
