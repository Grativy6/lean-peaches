import OuterCoefficient
import LastWeightBit

noncomputable section
namespace Stripes.SquareTest
open Center Moments Slide Expansion

variable {j b m g N p : ℕ}

theorem den_size (small : b ≤ 1) (new : b < j) :
    ∃ v ≤ Nat.log 2 j, Exact (den j b:ℚ) v := by
  have first := Nat.le_log_of_pow_le (by decide : 1 < 2)
    (Nat.ordProj_le 2 (show j≠0 by omega))
  rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
  · refine ⟨_,first,?_⟩
    simp only [den,Nat.choose_zero_right,Nat.cast_one,mul_one,Int.cast_natCast]
    exact ⟨by positivity,nat_cost j⟩
  · have second := (Nat.le_log_of_pow_le (by decide : 1 < 2)
      (Nat.ordProj_le 2 (show j-1≠0 by omega))).trans
        (Nat.log_mono_right (Nat.sub_le j 1))
    have price : (j*(j-1)).factorization 2 ≤ Nat.log 2 j := by
      rw [Nat.factorization_mul (by omega : j≠0) (by omega : j-1≠0),Finsupp.add_apply]
      by_cases even : 2 ∣ j
      · rw [Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ j-1),add_zero]
        exact first
      rw [Nat.factorization_eq_zero_of_not_dvd even,zero_add]
      exact second
    refine ⟨_,price,?_⟩
    rw [den,Nat.choose_one_right,← Nat.cast_mul,Int.cast_natCast]
    exact ⟨by exact_mod_cast mul_ne_zero (by omega : j≠0) (by omega : j-1≠0),nat_cost _⟩

theorem strong_slope (small : b ≤ 1) (j : ℕ) :
    High (slopeWeight b j) ((j:ℤ)-Nat.log 2 j) := by
  rw [slopeWeight]
  split
  · exact Or.inl rfl
  split
  · rename_i low
    have eq : j=1 := by omega
    have pay := (exact_two 1).high.neg
    simpa [eq] using pay
  · rename_i above
    obtain ⟨v,le,price⟩ := den_size small (by omega : b < j)
    have sign : High (-((-1:ℚ)^b)) 0 := by simpa using (int_high ((-1)^b)).neg
    exact ((sign.mul (exact_two j).high).div price).of_le (by omega)

theorem strong_weight (small : b ≤ 1) (above : j < 2^g) (wide : g ≤ m)
    (pos : 0 < N) (dv : 2^m ∣ N) :
    High ((w (N+b) j:ℚ)-w b j-N*slopeWeight b j) (2*(m:ℤ)+j-2*Nat.log 2 j) := by
  by_cases z : j=0
  · simp [z,slopeWeight,w,High]
  by_cases below : j ≤ b
  · have ij : j=1 := by omega
    have ib : b=1 := by omega
    subst b j
    simp only [slopeWeight,ite_false,ite_true,le_refl,one_ne_zero,w,Nat.choose_one_right]
    left
    push_cast
    ring
  have new : b < j := by omega
  obtain ⟨v,cap,D⟩ := den_size small new
  have cheap := Nat.log_lt_of_lt_pow z above
  have left : b < 2^Nat.log 2 j := by
    by_cases l : b=0
    · rw [l];exact Nat.two_pow_pos _
    have lo := Nat.le_log_of_pow_le (by decide : 1<2) (by omega : 2^1 ≤ j)
    have := Nat.pow_le_pow_right (by decide : 0 < 2) lo
    omega
  have eq := linear_weight left new (by omega : b < N+b)
    (by simpa using dv : 2^m ∣ N+b-b) (by omega) (Nat.lt_pow_succ_log_self (by decide) j)
  change (2:ℤ)^(2*m+j-Nat.log 2 j) ∣ w (N+b) j*den j b+(-1:ℤ)^b*2^j*((↑(N+b):ℤ)-b) at eq
  have pay := (high_int.mpr eq).div D
  apply (replace_high (x:=((w (N+b) j:ℚ)-w b j-N*slopeWeight b j))
    (y:=((↑(w (N+b) j*den j b+(-1:ℤ)^b*2^j*((↑(N+b):ℤ)-b)):ℚ)/(den j b:ℚ)))
    (by
      left
      rw [slopeWeight,ite_eq_right z,ite_eq_right below,show w b j=0 by
        simp [w,Nat.choose_eq_zero_of_lt new]]
      push_cast
      have ne := D.ne
      field_simp
      ring)).mpr
  exact pay.of_le (by omega)

end Stripes.SquareTest
