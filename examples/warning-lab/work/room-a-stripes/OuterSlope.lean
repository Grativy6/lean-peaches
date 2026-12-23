import PoleReturn

/- Plain rational coefficients for the finite expansion. -/
noncomputable section
namespace Stripes.SquareTest
open Center Slide Stride Density
open Moments (high_int)
open Window.K (ways)

variable {b i j N m g : ℕ}

def slopeWeight (b j : ℕ) : ℚ :=
  if j=0 then 0 else if j ≤ b then -2 else
    -((-1:ℚ)^b)*2^j/(den j b:ℚ)

theorem den_price (above : b < j) :
    ∃ h ≤ j, Exact (den j b:ℚ) (h:ℤ) := by
  have low : b ≤ j-1 := by omega
  have eq : den j b*((b.factorial:ℤ)*(j-1-b).factorial)=j.factorial := by
    rw [den,mul_assoc,← mul_assoc ((j-1).choose b:ℤ),← Nat.cast_mul,← Nat.cast_mul,
      Nat.choose_mul_factorial_mul_factorial low,← Nat.cast_mul,Nat.mul_factorial_pred
        (show j≠0 by omega)]
  have ne : den j b≠0 := by
    intro h
    rw [h,zero_mul] at eq
    exact Nat.factorial_ne_zero j (by exact_mod_cast eq.symm)
  obtain ⟨h,ord⟩ := OrderTwo.exists_of_ne ne
  have big := (factorial_order j).le
    (dvd_trans (dvd_mul_of_dvd_left ord.lower _) (dvd_of_eq eq))
  exact ⟨h,big.trans (Address.vf_small (by omega)).le,Run.of_order ord⟩

theorem slope_price (b j : ℕ) : High (slopeWeight b j) 0 := by
  rw [slopeWeight]
  split
  · exact Or.inl rfl
  split
  · simpa using int_high (-2)
  · rename_i new
    obtain ⟨h,small,ord⟩ := den_price (by omega : b < j)
    have one : High (-((-1:ℚ)^b)) 0 := by simpa using (int_high ((-1)^b)).neg
    have two : High ((2:ℚ)^j) j := by simpa using (Run.of_order (OrderTwo.pow j)).high
    exact ((one.mul two).div ord).of_le (by omega)

theorem weight_error (small : b ≤ 1) (above : j < 2^g) (wide : g ≤ m)
    (pos : 0 < N) (dv : 2^m ∣ N) :
    High ((w (N+b) j:ℚ)-w b j-N*slopeWeight b j) (2*(m:ℤ)-g) := by
  by_cases z : j=0
  · simp [z,slopeWeight,w,High]
  by_cases low : j ≤ b
  · have ij : j=1 := by omega
    have ib : b=1 := by omega
    subst b j
    simp only [slopeWeight,ite_false,ite_true,le_refl,one_ne_zero,w,Nat.choose_one_right]
    left
    push_cast
    ring
  have new : b < j := by omega
  obtain ⟨v,cap,D⟩ := den_price new
  have linear := weight_precision new (by omega : b < N+b)
    (by simpa using dv : 2^m ∣ N+b-b) wide above
  change (2:ℤ)^(m+j+(m-g)) ∣ w (N+b) j*den j b+(-1:ℤ)^b*2^j*((↑(N+b):ℤ)-b) at linear
  have pay := (high_int.mpr linear).div D
  apply (Moments.replace_high (x:=((w (N+b) j:ℚ)-w b j-N*slopeWeight b j))
    (y:=((↑(w (N+b) j*den j b+(-1:ℤ)^b*2^j*((↑(N+b):ℤ)-b)):ℚ)/(den j b:ℚ)))
    (by
      left
      rw [slopeWeight,ite_eq_right z,ite_eq_right low,show w b j=0 by
        simp [w,Nat.choose_eq_zero_of_lt new]]
      push_cast
      have ne := D.ne
      field_simp
      ring)).mpr
  exact pay.of_le (by omega)

end Stripes.SquareTest
