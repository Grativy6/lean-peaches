import LinearStep
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
noncomputable section
namespace Window.Roots
open Window.Settling Polynomial Finset

-- A square factor coming from a distinct root is harmless even when
-- the factor is even. Division by a unit would be too strong here.
theorem remove_sq {a b : D} (ne : a≠0) : IsSquare (a^2*b) ↔ IsSquare b := by
  constructor
  · rintro ⟨t,e⟩
    rw [←sq] at e
    have dv : a^2 ∣ t^2 := ⟨b,e.symm⟩
    obtain ⟨u,rfl⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 2≠0)).mp dv
    rw [mul_pow] at e
    exact ⟨u,by rw [←sq]; exact mul_left_cancel₀ (pow_ne_zero _ ne) e⟩
  · exact fun h => (IsSquare.sq _).mul h

theorem linear {P : D[X]} (m : P.Monic) (d : P.natDegree=1) :
    ∃ z : D, P.IsRoot z := by
  have h := eq_X_add_C_of_degree_eq_one
    (show P.degree=1 by rw [←Nat.cast_one,degree_eq_iff_natDegree_eq_of_pos one_pos];exact d)
  rw [m.leadingCoeff,map_one,one_mul] at h
  exact ⟨-P.coeff 0,by rw [IsRoot,h];simp⟩

-- For a monic quadratic, the numerator of the quadratic formula is
-- divisible by two. Establish that fact before forming the root.
theorem quadratic {P : D[X]} (m : P.Monic) (d : P.natDegree=2) (sqD : IsSquare P.discr) :
    ∃ z : D, P.IsRoot z := by
  have h : P.degree=2 := by
    have e := (degree_eq_iff_natDegree_eq_of_pos (by decide : 0<2)).mpr d
    exact_mod_cast e
  have c2 : P.coeff 2=1 := by
    have z := coeff_natDegree.trans m.leadingCoeff
    rwa [d] at z
  obtain ⟨s,e⟩ := sqD
  rw [discr_of_degree_eq_two h,c2,mul_one] at e
  have dvd : (2:D) ∣ (s-P.coeff 1)^2 := by
    refine ⟨P.coeff 1*(P.coeff 1-s)-2*P.coeff 0,?_⟩
    linear_combination -e
  have two : Prime (2:D) := by simpa using (PadicInt.prime_p (p:=2))
  obtain ⟨z,hz⟩ := two.dvd_of_dvd_pow dvd
  have value : s=2*z+P.coeff 1 := sub_eq_iff_eq_add.mp hz
  rw [value] at e
  refine ⟨z,?_⟩
  rw [IsRoot,eval_eq_sum_range' (show P.natDegree<3 by omega)]
  simp only [sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,mul_one,c2,one_mul]
  apply mul_left_cancel₀ (by norm_num : (4:D)≠0)
  linear_combination -e

end Window.Roots
