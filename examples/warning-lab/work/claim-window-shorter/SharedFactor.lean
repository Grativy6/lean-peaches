import ProductLimit
import AlwaysSimple
noncomputable section
namespace Window.Shorter
open Polynomial Window.Slots Window.Settling Window.FiniteHits Finset

-- Room A's separability result excludes a common factor over the rationals.
-- It suffices for injectivity even though the integer ideal need not be the unit ideal.
theorem low_factor {k : ℕ} {R : ℤ[X]} (deg : R.natDegree < k)
    (dv : cleared k ∣ R*(cleared k).derivative) : R=0 := by
  let f := Int.castRingHom ℚ
  have inj : Function.Injective f := Int.cast_injective
  have cop : IsCoprime ((cleared k).map f) ((cleared k).derivative.map f) := by
    rw [←derivative_map]
    exact Stripes.Phase.rational_separable k
  have d := Polynomial.map_dvd f dv
  rw [Polynomial.map_mul] at d
  by_contra ne
  have a := natDegree_le_of_dvd (cop.dvd_of_dvd_mul_right d) ((Polynomial.map_ne_zero_iff inj).mpr ne)
  rw [natDegree_map_eq_of_injective inj,natDegree_map_eq_of_injective inj,
    (cleared_degree k).2] at a
  exact deg.not_ge a

abbrev Inputs (k L : ℕ) := Row (k-2) L × Row (k-1) L

def joined (k : ℕ) {L : ℕ} (u : Inputs k L) :=
  build u.1*cleared k+build u.2*(cleared k).derivative

theorem joined_inj {k L : ℕ} (hk : 0<k) :
    Function.Injective (joined k (L:=L)) := by
  intro u v e
  unfold joined at e
  have eq : (build v.1-build u.1)*cleared k =
      (build u.2-build v.2)*(cleared k).derivative := by linear_combination -e
  have bound := (natDegree_sub_le _ _).trans
    (max_le (build_box u.2).deg (build_box v.2).deg)
  have h : build u.2=build v.2 := sub_eq_zero.mp
    (low_factor (by omega : (build u.2-build v.2).natDegree < k)
      (by rw [←eq];exact dvd_mul_left _ _))
  rw [h] at e
  exact Prod.ext (build_inj (mul_right_cancel₀ (cleared_degree k).1.ne_zero (add_right_cancel e)))
    (build_inj h)

theorem joined_degree {k L : ℕ} (hk : 2≤k) (u : Inputs k L) :
    (joined k u).natDegree ≤ 2*k-2 := by
  apply (natDegree_add_le _ _).trans
  have h := (cleared_degree k).2
  apply max_le
  · exact natDegree_mul_le.trans ((Nat.add_le_add_left h.le _).trans
      (by have := (build_box u.1).deg;omega))
  · have a := natDegree_derivative (cleared k)
    exact natDegree_mul_le.trans (by have := (build_box u.2).deg;omega)

theorem joined_size {k L : ℕ} (u : Inputs k L) (i : ℕ) (lo : i≤2*k) :
    ((joined k u).coeff i).natAbs≤2^(L+samples k+k+2) := by
  have p := height k
  rw [(cleared_degree k).2] at p
  have d := derivative_box p
  rw [←sample_eq] at d
  rw [joined,coeff_add,show L+samples k+k+2=L+samples k+(k+1)+1 by omega,pow_succ,mul_two]
  apply (Int.natAbs_add_le _ _).trans
  have s : Box (cleared k) k (2^samples k) :=
    p.widen le_rfl (Nat.pow_le_pow_right (by decide) (by rw [sample_eq];omega))
  exact Nat.add_le_add (bounded_product (build_box u.1) s i lo)
    (bounded_product (build_box u.2) d i lo)

end Window.Shorter
