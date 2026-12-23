import Arrival
import Mathlib.RingTheory.Polynomial.Resultant.Basic

noncomputable section
namespace Window.Roots
open Polynomial

variable {R : Type} [CommRing R] [IsDomain R] [CharZero R]

theorem signed_resultant {P : R[X]} (m : P.Monic) (d : 0<P.natDegree) :
    P.resultant P.derivative P.natDegree P.derivative.natDegree =
      (-1)^P.natDegree.choose 2 * P.discr := by
  rw [natDegree_derivative,resultant_deriv (natDegree_pos_iff_degree_pos.mp d),
      m.leadingCoeff,mul_one,Nat.choose_two_right]

omit [IsDomain R] [CharZero R] in
theorem left_value {Q : R[X]} (a : R) :
    (X-C a).resultant (derivative ((X-C a)*Q)) 1 (derivative ((X-C a)*Q)).natDegree =
      Q.eval a := by
  rw [resultant_X_sub_C_left _ _ _ le_rfl,derivative_mul,derivative_X_sub_C,one_mul,
      eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero]

theorem right_value {Q : R[X]} (a : R) (m : Q.Monic) (pos : 0<Q.natDegree) :
    Q.resultant (derivative ((X-C a)*Q)) Q.natDegree (derivative ((X-C a)*Q)).natDegree =
      (-1)^Q.natDegree * Q.eval a * (Q.resultant Q.derivative) := by
  have eq : (derivative ((X-C a)*Q)).natDegree = (X-C a).natDegree+Q.derivative.natDegree := by
    rw [natDegree_derivative,(monic_X_sub_C a).natDegree_mul m,natDegree_X_sub_C,
        natDegree_derivative]
    omega
  rw [eq,derivative_mul,derivative_X_sub_C,one_mul]
  have e := resultant_add_mul_right Q ((X-C a)*Q.derivative) 1 Q.natDegree
    ((X-C a).natDegree+Q.derivative.natDegree) (by
      rw [natDegree_one,natDegree_X_sub_C,natDegree_derivative];omega) le_rfl
  rw [mul_one,add_comm _ Q] at e
  rw [e,resultant_mul_right _ _ _ _ le_rfl, natDegree_X_sub_C,resultant_X_sub_C_right _ _ _ le_rfl]

-- The sign of the resultant disappears exactly once for each peeled pair.
theorem push_root {Q : R[X]} (a : R) (m : Q.Monic) (pos : 0<Q.natDegree) :
    ((X-C a)*Q).discr=(Q.eval a)^2*Q.discr := by
  have mon := (monic_X_sub_C a).mul m
  have big : 0 < ((X-C a)*Q).natDegree := by
    rw [(monic_X_sub_C a).natDegree_mul m,natDegree_X_sub_C]
    omega
  have e := signed_resultant mon big
  rw [(monic_X_sub_C a).natDegree_mul m,resultant_mul_left _ _ _ _ le_rfl,
      natDegree_X_sub_C,left_value,right_value _ m pos,signed_resultant m pos,
      Nat.add_comm 1,Nat.choose_succ_succ _ 1,Nat.choose_one_right,pow_add] at e
  apply mul_left_cancel₀
    (show (-1:R)^Q.natDegree * (-1)^Q.natDegree.choose 2 ≠ 0 by simp)
  rw [←e]
  ring

theorem map_discr {P : ℤ[X]} (m : P.Monic) (d : 0<P.natDegree) :
    (P.map (Int.castRingHom R)).discr=(P.discr:R) := by
  let f := Int.castRingHom R
  have deg := m.natDegree_map f
  have e := signed_resultant (m.map f) (by rwa [deg])
  rw [derivative_map,deg,natDegree_map_eq_of_injective (f:=f) Int.cast_injective,
      resultant_map_map,signed_resultant m d,map_mul,map_pow,map_neg,map_one] at e
  exact (mul_left_cancel₀ (by simp : (-1:R)^P.natDegree.choose 2≠0) e.symm)

end Window.Roots
