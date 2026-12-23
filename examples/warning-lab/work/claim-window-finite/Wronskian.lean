import TaylorPoint
noncomputable section
namespace Window.FiniteHits
open Polynomial Window.Settling

def wr {R : Type} [CommRing R] (P Q : R[X]) :=
  P.derivative * Q - P * Q.derivative

theorem wr_translate {R : Type} [CommRing R] (P Q : R[X]) (c : R) :
    wr (P+C c*Q) Q = wr P Q := by
  rw [wr,wr,derivative_add,derivative_C_mul]
  ring

theorem wr_at {R : Type} [CommRing R] (P Q : R[X]) (x : R) :
    taylor x (wr P Q) = wr (taylor x P) (taylor x Q) := by
  rw [wr,wr,map_sub,taylor_mul,taylor_mul,taylor_derivative,taylor_derivative]

theorem wr_point (P Q : ℤ[X]) (z : D) :
    atPoint z (wr P Q) = wr (atPoint z P) (atPoint z Q) := by
  rw [wr,wr,at_sub,at_mul,at_mul,at_derivative,at_derivative]

theorem wr_flat {R : Type} [CommRing R] (P Q : R[X]) (m : ℕ) (flat : X^(m+1) ∣ P) :
    X^m ∣ wr P Q := by
  obtain ⟨u,e⟩ := flat
  have d : X^m ∣ P := by rw [e,pow_succ];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have a : X^m ∣ P.derivative := by
    rw [e,derivative_mul,derivative_X_pow,Nat.add_sub_cancel,pow_succ]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  exact dvd_sub (dvd_mul_of_dvd_left a _) (dvd_mul_of_dvd_left d _)

theorem wr_degrees {P Q : ℤ[X]} (p : P≠0) (q : Q≠0) (w : wr P Q=0) :
    P.natDegree=Q.natDegree := by
  have eq := congrArg leadingCoeff (sub_eq_zero.mp w)
  rw [leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_derivative,leadingCoeff_derivative,
    ←mul_assoc,mul_right_comm] at eq
  have h := mul_left_cancel₀
    (mul_ne_zero (leadingCoeff_ne_zero.mpr p) (leadingCoeff_ne_zero.mpr q)) eq
  exact_mod_cast h

theorem proportional {P Q : ℤ[X]} (q : Q≠0) (w : wr P Q=0) :
    C Q.leadingCoeff * P = C P.leadingCoeff * Q := by
  by_cases p : P=0
  · simp [p]
  let R := C Q.leadingCoeff * P - C P.leadingCoeff * Q
  have e : wr R Q=0 := by
    rw [wr] at w
    unfold R
    rw [wr,derivative_sub,derivative_C_mul,derivative_C_mul]
    linear_combination C Q.leadingCoeff*w
  apply sub_eq_zero.mp
  change R=0
  by_contra ne
  have h := leadingCoeff_ne_zero.mpr ne
  apply h
  rw [leadingCoeff,wr_degrees ne q e]
  unfold R
  rw [coeff_sub,coeff_C_mul,coeff_C_mul,coeff_natDegree,
      ←wr_degrees p q w,coeff_natDegree,mul_comm,sub_self]

def Diagonal (F : ℤ[X]) (m : ℕ) (A B : ℤ[X]) : Prop :=
  ∀ j < m, F ∣ hasseDeriv j A + X * hasseDeriv j B

theorem diagonal_vanish {k m : ℕ} {z : D} {A B : ℤ[X]} (h : Accumulates k z)
    (hk : 0<k) (diag : Diagonal (cleared k) m A B) :
    X^m ∣ atPoint z A + C z * atPoint z B := by
  rw [X_pow_dvd_iff]
  intro i lt
  rw [coeff_add,coeff_C_mul,at_coeff,at_coeff]
  obtain ⟨u,eq⟩ := diag i lt
  have a := congrArg (aeval z) eq
  rwa [map_add,map_mul,aeval_X,map_mul,anchor h hk,zero_mul] at a

theorem wr_nonzero {k m : ℕ} {z : D} {A B : ℤ[X]} (h : Accumulates k z)
    (hk : 2≤k) (diag : Diagonal (cleared k) m A B) (nonzero : A≠0 ∨ B≠0)
    (lo : A.natDegree < k*m) (hi : B.natDegree < k*m) : wr A B ≠ 0 := by
  have pos : 0<k := by omega
  have flat := diagonal_vanish h pos diag
  intro w
  by_cases q : B = 0
  · subst B
    have a := nonzero.resolve_right (not_not.mpr rfl)
    have f : X^m ∣ atPoint z A := by simpa [atPoint] using flat
    exact lo.not_ge (full_degree h pos f a)
  have e := congrArg (atPoint z) (proportional q w)
  rw [at_mul,at_mul,at_const,at_const] at e
  have b := dvd_mul_of_dvd_right flat (C (B.leadingCoeff:D))
  have r : C (B.leadingCoeff:D) * (atPoint z A+C z * atPoint z B) =
      C ((A.leadingCoeff:D)+z*(B.leadingCoeff:D))*atPoint z B := by
    rw [mul_add,e,map_add,map_mul]
    ring
  rw [r] at b
  have no : ¬ X ∣ C ((A.leadingCoeff:D)+z*(B.leadingCoeff:D)) := by
    rw [X_dvd_iff,coeff_C_zero]
    exact not_linear h hk _ _ (leadingCoeff_ne_zero.mpr q)
  exact hi.not_ge (full_degree h pos (prime_X.pow_dvd_of_dvd_mul_left _ no b) q)

end Window.FiniteHits
