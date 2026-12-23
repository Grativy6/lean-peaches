import Minimal
noncomputable section
namespace Window.FiniteHits
open Polynomial Window.Settling

def atPoint (z : D) (P : ℤ[X]) := taylor z (P.map (Int.castRingHom D))

theorem at_mul (z : D) (P Q : ℤ[X]) :
    atPoint z (P*Q) = atPoint z P * atPoint z Q := by
  rw [atPoint,Polynomial.map_mul,taylor_mul];rfl

theorem at_sub (z : D) (P Q : ℤ[X]) :
    atPoint z (P-Q) = atPoint z P - atPoint z Q := by
  rw [atPoint,Polynomial.map_sub,map_sub];rfl

theorem at_const (z : D) (c : ℤ) : atPoint z (C c) = C (c:D) := by
  rw [atPoint,Polynomial.map_C,taylor_C];rfl

theorem at_derivative (z : D) (P : ℤ[X]) :
    atPoint z P.derivative = (atPoint z P).derivative := by
  unfold atPoint
  rw [←derivative_map,taylor_derivative]

theorem at_coeff (z : D) (P : ℤ[X]) (i : ℕ) :
    (atPoint z P).coeff i = aeval z (hasseDeriv i P) := by
  rw [atPoint,taylor_coeff,hasseDeriv_map,eval_map,aeval_def];rfl

theorem at_zero (z : D) (P : ℤ[X]) : (atPoint z P).coeff 0 = aeval z P := by
  rw [at_coeff,hasseDeriv_zero']

theorem at_one (z : D) (P : ℤ[X]) : (atPoint z P).coeff 1 = aeval z P.derivative := by
  rw [at_coeff,hasseDeriv_one']

theorem anchor {k : ℕ} {z : D} (h : Accumulates k z) (hk : 0<k) :
    aeval z (cleared k)=0 :=
  common h _ (dvd_refl _) (by rw [(cleared_degree k).2];exact hk)

theorem vanish_dvd {k : ℕ} {z : D} (h : Accumulates k z) (hk : 0<k)
    {P : ℤ[X]} (root : aeval z P=0) : cleared k ∣ P := by
  have integral : IsIntegral ℤ z := ⟨_,(cleared_degree k).1,anchor h hk⟩
  rw [minimal h hk]
  exact minpoly.isIntegrallyClosed_dvd integral root

theorem strip_point {k : ℕ} {z : D} (h : Accumulates k z) (hk : 0<k)
    {P : ℤ[X]} {m : ℕ} (flat : X^m ∣ atPoint z P) :
    cleared k ^ m ∣ P := by
  have root : X ∣ atPoint z (cleared k) := X_dvd_iff.mpr (by rw [at_zero,anchor h hk])
  obtain ⟨u,e⟩ := root
  have unit0 : ¬X ∣ u := by
    intro bad
    apply simple h hk
    rw [←at_one,e,coeff_X_mul u 0]
    exact X_dvd_iff.mp bad
  induction m generalizing P with
  | zero => simp
  | succ m ih =>
    have zero : aeval z P=0 := by
      rw [←at_zero]
      exact (X_pow_dvd_iff.mp flat) 0 (by omega)
    obtain ⟨q,eq⟩ := vanish_dvd h hk zero
    rw [eq,at_mul,e,pow_succ',mul_assoc,mul_dvd_mul_iff_left X_ne_zero] at flat
    rw [eq,pow_succ']
    exact mul_dvd_mul_left _ (ih (prime_X.pow_dvd_of_dvd_mul_left m unit0 flat))

theorem full_degree {k : ℕ} {z : D} (h : Accumulates k z) (hk : 0<k)
    {P : ℤ[X]} {m : ℕ} (flat : X^m ∣ atPoint z P) (ne : P ≠ 0) :
    k*m ≤ P.natDegree := by
  have u := natDegree_le_of_dvd (strip_point h hk flat) ne
  rwa [natDegree_pow,(cleared_degree k).2,mul_comm] at u

theorem not_linear {k : ℕ} {z : D} (h : Accumulates k z) (hk : 2≤k)
    (a b : ℤ) (nonzero : b≠0) : (a:D)+z*b≠0 := by
  let p := C a + X*C b
  intro eq
  have root : aeval z p = 0 := by
    rw [show p=C a + X*C b from rfl,map_add,map_mul,aeval_X,aeval_C,aeval_C]
    exact eq
  have deg : p.natDegree=1 := by
    have u : (X*C b).natDegree=1 := by
      rw [natDegree_mul X_ne_zero (C_ne_zero.mpr nonzero),natDegree_X,natDegree_C]
    exact (natDegree_add_eq_right_of_natDegree_lt (by rw [natDegree_C,u];decide)).trans u
  have le := natDegree_le_of_dvd (vanish_dvd h (by omega) root) (by
    intro e
    rw [e,natDegree_zero] at deg
    contradiction)
  rw [(cleared_degree k).2,deg] at le
  omega

end Window.FiniteHits
