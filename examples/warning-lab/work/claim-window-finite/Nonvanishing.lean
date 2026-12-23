import Wronskian
noncomputable section
namespace Window.FiniteHits
open Polynomial Window.Settling

theorem wr_degree (A B : ℤ[X]) : (wr A B).natDegree ≤ A.natDegree+B.natDegree := by
  apply (natDegree_sub_le _ _).trans
  apply max_le <;> apply natDegree_mul_le.trans <;> rw [natDegree_derivative] <;> omega

theorem wr_global {k m : ℕ} {z : D} {A B : ℤ[X]} (h : Accumulates k z)
    (hk : 0<k) (pos : 0<m) (diag : Diagonal (cleared k) m A B) :
    cleared k ^ (m-1) ∣ wr A B := by
  apply strip_point h hk
  have flat := diagonal_vanish h hk diag
  rw [wr_point,←wr_translate _ _ z]
  apply wr_flat
  rwa [Nat.sub_add_cancel pos]

-- Zeros at the integer x cost additional degree, because F(x) ≠ 0.
theorem degree_bill {F W : ℤ[X]} (x : ℤ) (m s : ℕ) (nonzero : W ≠ 0)
    (outside : F.eval x ≠ 0) (main : F^m ∣ W) (localOrder : X^s ∣ taylor x W) :
    F.natDegree*m + s ≤ W.natDegree := by
  obtain ⟨Q,e⟩ := main
  have nz : F^m ≠ 0 := fun h => nonzero (by rw [e,h,zero_mul])
  have ne : Q ≠ 0 := fun h => nonzero (by rw [e,h,mul_zero])
  have no : ¬X ∣ taylor x (F^m) := by
    rw [X_dvd_iff,taylor_coeff_zero,eval_pow]
    exact pow_ne_zero _ outside
  rw [e,taylor_mul] at localOrder
  have eq := prime_X.pow_dvd_of_dvd_mul_left s no localOrder
  have le := natDegree_le_of_dvd eq (by rw [Ne,taylor_eq_zero];exact ne)
  rw [natDegree_X_pow,natDegree_taylor] at le
  rw [e,natDegree_mul nz ne,natDegree_pow,Nat.mul_comm m]
  omega

theorem wr_bound {A B : ℤ[X]} (x y : ℤ) (s : ℕ)
    (h : ∀ j ≤ s, (hasseDeriv j (A+C y*B)).eval x = 0) :
    X^s ∣ taylor x (wr A B) := by
  rw [←wr_translate A B y,wr_at]
  apply wr_flat
  rw [X_pow_dvd_iff]
  intro i hi
  rw [taylor_coeff]
  exact h _ (by omega)

theorem nonvanishing {k m d s : ℕ} {z : D} {A B : ℤ[X]}
    (h : Accumulates k z) (hk : 2≤k) (pos : 0<m)
    (diag : Diagonal (cleared k) m A B) (nonzero : A≠0 ∨ B≠0)
    (adeg : A.natDegree ≤ d) (bdeg : B.natDegree ≤ d)
    (short : d<k*m) (room : 2*d < k*(m-1)+s)
    (x y : ℤ) (out : (cleared k).eval x ≠ 0) :
    ∃ j ≤ s, (hasseDeriv j (A+C y*B)).eval x ≠ 0 := by
  by_contra! fail
  have w := wr_nonzero h hk diag nonzero (adeg.trans_lt short) (bdeg.trans_lt short)
  have deg := degree_bill x (m-1) s w out (wr_global h (by omega) pos diag)
    (wr_bound x y s fail)
  rw [(cleared_degree k).2] at deg
  have u := wr_degree A B
  omega

end Window.FiniteHits
