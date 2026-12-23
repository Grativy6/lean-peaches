import Wronskian
noncomputable section
namespace Window.FiniteHits
open Polynomial Finset

theorem hasse_C_mul (y : ℤ) (i : ℕ) (B : ℤ[X]) :
    hasseDeriv i (C y * B) = C y * hasseDeriv i B := by
  ext j
  rw [hasseDeriv_coeff,coeff_C_mul,coeff_C_mul,hasseDeriv_coeff]
  ring

theorem low_terms {F A B : ℤ[X]} {m : ℕ} (diag : Diagonal F m A B)
    (y : ℤ) (r j : ℕ) (lt : j+r<m) :
    F.eval y ∣ (taylor y (hasseDeriv r (A+C y*B))).coeff j := by
  have eq : hasseDeriv j (hasseDeriv r (A+C y*B)) =
      (j+r).choose j • hasseDeriv (j+r) (A+C y*B) := by
    rw [←LinearMap.smul_apply,←hasseDeriv_comp,LinearMap.comp_apply]
  rw [taylor_coeff,eq,eval_smul,nsmul_eq_mul]
  apply dvd_mul_of_dvd_right
  obtain ⟨U,e⟩ := diag (j+r) lt
  have h := congrArg (eval y) e
  rw [eval_add,eval_mul,eval_X,eval_mul] at h
  rw [map_add,hasse_C_mul,eval_add,eval_mul,eval_C,h]
  exact dvd_mul_right _ _

-- Terms below m-r cost F(y), all other terms cost (x-y)^(m-r).
theorem value_divides {F A B : ℤ[X]} {m : ℕ} (diag : Diagonal F m A B)
    (x y : ℤ) (r : ℕ) {D : ℤ} (small : D ∣ F.eval y)
    (large : D ∣ (x-y)^(m-r)) :
    D ∣ (hasseDeriv r (A+C y*B)).eval x := by
  rw [←taylor_eval_sub y, eval_eq_sum_range]
  apply Finset.dvd_sum
  intro j _
  by_cases lo : j+r<m
  · exact dvd_mul_of_dvd_left (dvd_trans small (low_terms diag y r j lo)) _
  · exact dvd_mul_of_dvd_right (dvd_trans large (pow_dvd_pow _ (by omega : m-r≤j))) _

theorem binary_divides {F A B : ℤ[X]} {m : ℕ} (diag : Diagonal F m A B)
    (x y : ℤ) (r b a : ℕ) (small : (2:ℤ)^b ∣ F.eval y)
    (close : (2:ℤ)^a ∣ y-x) (le : b ≤ a*(m-r)) :
    (2:ℤ)^b ∣ (hasseDeriv r (A+C y*B)).eval x := by
  apply value_divides diag x y r small
  have d := pow_dvd_pow_of_dvd (show (2:ℤ)^a ∣ x-y from
    by rw [←neg_sub];exact dvd_neg.mpr close) (m-r)
  rw [←pow_mul] at d
  exact dvd_trans (pow_dvd_pow _ le) d

end Window.FiniteHits
