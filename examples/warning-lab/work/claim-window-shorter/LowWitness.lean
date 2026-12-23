import ProductLimit
noncomputable section
namespace Window.Shorter
open Polynomial Window.Slots Window.FiniteHits Finset

-- Strip all powers of X before looking at the constant coefficient.
theorem bottom (P : ℤ[X]) (ne : P≠0) :
    ∃ (j : ℕ) (Q : ℤ[X]), P=Q*X^j ∧ Q.eval 0≠0 := by
  have some_coeff : ∃ j, P.coeff j≠0 := by
    by_contra! h
    exact ne (by ext i;rw [h,coeff_zero])
  let j := Nat.find some_coeff
  have low : X^j ∣ P := X_pow_dvd_iff.mpr fun _ small =>
    not_ne_iff.mp (Nat.find_min some_coeff small)
  obtain ⟨Q,e⟩ := low
  rw [mul_comm] at e
  refine ⟨j,Q,e,?_⟩
  have t : P.coeff (0+j)≠0 := by rw [Nat.zero_add];exact Nat.find_spec some_coeff
  rwa [e,coeff_mul_X_pow,coeff_zero_eq_eval_zero] at t

theorem order_cost {P : ℤ[X]} {x t : ℕ} (ne : P≠0)
    (root : X^t ∣ taylor (x:ℤ) P) :
    ∃ j, x^t ≤ (P.coeff j).natAbs := by
  rw [taylor_apply,←X_sub_C_pow_dvd_iff] at root
  obtain ⟨R,e⟩ := root
  have nz : R≠0 := fun z => ne (by rw [e,z,mul_zero])
  obtain ⟨j,Q,eq,h⟩ := bottom R nz
  refine ⟨0+j,?_⟩
  rw [e,eq,←mul_assoc,coeff_mul_X_pow,coeff_zero_eq_eval_zero,eval_mul,eval_pow,eval_sub,
    eval_X,eval_C,zero_sub,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_neg,Int.natAbs_natCast]
  exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr h)

-- Unlike the earlier estimate, this works for any positive number of
-- Taylor coefficients. The second row y may have any size.
theorem survives {A B : ℤ[X]} {d H x t : ℕ} (y : ℕ)
    (p : Box A d (2^H)) (q : Box B d (2^H))
    (ne : wr A B ≠ 0) (px : 0<x) (high : 2*H+2*d+2 < t*x.log2) :
    ∃ j≤t, (hasseDeriv j (A+C (y:ℤ)*B)).eval (x:ℤ)≠0 := by
  by_contra! h
  obtain ⟨j,r⟩ := order_cost ne (wr_bound x y t h)
  have u := (Nat.pow_le_pow_left (Nat.log2_self_le px.ne') t).trans
    (r.trans (wr_limit p q j))
  rw [←pow_mul,Nat.mul_comm x.log2] at u
  exact (Nat.pow_lt_pow_right (by decide : 1<2) high).not_ge u

end Window.Shorter
