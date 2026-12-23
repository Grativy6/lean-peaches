import Dichotomy
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/- A monic integer polynomial for the original counter, and a
   second-order remainder over the integers without division. -/
noncomputable section
namespace Window.Settling
open Window.K Window.Warning Polynomial

def falling : ℕ → ℤ[X]
  | 0 => 1
  | k+1 => (X-C (k:ℤ))*falling k

def cleared : ℕ → ℤ[X]
  | 0 => 1
  | k+1 => C ((k:ℤ)+1)*cleared k + falling (k+1)

theorem falling_degree (k : ℕ) : (falling k).Monic ∧ (falling k).natDegree=k := by
  induction k with
  | zero => simp [falling]
  | succ k ih =>
    rw [falling]
    refine ⟨(monic_X_sub_C _).mul ih.1,?_⟩
    rw [natDegree_mul (monic_X_sub_C _).ne_zero ih.1.ne_zero,natDegree_X_sub_C,ih.2,add_comm]

theorem cleared_degree (k : ℕ) : (cleared k).Monic ∧ (cleared k).natDegree=k := by
  induction k with
  | zero => simp [cleared]
  | succ k ih =>
    rw [cleared]
    obtain ⟨mon,deg⟩ := falling_degree (k+1)
    have lt : (C ((k:ℤ)+1)*cleared k).natDegree < (falling (k+1)).natDegree :=
      (natDegree_C_mul_le _ _).trans_lt (by rw [ih.2,deg];omega)
    exact ⟨mon.add_of_right (degree_lt_degree lt),
      (natDegree_add_eq_right_of_natDegree_lt lt).trans deg⟩

theorem falling_at (n k : ℕ) :
    (falling k).eval (n:ℤ) = (k.factorial:ℤ)*K.choose n k := by
  induction k with
  | zero => simp [falling,K.choose]
  | succ k ih =>
    have eq := congrArg (fun x : ℕ => (x:ℤ)) (adjacent n k)
    push_cast at eq
    rw [falling,eval_mul,eval_sub,eval_X,eval_C,ih,Nat.factorial_succ]
    push_cast
    linear_combination -(k.factorial:ℤ)*eq

theorem cleared_at (n k : ℕ) :
    (cleared k).eval (n:ℤ) = (k.factorial:ℤ)*ways n k := by
  induction k with
  | zero => simp [cleared,zero_limit]
  | succ k ih =>
    rw [cleared,eval_add,eval_mul,eval_C,ih,falling_at,Nat.factorial_succ,increment]
    push_cast
    ring

theorem remainder (f : ℤ[X]) (r s : ℤ) :
    (s-r)^2 ∣ f.eval s - f.eval r - (s-r)*f.derivative.eval r := by
  let g := taylor r f - C (f.eval r) - C (f.derivative.eval r)*X
  have d : X^2 ∣ g := by
    rw [X_pow_dvd_iff]
    intro j lt
    rcases (by omega : j=0 ∨ j=1) with rfl|rfl <;>
      simp only [g,coeff_sub,coeff_C_mul,coeff_C,coeff_X,taylor_coeff_zero,taylor_coeff_one] <;> norm_num
  obtain ⟨h,eh⟩ := d
  have e := congrArg (eval (s-r)) eh
  dsimp only [g] at e
  rw [eval_sub,eval_sub,taylor_eval,sub_add_cancel,eval_C,eval_mul,eval_C,eval_X,
    eval_mul,eval_pow,eval_X,mul_comm _ (s-r)] at e
  exact ⟨_,e⟩

end Window.Settling
