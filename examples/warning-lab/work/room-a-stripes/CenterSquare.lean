import RegularValue
import Mathlib.NumberTheory.Padics.PadicVal.Basic

noncomputable section
namespace Stripes.Center
open Finset Polynomial Window.K

variable {a k n z : ℕ}

/-- The regular moment at an integer address. Exclude its own index. -/
def moment (a k n : ℕ) : ℚ :=
  ∑ j ∈ (range (k+1)).erase a, (w k j:ℚ)/((a:ℚ)-j)^n

def mixed (a k z : ℕ) : ℚ :=
  ∑ j ∈ (range (k+1)).erase a, (w k j:ℚ)/(((a:ℚ)-j)^2*((z:ℚ)-j))

theorem square_term (w x y : ℚ) (hx : x ≠ 0) (hy : y ≠ 0) :
    w/y = w/x-(y-x)*(w/x^2)+(y-x)^2*(w/(x^2*y)) := by
  field_simp
  ring

theorem shift (lo : a ≤ k) (high : k < z) :
    moment z k 1 = (w k a:ℚ)/((z:ℚ)-a)+moment a k 1 -
      ((z:ℚ)-a)*moment a k 2+((z:ℚ)-a)^2*mixed a k z := by
  have mem : a ∈ range (k+1) := mem_range_succ_iff.mpr lo
  have absent : z ∉ range (k+1) := by simp [high]
  unfold moment mixed
  rw [erase_eq_of_notMem absent,← sum_erase_add _ _ mem,add_comm,pow_one,
      mul_sum,mul_sum,add_sub_assoc,add_assoc,add_right_inj,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  obtain ⟨ne,s⟩ := mem_erase.mp hi
  have lt : i < z := (mem_range_succ_iff.mp s).trans_lt high
  have hx : (a:ℚ)-i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ne.symm)
  have hy : (z:ℚ)-i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast lt.ne')
  simpa only [pow_one,sub_sub_sub_cancel_right] using square_term (w k i) _ _ hx hy

theorem scaled (k n z : ℕ) (above : n < z) :
    (∑ j ∈ range (n+1), (w k j:ℚ)/((z:ℚ)-j))*(((base n).eval (z:ℤ):ℤ):ℚ)
      = (((segment k n).eval (z:ℤ):ℤ):ℚ) := by
  induction n with
  | zero =>
    have nz : (z:ℚ)≠0 := by positivity
    simp [base,segment,w,nz]
  | succ i ih =>
    have nz : (z:ℚ)-((i:ℚ)+1)≠0 := sub_ne_zero.mpr (by exact_mod_cast above.ne')
    rw [sum_range_succ,base,segment,eval_add,eval_mul,eval_mul,eval_mul,eval_sub,eval_X,eval_C,eval_C]
    push_cast
    rw [add_mul,← mul_assoc,← mul_assoc,div_mul_cancel₀ _ nz,mul_right_comm,ih (by omega)]
    ring

theorem ordinary (hi : k < z) :
    moment z k 1 * ((z:ℚ)*((z-1).choose k:ℚ)) = (-1:ℚ)^k*ways z k := by
  have eq := scaled k k z hi
  have dv := Lift.base_value z k hi
  rw [dv,Lift.segment_value] at eq
  push_cast at eq
  apply mul_left_cancel₀ (show (k.factorial:ℚ) ≠ 0 by simp [Nat.factorial_ne_zero])
  unfold moment
  have top : z ∉ range (k+1) := by simp [hi]
  simp only [erase_eq_of_notMem top,pow_one]
  linear_combination eq

theorem at_center (k : ℕ) :
    moment (2*k+1) k 1 * (((2*k+1:ℕ):ℚ)*((2*k).choose k:ℚ)) = (4:ℚ)^k*(-1)^k := by
  have h := complementary k k
  rw [← two_mul,← two_mul,pow_succ'] at h
  have sum := Nat.eq_of_mul_eq_mul_left (by decide : 0<2) h
  have eq := ordinary (by omega : k < 2*k+1)
  rw [Nat.add_sub_cancel,sum,Nat.cast_pow,Nat.cast_ofNat,pow_mul] at eq
  rw [eq,mul_comm]
  norm_num

end Stripes.Center
