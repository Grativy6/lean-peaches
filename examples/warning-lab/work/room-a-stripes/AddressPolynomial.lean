import AddressDigits
import MirrorKernel

noncomputable section
namespace Stripes.Address
open Polynomial Finset Density Center Seeds

variable {k a j d : ℕ}

def falling : ℕ → ℤ[X]
  | 0 => 1
  | i+1 => base i

def factor (a j : ℕ) : ℤ :=
  (-2:ℤ)^j * (a-j-1).factorial * (a.choose j:ℤ)

/-- A polynomial in the allowance, with the address fixed.
    The factorial clears both divisions at once. -/
def poly (a : ℕ) : ℤ[X] := ∑ j ∈ range a, C (factor a j)*falling j

theorem falling_at (k j : ℕ) :
    (falling j).eval (k:ℤ)=(k.choose j:ℤ)*j.factorial := by
  cases j with
  | zero => simp [falling]
  | succ i => exact Mirror.base_eval k i

theorem factor_value (lt : j < a) :
    (factor a j:ℚ) * j.factorial * ((a:ℚ)-j) = a.factorial * (-2:ℚ)^j := by
  have eq : a.choose j * j.factorial * ((a-j)*(a-j-1).factorial)=a.factorial := by
    have fact (n : ℕ) (nz : 0 < n) : n*(n-1).factorial=n.factorial := by
      cases n with
      | zero => omega
      | succ n => exact (Nat.factorial_succ n).symm
    rw [fact _ (by omega)]
    exact Nat.choose_mul_factorial_mul_factorial lt.le
  have cast := congrArg (Nat.cast : ℕ → ℚ) eq
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub lt.le] at cast
  rw [factor]
  push_cast
  rw [← cast]
  ring

theorem eval_term (k : ℕ) (lt : j < a) :
    (((C (factor a j)*falling j).eval (k:ℤ):ℤ):ℚ) =
      (a.factorial:ℚ)*((w k j:ℚ)/((a:ℚ)-j)) := by
  rw [eval_mul,eval_C,falling_at,← mul_div_assoc]
  apply (eq_div_iff (sub_ne_zero.mpr (by exact_mod_cast lt.ne' : (a:ℚ)≠j))).mpr
  rw [Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,w]
  push_cast
  linear_combination (k.choose j:ℚ)*factor_value lt

theorem eval_poly (k a : ℕ) :
    (((poly a).eval (k:ℤ):ℤ):ℚ)=(a.factorial:ℚ)*earlyMoment a k := by
  rw [poly,eval_finsetSum,Int.cast_sum,earlyMoment,mul_sum]
  exact sum_congr rfl (fun j h => eval_term k (mem_range.mp h))

theorem factor_paid (lt : j < a) : (2:ℤ)^floorCost a ∣ factor a j := by
  apply dvd_mul_of_dvd_left
  exact dvd_trans (pow_dvd_pow (2:ℤ) (cost_le lt))
    ((OrderTwo.signed_pow j).mul (factorial_order (a-j-1))).lower

theorem poly_paid (a : ℕ) : C ((2:ℤ)^floorCost a) ∣ poly a :=
  dvd_sum fun _ h => dvd_mul_of_dvd_left (_root_.map_dvd C (factor_paid (mem_range.mp h))) _

theorem zero_value (pos : 0 < a) : (poly a).eval 0 = ((a-1).factorial:ℤ) := by
  rw [poly,eval_finsetSum,sum_eq_single_of_mem 0 (mem_range.mpr pos)]
  · simp [falling,factor]
  intro i _ ne
  have q := falling_at 0 i
  rw [Nat.choose_eq_zero_of_lt (by omega : 0 < i)] at q
  simp only [Nat.cast_zero,zero_mul] at q
  rw [eval_mul,q,mul_zero]

theorem one_value (pos : 2 ≤ a) :
    (poly a).eval 1= -((a:ℤ)+1)*((a-2).factorial:ℤ) := by
  have vanish (j : ℕ) (big : 1 < j) : (C (factor a j)*falling j).eval 1=0 := by
    have q := falling_at 1 j
    rw [Nat.choose_eq_zero_of_lt big] at q
    simp only [Nat.cast_one,Nat.cast_zero,zero_mul] at q
    rw [eval_mul,q,mul_zero]
  have small := sum_subset (range_mono pos)
    (f:=fun j => (C (factor a j)*falling j).eval 1)
    (fun i _ out => vanish i (by rw [mem_range] at out;omega))
  rw [poly,eval_finsetSum,← small]
  have fact : (a-1).factorial=(a-1)*(a-2).factorial := by
    have eq := Nat.factorial_succ (a-2)
    rwa [show a-2+1=a-1 by omega] at eq
  simp [sum_range_succ,falling,base,factor,show a-1-1=a-2 by omega,fact,
    Nat.cast_sub (by omega : 1 ≤ a)]
  ring

end Stripes.Address
