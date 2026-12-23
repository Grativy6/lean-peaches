import FixedOrders
import StripeInterpolation
import Cleared

namespace Stripes.Lift
open Finset Polynomial Window.Settling

theorem base_at_A (r n : ℕ) :
    ∏ i ∈ range (n+1), ((A r:ℤ)-i) = (base n).eval (A r:ℤ) := by
  induction n with
  | zero => simp [base]
  | succ n ih =>
    rw [prod_range_succ,ih,base,eval_mul,eval_sub,eval_X,eval_C,mul_comm,Nat.cast_succ]

theorem regular_range (r k n : ℕ) :
    regular r (range (n+1)) k = (segment k n).eval (A r:ℤ) := by
  induction n with
  | zero => simp [regular,w,den,segment]
  | succ n ih =>
    rw [regular,range_add_one,sum_insert (notMem_range_self),
        segment,eval_add,eval_mul,eval_sub,eval_X,eval_C,eval_mul,eval_C,← ih,add_comm]
    have last : den r (insert (n+1) (range (n+1))) (n+1) = (base n).eval (A r:ℤ) := by
      rw [den,erase_insert notMem_range_self,base_at_A]
    rw [last]
    congr 1
    rw [regular,Finset.mul_sum]
    apply sum_congr rfl
    intro i hi
    have less := mem_range.mp hi
    have omitLast : n+1 ∉ (range (n+1)).erase i := by simp
    rw [den,erase_insert_of_ne (by omega : n+1 ≠ i),prod_insert omitLast,Nat.cast_succ,den]
    ring

/-- An exact cross product, including arbitrary zero-weight terms above k. -/
theorem regular_product {s : Finset ℕ} {k : ℕ} (r : ℕ) (all : range (k+1) ⊆ s) :
    regular r s k * (base k).eval (A r:ℤ) =
    (segment k k).eval (A r:ℤ) * ∏ i ∈ s, ((A r:ℤ)-i) := by
  rw [← base_at_A,← regular_range,regular,regular,sum_mul,sum_mul]
  symm
  apply Eq.trans _ (sum_subset all ?_)
  · apply sum_congr rfl
    intro i hi
    rw [← mul_prod_erase _ (fun j : ℕ => (A r:ℤ)-j) (all hi),
        ← mul_prod_erase _ (fun j : ℕ => (A r:ℤ)-j) hi]
    unfold den
    ring
  · intro i _ miss
    have lt := Nat.lt_of_not_ge (mt mem_range_succ_iff.mpr miss)
    simp [w,Nat.choose_eq_zero_of_lt lt]

theorem base_value (a k : ℕ) (lt : k < a) :
    (base k).eval (a:ℤ) = (k.factorial:ℤ)*(a * ((a-1).choose k:ℤ)) := by
  apply mul_right_cancel₀ (show ((a-(k+1)).factorial:ℤ) ≠ 0 by simp [Nat.factorial_ne_zero])
  rw [base_later k a lt]
  have eq := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ a-1)
  have eq2 := congrArg (fun n : ℕ => (a:ℤ)*(n:ℤ)) eq
  rw [show a-1-k=a-(k+1) by omega] at eq2
  push_cast at eq2
  have fact : (a:ℤ)*((a-1).factorial:ℤ) = (a.factorial:ℤ) := by
    exact_mod_cast Nat.mul_factorial_pred (by omega : a ≠ 0)
  rw [fact] at eq2
  rw [← eq2]
  ring

theorem segment_value (a k : ℕ) : (segment k k).eval (a:ℤ) =
    (-1:ℤ)^k * ((k.factorial:ℤ) * Window.K.ways a k) := by
  have ev (i : ℕ) (le : i ≤ k) :
      (cleared k).eval (i:ℤ) = (k.factorial:ℤ) * 2^i := by
    rw [cleared_at,Window.K.saturated _ _ le]
    push_cast
    rfl
  rw [interpolate k (cleared k) (cleared_degree k).2.le ev,eval_mul,eval_C,cleared_at]

variable {r t B b : ℕ} {s : Finset ℕ}

theorem Setting.identity (C : Setting r t s) (all : range (B+1) ⊆ s) (lt : B < A r) :
    regular r s B * ((A r:ℤ)*((A r-1).choose B:ℤ)) =
      (-1:ℤ)^B * Window.K.ways (A r) B * ((2:ℤ)^L r * den r s (J r)) := by
  have h := regular_product r all
  rw [base_value _ _ lt,segment_value,base_product C.has] at h
  apply mul_left_cancel₀ (show (B.factorial:ℤ) ≠ 0 by simp [Nat.factorial_ne_zero])
  linear_combination h

/-- The denominator order is exactly L and cancels the L from
    the common product. This identifies the critical bit without fractions. -/
theorem Setting.value_order (C : Setting r t s) (all : range (B+1) ⊆ s)
    (small : b < J r) (bound : B < 2^L r) (rem : B % 2^(r+1) = J r+b)
    {z : ℕ} (cost : OrderTwo z (Window.K.ways (A r) B)) :
    OrderTwo (t+z) (regular r s B) := by
  have divisor := (pole_order r).mul (denominator_order small bound rem)
  have unit : OrderTwo 0 ((-1:ℤ)^B) :=
    OrderTwo.unit (fun h => absurd (Int.prime_two.dvd_of_dvd_pow h) (by decide))
  apply divisor.cancel
  rw [mul_comm,C.identity all (by unfold A;omega),
    show r+(L r-r)+(t+z)=0+z+(L r+t) by have := r_lt_L r;omega]
  exact (unit.mul cost).mul ((OrderTwo.pow _).mul C.order)

end Stripes.Lift
