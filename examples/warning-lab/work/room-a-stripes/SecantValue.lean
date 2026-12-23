import AddressPolynomial
import SlideSeed
import BeyondAllowance

/- Evaluate a finite interpolation polynomial on a rational line.
   A common J! clears weights, q^J clears the address. -/
noncomputable section
namespace Stripes.Slide
open Polynomial Finset Density

variable {j b k a J m t e : ℕ} {q r c : ℤ}

def scale (J j : ℕ) : ℤ := (-2:ℤ)^j*(J.factorial/j.factorial:ℕ)

theorem scale_eq (le : j ≤ J) :
    scale J j*(j.factorial:ℤ) = (-2:ℤ)^j*J.factorial := by
  rw [scale,mul_assoc,← Nat.cast_mul,Nat.div_mul_cancel (Nat.factorial_dvd_factorial le)]

theorem scale_cost (le : j ≤ J) : (2:ℤ)^vf J ∣ scale J j := by
  have price := (OrderTwo.signed_pow j).mul (factorial_order J)
  rw [← scale_eq le,mul_comm] at price
  have small : vf j ≤ j := by
    by_cases z : j=0
    · simp [vf,z]
    exact (Address.vf_small (by omega)).le
  exact (factorial_order j).cancel_lower (dvd_trans (pow_dvd_pow _ (by omega)) price.lower)

def job (J j b m : ℕ) :=
  C (scale J j)*(Address.falling j).comp (C (b:ℤ)+C ((2:ℤ)^m)*X)

theorem job_value (le : j ≤ J) (x : ℤ) (row : (b:ℤ)+2^m*x=k) :
    (job J j b m).eval x=(J.factorial:ℤ)*w k j := by
  rw [job,eval_mul,eval_C,eval_comp,eval_add,eval_C,eval_mul,eval_C,eval_X,row,
    Address.falling_at,w]
  linear_combination (k.choose j:ℤ)*scale_eq le

def product (s : Finset ℕ) (q c r : ℤ) :=
  ∏ i ∈ s, (C (c-q*i)+C r*X : ℤ[X])

def test (J b m : ℕ) (q c r : ℤ) :=
  ∑ j ∈ range (J+1), job J j b m * product ((range (J+1)).erase j) q c r

theorem product_at (s : Finset ℕ) (x : ℤ) (line : q*a=c+r*x) :
    (product s q c r).eval x=q^s.card*∏ i ∈ s, ((a:ℤ)-i) := by
  rw [product,eval_prod,← prod_const,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [eval_add,eval_C,eval_mul,eval_C,eval_X]
  linear_combination -line

theorem segment_sum (k J a : ℕ) :
    (segment k J).eval (a:ℤ) =
    ∑ j ∈ range (J+1), w k j * ∏ i ∈ (range (J+1)).erase j, ((a:ℤ)-i) := by
  have at0 (P : ℤ[X]) : (onDisk a 0 P).eval 0=P.eval (a:ℤ) := by
    simp [onDisk]
  rw [← at0,Moments.disk_sum,eval_finsetSum]
  apply sum_congr rfl
  intro j _
  simp only [Moments.term,eval_mul,eval_C,Moments.poles,eval_prod,at0,pole,eval_sub,
    eval_X,eval_C]

theorem test_at (x : ℤ) (row : (b:ℤ)+2^m*x=k) (line : q*a=c+r*x) :
    (test J b m q c r).eval x=(J.factorial:ℤ)*q^J*(segment k J).eval (a:ℤ) := by
  rw [test,eval_finsetSum,segment_sum,mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [eval_mul,job_value (mem_range_succ_iff.mp hj) x row,product_at _ x line,
    card_erase_of_mem hj,card_range,Nat.add_sub_cancel]
  ring

/-- Keep q in the expression, including when the extrapolated
    address c/q has no natural representative of the required size. -/
def initial (J b : ℕ) (q c : ℤ) :=
  ∑ j ∈ range (J+1), w b j * ∏ i ∈ (range (J+1)).erase j, (c-q*i)

theorem test_zero (J b m : ℕ) (q c r : ℤ) :
    (test J b m q c r).eval 0=J.factorial*initial J b q c := by
  rw [test,initial,eval_finsetSum,mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [eval_mul,job_value (k:=b) (mem_range_succ_iff.mp hj) 0 (by simp),product,eval_prod,
    mul_assoc]
  simp

end Stripes.Slide
