import FixedNumerator

noncomputable section
namespace Stripes.Fixed
open Center Finset Polynomial
open Moments (mul_scale)

variable {n j : ℕ} {a r h d : ℤ} {x y : ℚ} {p : ℚ[X]}

def geometric (y : ℚ) (n : ℕ) : ℚ[X] :=
  ∑ j ∈ range (n+1), C ((1/y)^j)*X^j

def pole (n : ℕ) (y : ℚ) (p : ℚ[X]) := p-p*geometric y n

theorem geometric_coeff (y : ℚ) (n j : ℕ) :
    (geometric y n).coeff j=if j ≤ n then (1/y)^j else 0 := by
  simp [geometric]

theorem pole_cost (base : Costs p a r) (price : Exact y d) (hi : d ≤ r) (n : ℕ) :
    Costs (pole n y p) a r := by
  have size : Costs (geometric y n) 0 r := by
    intro j
    rw [geometric_coeff]
    split
    · have := mul_le_mul_of_nonneg_left hi (Int.natCast_nonneg j)
      apply (power_exact (one_cost.div price) j).high.of_le
      rw [mul_sub,mul_zero]
      omega
    exact zero_high _
  exact base.sub (by simpa using base.mul size)

theorem main_coeff (ne : y≠0) (p : ℚ[X]) (n : ℕ) :
    y^n * (p*geometric y n).coeff n=(cut n p).eval y := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,mul_sum,cut_eval]
  apply sum_congr rfl
  intro j mem
  have le := mem_range_succ_iff.mp mem
  rw [geometric_coeff,ite_eq_left (Nat.sub_le n j),one_div_pow]
  field_simp
  rw [show y^n=y^j*y^(n-j) from
    (by rw [← pow_add,Nat.add_sub_of_le le])]
  ring

theorem principal (cost : Costs p 0 0) (price : Exact y d) (pos : 0 ≤ d) (n : ℕ) :
    High ((pole n y p).coeff n+p.eval y/y^n) 0 := by
  have tail := tail_price cost price.high pos n
  have small := (tail.div (power_exact price n)).of_le (by
    rw [sub_zero,add_mul,one_mul]
    omega : (0:ℤ) ≤ 0+((n:ℤ)+1)*(d-0)-(n:ℤ)*d)
  rw [← main_coeff price.ne,sub_div,mul_div_cancel_left₀ _ (pow_ne_zero _ price.ne)] at small
  rw [pole,coeff_sub]
  convert (cost.unit n).add small using 1
  ring

theorem principal_lower (cost : Costs p 0 0) (price : Exact y d) (pos : 0 ≤ d)
    (base : High (p.eval y) a) (n : ℕ) :
    High ((pole n y p).coeff n) (min 0 (a-n*d)) := by
  have hi := principal cost price pos n
  have lo := base.div (power_exact price n)
  simpa only [add_sub_cancel_right] using (hi.of_le (min_le_left _ _ : min 0 (a-n*d) ≤ 0)).sub
    (lo.of_le (min_le_right _ _))

theorem principal_exact (cost : Costs p 0 0) (price : Exact y d) (pos : 0 ≤ d)
    (base : Exact (p.eval y) a) (neg : a < n*d) :
    Exact ((pole n y p).coeff n) (a-n*d) := by
  have hi := principal cost price pos n
  have lo := exact_neg (base.div (power_exact price n))
  convert lo.add (hi.of_le (by omega)) using 1
  ring

theorem geometric_eval (x y : ℚ) (n : ℕ) :
    (geometric y n).eval x=∑ j ∈ range (n+1), (x/y)^j := by
  rw [geometric,eval_finsetSum]
  apply sum_congr rfl
  intro j _
  rw [eval_mul,eval_C,eval_pow,eval_X,← mul_pow,one_div,div_eq_mul_inv,mul_comm]

theorem pole_eval (ay : y≠0) (diff : x≠y) (n : ℕ) (p : ℚ[X]) :
    x/(x-y)*p.eval x-(pole n y p).eval x =
      (x/y)^(n+1)*p.eval x/(x/y-1) := by
  have ne : x/y ≠ 1 := fun eq => diff (by simpa using (div_eq_iff ay).mp eq)
  rw [pole,eval_sub,eval_mul,geometric_eval,geom_sum_eq ne,div_sub_one ay]
  field_simp [sub_ne_zero.mpr diff]
  ring

end Stripes.Fixed
