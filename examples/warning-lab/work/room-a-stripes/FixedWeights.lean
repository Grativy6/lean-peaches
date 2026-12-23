import FixedApprox

noncomputable section
namespace Stripes.Fixed
open Center Finset Polynomial SquareTest

variable {r j b c : ℕ} {x y : ℚ} {a : ℤ} {P : ℚ[X]}

def falling (P : ℚ[X]) (j : ℕ) := ∏ l ∈ range j, (P-C (l:ℚ))
def price (j : ℕ) : ℚ := (-2)^j/j.factorial
def weightPoly (P : ℚ[X]) (j : ℕ) := C (price j)*falling P j

theorem price_exact (j : ℕ) :
    Exact (price j) ((j:ℤ)-j.factorial.factorization 2) := by
  have sg := power_exact (exact_neg (by simpa using exact_two 1 : Exact (2:ℚ) 1)) j
  rw [mul_one] at sg
  exact sg.div ⟨by exact_mod_cast Nat.factorial_ne_zero j,nat_cost _⟩

theorem price_high (j : ℕ) : High (price j) 0 := by
  have le := Nat.factorization_factorial_le_div_pred Nat.prime_two j
  simp at le
  exact (price_exact j).high.of_le (by omega)

theorem falling_step (P : ℚ[X]) (j : ℕ) :
    falling P (j+1)=falling P j*(P-C (j:ℚ)) := by rw [falling,falling,prod_range_succ]

theorem poly_int (cost : Costs P 0 0) (j : ℕ) : Costs (weightPoly P j) 0 0 := by
  apply (cost_C (price_high j) 0).prod
  induction j with
  | zero =>
    rw [falling,range_zero,prod_empty,← C_1]
    exact cost_C one_cost.high _
  | succ j ih =>
    rw [falling_step]
    exact ih.prod (cost.sub (cost_C (nat_high j) 0))

theorem even_const (cost : Costs P 0 0) (low : High (P.coeff 0) 1) : Costs P 1 1 := by
  intro i
  by_cases zero : i=0
  · subst i;simpa using low
  exact (cost.unit i).of_le (by omega)

theorem paired (cost : Costs P 0 0) (start : P.coeff 0=(b:ℚ)) (j : ℕ) :
    Costs ((P-C (j:ℚ))*(P-C ((j+1:ℕ):ℚ))) 1 1 := by
  have one := cost.sub (cost_C (nat_high j) 0)
  have two := cost.sub (cost_C (nat_high (j+1)) 0)
  have pay (l : ℕ) (even : (2:ℤ) ∣ (b:ℤ)-l) : Costs (P-C (l:ℚ)) 1 1 := by
    apply even_const (cost.sub (cost_C (nat_high l) 0))
    rw [coeff_sub,start,coeff_C_zero]
    have hit := (Moments.high_int (h:=1)).mpr (by simpa using even : (2:ℤ)^1 ∣ (b:ℤ)-l)
    simpa using hit
  by_cases eq : (2:ℤ) ∣ (b:ℤ)-j
  · exact (pay j eq).mul (two.relax le_rfl (by decide : (0:ℤ) ≤ 1))
  have low := pay (j+1) (by omega)
  rw [mul_comm]
  exact low.mul (one.relax le_rfl (by decide : (0:ℤ) ≤ 1))

theorem heavy (cost : Costs P 0 0) (start : P.coeff 0=(b:ℚ)) (j : ℕ) :
    Costs (weightPoly P j) (↑(j/2:ℕ)) 1 := by
  have enough : Costs (falling P j) (↑(j/2:ℕ)) 1 := by
    induction j using Nat.twoStepInduction with
    | zero =>
      rw [falling,range_zero,prod_empty,← C_1]
      exact cost_C one_cost.high _
    | one =>
      simp only [falling,range_one,prod_singleton]
      exact (cost.sub (cost_C (nat_high 0) 0)).relax (by decide) (by decide)
    | more j ih _ =>
      rw [falling_step,falling_step,mul_assoc]
      exact (ih.mul (paired cost start j)).relax (by omega) le_rfl
  exact ((cost_C (price_high j) 1).mul enough).relax (by omega) le_rfl

theorem eval_weight (P : ℚ[X]) (x : ℚ) (j : ℕ) :
    (weightPoly P j).eval x = price j*∏ l ∈ range j, (P.eval x-l) := by
  simp [weightPoly,falling,eval_mul,eval_prod]

theorem ordinary (atPoint : P.eval x=(c:ℚ)) (j : ℕ) :
    (weightPoly P j).eval x=(w c j:ℚ) := by
  rw [eval_weight,atPoint]
  by_cases hi : j ≤ c
  · have prod : (∏ l ∈ range j, ((c:ℚ)-l))=(c.descFactorial j:ℚ) := by
      rw [Nat.descFactorial_eq_prod_range,Nat.cast_prod]
      apply prod_congr rfl
      intro l mem
      rw [Nat.cast_sub (by have := mem_range.mp mem;omega)]
    rw [prod,Nat.descFactorial_eq_factorial_mul_choose,price,w]
    push_cast
    have live : (j.factorial:ℚ)≠0 := by exact_mod_cast Nat.factorial_ne_zero _
    field_simp
  · rw [prod_eq_zero (mem_range.mpr (by omega : c < j)) (by simp)]
    simp [w,Nat.choose_eq_zero_of_lt (by omega : c < j)]

theorem smooth_eval (cost : Costs P 0 0) (one : High x 0) (two : High y 0)
    (close : High (x-y) a) : High (P.eval x-P.eval y) a := by
  rw [eval_eq_sum_range,eval_eq_sum_range,← sum_sub_distrib]
  apply High.sum
  intro i _
  rw [← mul_sub]
  exact ((cost.unit i).mul (pow_change one two close i)).of_le (by omega)

theorem ordinary_near (x0 : High (P.eval x) 0) (near : High (P.eval x-c) a) (j : ℕ) :
    High ((weightPoly P j).eval x-(w c j:ℚ)) a := by
  have close := smooth_eval (poly_int (cost_X 0) j) x0 (nat_high c) near
  rw [ordinary (P:=X) (x:=(c:ℚ)) (by simp : X.eval (c:ℚ)=c) j,eval_weight,eval_X] at close
  rwa [eval_weight]

theorem at_unit_ball (cost : Costs P 0 0) (inside : High x 0) (j : ℕ) :
    High ((weightPoly P j).eval x) j := by
  have ok := cost.at_value inside
  obtain ⟨c,near⟩ := approximate ok j
  apply shift_high (ordinary_near ok near j)
  rw [w]
  push_cast
  have sg := power_high (exact_neg (by simpa using exact_two 1 : Exact (2:ℚ) 1)).high j
  exact (sg.mul (nat_high (c.choose j))).of_le (by omega)

end Stripes.Fixed
