import SecantValue

noncomputable section
namespace Stripes.Slide
open Polynomial Finset Density

variable {i j a J b z w m e n u : ℕ} {q r c : ℤ} {s : Finset ℕ}

def Clear (a J e : ℕ) : Prop :=
  ∀ j ≤ J, ¬ (2:ℤ)^(e+1) ∣ (a:ℤ)-j

theorem product_order {f : ℕ → ℕ} (ord : ∀ j ∈ s, OrderTwo (f j) ((a:ℤ)-j)) :
    OrderTwo (∑ i ∈ s, f i) (∏ i ∈ s, ((a:ℤ)-i)) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty,prod_empty];exact OrderTwo.unit (by decide)
  | @insert j s out ih =>
    rw [sum_insert out,prod_insert out]
    exact (ord _ (mem_insert_self _ _)).mul (ih fun i m => ord i (mem_insert_of_mem m))

theorem base_product (a J : ℕ) :
    (∏ i ∈ range (J+1), ((a:ℤ)-i)) = (base J).eval (a:ℤ) := by
  induction J with
  | zero => simp [base]
  | succ j ih =>
    rw [prod_range_succ,ih,base,eval_mul,eval_sub,eval_C,eval_X,Nat.cast_succ,mul_comm]

theorem save_one (above : J < a) (safe : Clear a J e) (le : j ≤ J)
    (line : q*a=c+r*i) (high : (2:ℤ)^e ∣ r) :
    C ((2:ℤ)^(vf J-e)) ∣ product ((range (J+1)).erase j) q c r := by
  have prices (k : ℕ) (_ : k ∈ range (J+1)) : ∃ t, OrderTwo t ((a:ℤ)-k) := by
    apply OrderTwo.exists_of_ne
    have := mem_range.mp (show k ∈ range (J+1) by assumption)
    omega
  choose! f ord using prices
  have total := product_order ord
  rw [base_product,Lift.base_value _ _ above] at total
  have pay := total.le (dvd_mul_of_dvd_left (factorial_order J).lower _)
  have cap (x : ℕ) (hx : x ∈ range (J+1)) : f x ≤ e := by
    by_contra! h
    exact safe x (mem_range_succ_iff.mp hx) (dvd_trans (pow_dvd_pow _ h) (ord x hx).lower)
  let t := (range (J+1)).erase j
  have full : vf J-e ≤ ∑ x ∈ t, f x := by
    have mem := mem_range_succ_iff.mpr le
    have eq := sum_erase_add (range (J+1)) f mem
    have := cap j mem
    unfold t
    omega
  apply dvd_trans (map_dvd C (pow_dvd_pow (2:ℤ) full))
  rw [← prod_pow_eq_pow_sum,map_prod,product]
  apply Finset.prod_dvd_prod_of_dvd
  intro x hx
  have inside := mem_of_mem_erase hx
  have large := dvd_trans (pow_dvd_pow (2:ℤ) (cap x inside)) high
  have rem : (2:ℤ)^(f x) ∣ c-q*x := by
    rw [show c-q*x=q*((a:ℤ)-x)-r*i by linear_combination -line]
    exact dvd_sub (dvd_mul_of_dvd_right (ord x inside).lower _) (dvd_mul_of_dvd_left large _)
  exact dvd_add (map_dvd C rem) (dvd_mul_of_dvd_left (map_dvd C large) _)

theorem test_content (above : J < a) (safe : Clear a J e)
    (line : q*a=c+r*i) (high : (2:ℤ)^e ∣ r) :
    C ((2:ℤ)^(vf J+(vf J-e))) ∣ test J b m q c r := by
  rw [test]
  apply dvd_sum
  intro j mem
  have le := mem_range_succ_iff.mp mem
  rw [pow_add,C_mul]
  exact mul_dvd_mul (dvd_mul_of_dvd_left (map_dvd C (scale_cost le)) _)
    (save_one above safe le line high)

theorem scaled_tail {P : ℤ[X]} (common : C ((2:ℤ)^u) ∣ P) (z : ℕ) (past : n ≤ j) :
    (2:ℤ)^(u+z*n) ∣ (P.comp (C (2^z)*X)).coeff j := by
  rw [comp_C_mul_X_coeff,pow_add,← pow_mul]
  exact mul_dvd_mul ((C_dvd_iff_dvd_coeff _ _).mp common j)
    (pow_dvd_pow _ (Nat.mul_le_mul_left z past))

end Stripes.Slide
