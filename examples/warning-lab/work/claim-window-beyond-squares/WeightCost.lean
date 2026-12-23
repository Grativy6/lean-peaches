import MainTerm
noncomputable section
namespace Window.Beyond.Filtering
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

variable {a z u : ℕ}

def fee (z a : ℕ) := |(a:ℚ)*weight z a|

theorem multiples (z a : ℕ) : ((Icc 1 z).filter (fun i => a∣i)).card=z/a := by
  rw [show Icc 1 z=Ioc 0 z by ext;rw [mem_Icc,mem_Ioc];omega]
  exact Nat.Ioc_filter_dvd_card_eq_div _ _

theorem size_one (ha : a∈Icc 1 z) : fee z a ≤ z*((1:ℚ)/a) := by
  have pos := (mem_Icc.mp ha).1
  rw [fee,weight,←sum_filter,mul_sum]
  apply le_trans (abs_sum_le_sum_abs ..)
  calc
    _ ≤ ∑ j ∈ Icc 1 z with a∣j, (1:ℚ) := by
      apply sum_le_sum
      intro j hj
      obtain ⟨pj,dv⟩ := mem_filter.mp hj
      have p := (mem_Icc.mp pj).1
      have gt : (0:ℚ)<j := by exact_mod_cast p
      have cmp : (a:ℚ)≤j := by exact_mod_cast Nat.le_of_dvd p dv
      rw [abs_mul,abs_mul,abs_div,abs_of_nonneg (Nat.cast_nonneg a : (0:ℚ)≤a),
        abs_of_nonneg (Nat.cast_nonneg j : (0:ℚ)≤j)]
      calc
        _ ≤ (a:ℚ)*(1/j*1) := by gcongr <;> exact one_mobius _
        _ ≤ 1 := by rw [mul_one,mul_one_div,div_le_iff₀ gt,one_mul];exact cmp
    _ = (↑(z/a) : ℚ) := by rw [sum_const,nsmul_eq_mul,mul_one,multiples]
    _ ≤ _ := by
      rw [mul_one_div,le_div_iff₀ (by exact_mod_cast pos : (0:ℚ)<a)]
      exact_mod_cast Nat.div_mul_le_self z a

theorem cost (u : ℕ) :
    (∑ a∈Icc 1 (2^u),fee (2^u) a) ≤ (2:ℚ)^u*(u+1) := by
  apply le_trans (sum_le_sum fun _ hi => size_one hi)
  rw [←mul_sum,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (reciprocal_upper _) (by positivity)

theorem enough_width (big : 6≤u) : (u+1)^2≤2^u := by
  induction u,big using Nat.le_induction with
  | base => decide
  | succ v hv ih =>
    rw [pow_succ 2 v]
    nlinarith [Nat.mul_le_mul_left v hv]

theorem fee_limit (big : 6≤u) :
    (∑ a∈Icc 1 (2^u),fee (2^u) a)^2 ≤ ((2:ℚ)^u)^3 := by
  have t : ((u:ℚ)+1)^2≤(2:ℚ)^u := by exact_mod_cast enough_width big
  have cnt : 0≤∑ a∈Icc 1 (2^u),fee (2^u) a := sum_nonneg fun _ _ => abs_nonneg _
  calc
    _ ≤ ((2:ℚ)^u*(u+1))^2 := by gcongr;exact cost _
    _ ≤ ((2:ℚ)^u)^2*2^u := by rw [mul_pow]; gcongr
    _ = _ := by ring

end Window.Beyond.Filtering
