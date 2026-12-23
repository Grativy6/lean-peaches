import PoleDigits

namespace Stripes.Expansion
open Stride

variable {b k N i j p m : ℕ}

/-- The index i-1 can cross the leading bit. The last signed factor
    still agrees for m-p bits whenever the index is below 2^(p+1). -/
theorem final_sign (high : p < m) (dv : 2^m ∣ N+1) (low : j < 2^(p+1)) :
    (2:ℤ)^(m-p) ∣ (N.choose j:ℤ)-(-1)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have long := earlier_choose high dv (Nat.succ_pos j) low
    rw [Nat.choose_succ_succ,show m-(p+1)+1=m-p by omega] at long
    have bits : (2:ℤ)^(m-p) ∣ (N.choose j:ℤ)+N.choose (j+1) := by exact_mod_cast long
    convert dvd_sub bits (ih (by omega)) using 1
    rw [pow_succ]
    ring

theorem full_sign (left : b < 2^p) (new : b < i) (live : b < k)
    (dv : 2^m ∣ k-b) (high : p < m) (low : i < 2^(p+1)) :
    (2:ℤ)^(m-p) ∣ (k.choose b:ℤ)*(k-b-1).choose (i-b-1)-(-1)^(i-b-1) := by
  have first := near_base live.le dv high.le left
  have last := final_sign high (N:=k-b-1)
    (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ k-b)]) (by omega : i-b-1 < 2^(p+1))
  convert dvd_add (dvd_mul_of_dvd_left first (((k-b-1).choose (i-b-1)):ℤ)) last using 1
  ring

theorem linear_weight (left : b < 2^p) (new : b < i) (live : b < k)
    (dv : 2^m ∣ k-b) (high : p < m) (low : i < 2^(p+1)) :
    (2:ℤ)^(2*m+i-p) ∣
      w k i*((i:ℤ)*(i-1).choose b)+(-1:ℤ)^b*2^i*((k:ℤ)-b) := by
  have factor := congrArg (Nat.cast : ℕ → ℤ) (moving_factors new live)
  simp only [Nat.cast_mul,Nat.cast_sub live.le] at factor
  have strong : (2:ℤ)^m ∣ (k:ℤ)-b := by rw [← Nat.cast_sub live.le];exact_mod_cast dv
  have paid := mul_dvd_mul (mul_dvd_mul strong (OrderTwo.signed_pow i).lower)
    (full_sign left new live dv high low)
  rw [← pow_add,← pow_add,show m+i+(m-p)=2*m+i-p by omega] at paid
  convert paid using 1
  rw [w,show (-2:ℤ)=(-1)*2 by decide,mul_pow,← neg_neg ((-1:ℤ)^b),← sign new]
  linear_combination (-1:ℤ)^i*2^i*factor

end Stripes.Expansion
