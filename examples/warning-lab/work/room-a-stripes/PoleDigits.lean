import BitChange

/- At a new sample i the signed weight contains 2^i.
   Retain those digits by estimating its binomial factors separately. -/
namespace Stripes.Stride

variable {g m b k i j N : ℕ}

theorem moving_factors (above : b < i) (live : b < k) :
    k.choose i * (i*(i-1).choose b) =
      k.choose b*((k-b)*(k-b-1).choose (i-b-1)) := by
  have near := Nat.choose_mul_succ_eq (i-1) b
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i),mul_comm _ i] at near
  have later := Nat.add_one_mul_choose_eq (k-b-1) (i-b-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k-b),Nat.sub_add_cancel (by omega : 1 ≤ i-b)] at later
  rw [near,← mul_assoc,Nat.choose_mul above.le,mul_assoc,← later]

theorem just_below (low : g ≤ m) (dv : 2^m ∣ N+1) (bound : j < 2^g) :
    (2:ℤ)^(m-g) ∣ (N.choose j:ℤ)-(-1)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have long := earlier_choose low dv (Nat.succ_pos j) bound
    rw [Nat.choose_succ_succ] at long
    have moved : (2:ℤ)^(m-g) ∣ (N.choose j:ℤ)+N.choose (j+1) := by
      exact_mod_cast (dvd_trans (Nat.pow_dvd_pow _ (Nat.le_succ _)) long)
    convert dvd_sub moved (ih (by omega)) using 1
    rw [pow_succ]
    ring

theorem near_base (le : b ≤ k) (dv : 2^m ∣ k-b) (low : g ≤ m) (bound : b < 2^g) :
    (2:ℤ)^(m-g) ∣ (k.choose b:ℤ)-1 := by
  have change := choose_change b (k-b) m b dv
  rw [Nat.sub_add_cancel le,Nat.choose_self] at change
  have cap := (Nat.log_mono_right bound.le).trans (Nat.log_pow (by decide) g).le
  have both : 2^(Nat.log 2 b+(m-g)) ∣ 2^Nat.log 2 b*(k.choose b-1) :=
    dvd_trans (Nat.pow_dvd_pow _ (by omega)) change
  rw [pow_add,Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos _)] at both
  rw [← Nat.cast_one (R:=ℤ),← Nat.cast_sub (Nat.choose_pos le)]
  exact_mod_cast both

theorem almost_sign (above : b < i) (live : b < k) (dv : 2^m ∣ k-b)
    (low : g ≤ m) (bound : i < 2^g) :
    (2:ℤ)^(m-g) ∣ (k.choose b:ℤ)*(k-b-1).choose (i-b-1)-(-1)^(i-b-1) := by
  have first := near_base live.le dv low (above.trans bound)
  have last := just_below low (N:=k-b-1)
    (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ k-b)]) (by omega : i-b-1 < 2^g)
  convert dvd_add (dvd_mul_of_dvd_left first (((k-b-1).choose (i-b-1)):ℤ)) last using 1
  ring

theorem sign (above : b < i) : (-1:ℤ)^i*(-1)^(i-b-1) = -(-1:ℤ)^b := by
  rw [← pow_add,show i+(i-b-1)=2*(i-b-1)+(b+1) by omega,pow_add,pow_mul]
  simp [pow_succ]

theorem weight_precision (above : b < i) (live : b < k)
    (dv : 2^m ∣ k-b) (low : g ≤ m) (bound : i < 2^g) :
    (2:ℤ)^(m+i+(m-g)) ∣
      w k i*((i:ℤ)*(i-1).choose b)+(-1:ℤ)^b*2^i*((k:ℤ)-b) := by
  have factor := congrArg (Nat.cast : ℕ → ℤ) (moving_factors above live)
  simp only [Nat.cast_mul,Nat.cast_sub live.le] at factor
  have high : (2:ℤ)^m ∣ (k:ℤ)-b := by rw [← Nat.cast_sub live.le];exact_mod_cast dv
  have paid := mul_dvd_mul (mul_dvd_mul high (OrderTwo.signed_pow i).lower)
    (almost_sign above live dv low bound)
  rw [← pow_add,← pow_add] at paid
  convert paid using 1
  rw [w,show (-2:ℤ)=(-1)*2 by decide,mul_pow,← neg_neg ((-1:ℤ)^b),← sign above]
  linear_combination (-1:ℤ)^i*2^i*factor

end Stripes.Stride
