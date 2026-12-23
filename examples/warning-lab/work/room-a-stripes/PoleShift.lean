import ShiftLaw

noncomputable section
namespace Stripes.Slide
open Center Finset Polynomial Density Window.Settling

variable {b i n k J m : ℕ}

/-- This positive denominator cancels from both parts of the
    first order law at an integer sample above b. -/
def den (i b : ℕ) := (i:ℤ)*(i-1).choose b

theorem pole_value (new : b < i) :
    shortMoment b i b*(den i b:ℚ) = (-1:ℚ)^b*Window.K.ways i b := by
  have fact := Center.scaled b b i new
  rw [Lift.base_value _ _ new,Lift.segment_value,Int.cast_mul,Int.cast_mul,Int.cast_mul,
      ← mul_assoc,mul_right_comm] at fact
  have nz : ((b.factorial:ℤ):ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero b
  apply mul_right_cancel₀ nz
  unfold den shortMoment
  push_cast at fact ⊢
  linear_combination fact

theorem shift_derivative (le : b ≤ n) :
    (-2:ℤ)^(n+1)*den (n+1) b*(base n).derivative.eval (b:ℤ) =
      -((-1:ℤ)^b)*2^(n+1)*(n+1).factorial := by
  have sign : (-1:ℤ)^(n+1)*(-1)^(n-b) = -((-1:ℤ)^b) := by
    rw [← pow_add,show n+1+(n-b)=2*(n-b)+(b+1) by omega,pow_add,pow_mul]
    simp [pow_succ]
  have fact := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_mul_factorial_mul_factorial le)
  push_cast at fact
  rw [show (-2:ℤ)=(-1)*2 by decide,mul_pow,Mirror.slope_at _ _ le,den,
    Nat.add_sub_cancel,Nat.factorial_succ,← sign]
  push_cast
  linear_combination (-1:ℤ)^(n+1)*2^(n+1)*(n+1)*(-1:ℤ)^(n-b)*fact

/-- The exact first-order displacement, after clearing the two
    factorials. The omitted term is divisible by 2^(2m). -/
theorem pole_linear (new : b < i) (dv : (2:ℤ)^m ∣ (k:ℤ)-b) :
    (2:ℤ)^(2*m) ∣ w k i*den i b+(-1:ℤ)^b*2^i*((k:ℤ)-b) := by
  cases i with
  | zero => omega
  | succ n =>
    have le : b ≤ n := by omega
    have rem := dvd_trans (by rw [sq,two_mul,pow_add];exact mul_dvd_mul dv dv :
        (2:ℤ)^(2*m) ∣ ((k:ℤ)-b)^2) (Window.Settling.remainder (base n) b k)
    rw [base_zero n b le,sub_zero] at rem
    have cost := (OrderTwo.signed_pow (n+1)).lower
    have cap : vf (n+1) < n+1 := Address.vf_small (Nat.succ_pos n)
    apply (factorial_order (n+1)).cancel_lower
    have move := dvd_mul_of_dvd_left (mul_dvd_mul cost rem) (den (n+1) b)
    rw [← pow_add] at move
    apply dvd_trans (pow_dvd_pow _ (show vf (n+1)+2*m ≤ n+1+2*m by omega))
    apply dvd_trans move
    apply dvd_of_eq
    rw [Mirror.base_eval,w]
    linear_combination -((k:ℤ)-b)*shift_derivative le

end Stripes.Slide
