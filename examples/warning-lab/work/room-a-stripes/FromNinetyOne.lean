import BothStarts

noncomputable section
namespace Stripes.Stride
open Density Slide Window.Roots

variable {m L t r : ℕ}

/-- Width of a multiplier guaranteed to be safe with either suffix. -/
def reach (m : ℕ) := m-(3*m.log2+10)

theorem step_room (lo : 7 ≤ r) :
    tri (r+6)+(r+6) < 2^r ∧ 6*(r+3) < 2^r := by
  induction r,lo using Nat.le_induction with
  | base => decide
  | succ x ge ih =>
    rw [show x+1+6=x+6+1 by omega,tri_next,pow_succ]
    omega

theorem all_widths (late : 91 ≤ m) :
    2 ≤ m.log2+3 ∧ tri (m.log2+3+3)+(m.log2+3+3) < m ∧
      6*(m.log2+3) < m ∧ 4*m < 2^(m.log2+3) ∧
      reach m+3*(m.log2+3)+1 ≤ m := by
  have min : 6 ≤ m.log2 := (Nat.le_log2 (by omega : m≠0)).mpr (by omega)
  have size : 4*m < 2^(m.log2+3) := by
    have eq : m.log2+3=2+(m.log2+1) := by omega
    rw [eq,pow_add]
    exact Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (by decide : 0<4)
  have costs : tri (m.log2+6)+(m.log2+6) < m ∧ 6*(m.log2+3) < m := by
    by_cases small : m.log2=6
    · rw [small,show tri (6+6)=78 by decide]
      omega
    obtain ⟨a,b⟩ := step_room (by omega : 7 ≤ m.log2)
    have := Nat.log2_self_le (by omega : m ≠ 0)
    omega
  rw [show m.log2+3+3=m.log2+6 by omega,reach]
  omega

theorem both_full (late : 91 ≤ m) (fit : t ≤ 2^reach m) :
    (places (2^m*t)).card=2^m*t ∧ (places (2^m*t+1)).card=2^m*t+1 := by
  obtain ⟨big,height,low,size,width⟩ := all_widths late
  have pair (b : ℕ) (le : b ≤ 1) := small_range le big height low size width fit
  exact ⟨by simpa [row] using pair 0 (by decide),
    by simpa [row,add_comm] using pair 1 (by decide)⟩

/-- A simple integer test without subtraction or exponent arithmetic.
    The endpoint is included. -/
theorem by_product (late : 91 ≤ m) (fit : t*(1024*(2^m.log2)^3) ≤ 2^m) :
    (places (2^m*t)).card=2^m*t ∧ (places (2^m*t+1)).card=2^m*t+1 := by
  have eq : reach m+(10+m.log2*3)=m := by
    have := (all_widths late).2.2.2.2
    unfold reach at *
    omega
  apply both_full late
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (10+m.log2*3))
  rw [← pow_add,eq,pow_add,pow_mul]
  exact fit

theorem first_width (t : ℕ) (fit : t ≤ 2^63) :
    (places (2^91*t)).card=2^91*t ∧ (places (2^91*t+1)).card=2^91*t+1 :=
  both_full (by decide) (by rwa [show reach 91=63 by decide])

theorem large_width (t : ℕ) (fit : t ≤ 2^262080) :
    (places (2^262144*t)).card=2^262144*t ∧
      (places (2^262144*t+1)).card=2^262144*t+1 := by
  have eq : reach 262144=262080 := by
    rw [reach,show (262144:ℕ).log2=18 from Nat.log2_two_pow (n:=18)]
  exact both_full (by decide) (by rwa [eq])

end Stripes.Stride
