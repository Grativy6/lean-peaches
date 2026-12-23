import OddSlope

noncomputable section
namespace Stripes.Seven
open Center Slide SquareTest Finset

variable {m n z J l u : ℕ}

def quad (N Z : ℚ) := -(9*N^2/2)+2*Z*(N+Z)-Z*N*(55/84)

theorem variation (late : 28 ≤ m) (pay : 2^m ∣ n) (near : High (z:ℚ) ((m:ℤ)+4))
    (pos : 0 < n) (span : 4*m ≤ J+7) (top : J < 2^m) :
    High ((∑ j ∈ range J, diff (n+1) z j)-2*z*((n:ℚ)+z)+z*n*(55/84:ℚ)) (2*(m:ℤ)+6) := by
  have step : High (∑ j ∈ range J, (diff (n+1) z j -
      (if j=0 then 2*z*((n:ℚ)+z) else 0)+(z:ℚ)*n*term j)) (2*(m:ℤ)+6) := by
    apply High.sum
    intro j mem
    by_cases eq : j=0
    · subst j
      simpa [term] using head_quadratic late pay near
    rw [ite_eq_right eq,sub_zero]
    exact shifted_term late pay near pos (by omega) (Nat.lt_of_le_of_lt (mem_range.mp mem) top)
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_ite_eq',ite_eq_left (mem_range.mpr
    (by omega : 0 < J))] at step
  have tail := (near.mul (power_div pay)).mul (total_slope (by omega : 10 ≤ J))
  convert step.sub (tail.of_le (by omega)) using 1
  ring

theorem calibrated (late : 28 ≤ m) (pay : 2^m ∣ n) (near : High (z:ℚ) ((m:ℤ)+4))
    (pos : 0 < n) (live : 0 < z) (span : 4*m ≤ J+7) (top : J < 2^m) (endAt : J ≤ n+1) :
    High ((z:ℚ)*shortMoment (n+1) z J -
      (1+2*z*(1-(n:ℚ)+z)+z*quad n z)) (3*(m:ℤ)+10) := by
  have a := variation late pay near pos span top
  unfold diff at a
  rw [sum_sub_distrib,sum_sub_distrib,sum_ite_eq',ite_eq_left (mem_range.mpr
    (by omega : 0 < J))] at a
  have b := rest_quadratic late pay span endAt
  unfold zeroRest at b
  have result := near.mul (a.add b)
  convert result.of_le (by omega : 3*(m:ℤ)+10 ≤ (m+4)+(2*m+6)) using 1
  rw [shortMoment,sum_range_succ',show w (n+1) 0=1 by simp [w]]
  have nonzero : (z:ℚ)≠0 := by exact_mod_cast live.ne'
  simp only [Nat.cast_zero,Int.cast_one,sub_zero]
  unfold quad
  field_simp
  ring

theorem quad_value (late : 28 ≤ m) (price : Exact (l:ℚ) ((m:ℤ)-2)) (u : ℕ) :
    High (quad (4*l*(u+l:ℚ)) (64*l*u)-760*l^2*(u:ℚ)^2) (2*(m:ℤ)+6) := by
  have id : quad (4*l*(u+l:ℚ)) (64*l*u)-760*l^2*(u:ℚ)^2 =
      (l:ℚ)^2*(2^10*(158*u^2:ℚ)+l*((4208*u-1512*l:ℚ)))/21 := by
    unfold quad
    ring
  rw [id]
  have one : High (158*u^2:ℚ) 0 := by
    convert nat_high (158*u^2) using 1
    push_cast
    ring
  have two : High (4208*u-1512*l:ℚ) 0 := by
    convert (nat_high (4208*u)).sub (nat_high (1512*l)) using 1
    push_cast
    ring
  have deep := (exact_two 10).high.mul one
  have bound := deep.add ((price.high.mul two).of_le (by omega))
  have unit : Exact (21:ℚ) 0 := by simpa using exact_odd (by decide : Odd (21:ℕ))
  exact ((price.sq.high.mul bound).div unit).of_le (by omega)

end Stripes.Seven
