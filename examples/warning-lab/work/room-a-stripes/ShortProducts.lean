import TwinWeight
import NegativeSlope
import ShiftTerms

/- Work over rationals, keeping an explicit order lower bound on
   each remainder. No analytic convergence assertion is used. -/
noncomputable section
namespace Stripes.SquareTest
open Center Moments Slide Stride Finset

variable {N m p j b g i : ℕ} {y : ℚ}

def harmonic (d : ℕ) := ∑ l ∈ range d, (1:ℚ)/(l+1)

theorem harmonic_bound (small : j < 2^g) :
    High (harmonic j) (-(g:ℤ)) := by
  apply High.sum
  intro l hl
  obtain ⟨u,old,pay⟩ := positive_price l
  have low := (show l+1 ≤ j from mem_range.mp hl).trans small.le
  have cap := old.trans ((Nat.log_mono_right low).trans (Nat.log_pow (by decide) _).le)
  have one : High (1:ℚ) 0 := by simp [High]
  exact (one.div pay).of_le (by omega)

theorem first_order {F : ℕ → ℤ} (base : F 0=1)
    (step : ∀ l < j, ((l:ℚ)+1)*((F (l+1):ℚ)-F l)=y*F l)
    (deep : High y m) (small : j < 2^g) :
    High ((F j:ℚ)-1) ((m:ℤ)-g) ∧
    High ((F j:ℚ)-1-y*harmonic j) (2*(m:ℤ)-2*g) := by
  induction j with
  | zero => simp [base,harmonic,High]
  | succ j ih =>
    obtain ⟨one,two⟩ := ih (fun l h => step l (by omega)) (by omega)
    obtain ⟨u,old,price⟩ := positive_price j
    have low := old.trans_lt (Nat.log_lt_of_lt_pow (by omega) small)
    have f := step j (Nat.lt_succ_self j)
    have inc := ((deep.mul (int_high (F j))).div price).of_le (by omega :
      (m:ℤ)-g ≤ m+0-u)
    have next := ((deep.mul one).div price).of_le (by omega :
      2*(m:ℤ)-2*g ≤ m+(↑m-↑g)-u)
    have eq : (F (j+1):ℚ)-F j=y*F j/((j:ℚ)+1) :=
      (eq_div_iff price.ne).mpr (by rwa [mul_comm])
    constructor
    · rw [← sub_add_sub_cancel (F (j+1):ℚ) (F j:ℚ) 1,eq]
      exact inc.add one
    · rw [show harmonic (j+1)=harmonic j+1/((j:ℚ)+1) by rw [harmonic,harmonic,sum_range_succ]]
      convert next.add two using 1
      rw [← sub_add_sub_cancel (F (j+1):ℚ) (F j:ℚ) 1,eq]
      ring

theorem both_factors (live : 0 < N) (pay : High (N:ℚ) m) (high : g ≤ m)
    (small : i < 2^g) (near : b < i) :
    High ((residual N b (i-b-1):ℚ) - N*(harmonic b-harmonic (i-b-1)))
      (2*(m:ℤ)-2*g) := by
  have cast : (2:ℤ)^m ∣ (N:ℤ) := high_int.mp (by simpa using pay)
  have power := Nat.le_of_dvd live (show 2^m ∣ N by exact_mod_cast cast)
  have limit := Nat.pow_le_pow_right (by decide : 0 < 2) high
  obtain ⟨a,A⟩ := first_order (F:=Stride.plus N) (by simp [Stride.plus]) (fun l _ => by
    have h := congrArg (Int.cast : ℤ → ℚ) (plus_step N l)
    push_cast at h
    linear_combination h) pay (near.trans small)
  obtain ⟨d,D⟩ := first_order (F:=minus N) (by simp [minus]) (fun l hl => by
    have h := congrArg (Int.cast : ℤ → ℚ) (minus_step live (show l < N by omega))
    push_cast at h
    linear_combination h) pay.neg (by omega : i-b-1 < 2^g)
  convert (A.add D).add ((a.mul d).of_le (by omega)) using 1
  rw [Stride.residual,Int.cast_sub,Int.cast_one,Int.cast_mul]
  ring

end Stripes.SquareTest
