import OddAverages

noncomputable section
namespace Stripes.Seven
open Center Slide SquareTest Finset

variable {n k m J z : ℕ}

theorem full_quadratic (late : 28 ≤ m) (cost : 2^m ∣ n) :
    High (zeroRest (n+1) (n+1)-(2-2*(n:ℚ)-9*(n:ℚ)^2/2)) (2*(m:ℤ)+6) := by
  obtain ⟨t,form⟩ := cost
  let d := 2^(m-1)*t
  have twice : n=2*d := by
    rw [form,show d=2^(m-1)*t from rfl,← mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega)]
  have paid : 2^(m-1) ∣ d := dvd_mul_right _ _
  have main := (exact_two 1).high.mul (odd_lead (by omega) paid)
  have v := power_div paid
  have tail := (((exact_two 4).high.mul ((v.mul v).mul v)).div (odds_exact d)).neg
  rw [twice,odd_rest]
  convert (main.of_le (by omega : 2*(m:ℤ)+6 ≤ ↑(1:ℕ)+(2*↑(m-1:ℕ)+7))).add
    (tail.of_le (by omega)) using 1
  unfold denom
  push_cast
  field_simp
  ring

theorem rest_quadratic (late : 28 ≤ m) (cost : 2^m ∣ n)
    (span : 4*m ≤ J+7) (top : J ≤ n+1) :
    High (zeroRest (n+1) J-(2-2*(n:ℚ)-9*(n:ℚ)^2/2)) (2*(m:ℤ)+6) := by
  have rest : High (zeroRest (n+1) (n+1)-zeroRest (n+1) J) (2*(m:ℤ)+6) := by
    rw [zeroRest,zeroRest,← sum_sdiff_eq_sub (range_mono top)]
    apply High.sum
    intro j mem
    obtain ⟨low,high⟩ := mem_sdiff.mp mem
    rw [mem_range] at low high
    obtain ⟨r,small,d⟩ := positive_price j
    have size := three_log (j+1)
    exact ((weight low).high.neg.div d).of_le (by omega)
  convert (full_quadratic late cost).sub rest using 1
  ring

theorem head_quadratic (late : 28 ≤ m) (pay : 2^m ∣ n)
    (near : High (z:ℚ) ((m:ℤ)+4)) :
    High (diff (n+1) z 0-2*z*((n:ℚ)+z)) (2*(m:ℤ)+6) := by
  have one : Exact (1-(z:ℚ)) 0 := by
    rw [sub_eq_add_neg]
    exact one_exact.add (near.neg.of_le (by omega))
  have eq : diff (n+1) z 0-2*z*((n:ℚ)+z)=
      2*(z:ℚ)*z*((n:ℚ)+z)/(1-z) := by
    simp [diff,w]
    have ne := one.ne
    rw [show (z:ℚ)-1= -(1-z) by ring]
    field_simp
    ring
  rw [eq]
  have rise := (power_div pay).add (near.of_le (by omega))
  have two : High (2:ℚ) 1 := by simpa using exact_two 1 |>.high
  exact ((((two.mul near).mul near).mul rise).div one).of_le (by omega)

end Stripes.Seven
