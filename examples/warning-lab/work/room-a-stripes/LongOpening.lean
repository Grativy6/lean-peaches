import LongSlope

noncomputable section
namespace Stripes.Group3
open Center Slide Seven SquareTest Finset

variable {m z n J q h : ℕ}

def change (N Z : ℚ) := -(302285449*N^2/2)+2*Z*(N+Z)-Z*N*(3898763/4)

theorem zero_long (late : 28 ≤ m) (slack : h+2 ≤ m) (cap : h ≤ 28)
    (cost : 2^m ∣ n) (span : 5*m ≤ J) (top : J ≤ n+1) :
    High (zeroRest (n+1) J-(2-2*(n:ℚ)-302285449*(n:ℚ)^2/2)) (2*(m:ℤ)+h) := by
  have cut : High (zeroRest (n+1) (n+1)-zeroRest (n+1) J) (2*(m:ℤ)+h) := by
    rw [zeroRest,zeroRest,← sum_sdiff_eq_sub (range_mono top)]
    apply High.sum
    intro j mem
    obtain ⟨low,high⟩ := mem_sdiff.mp mem
    rw [mem_range] at low high
    obtain ⟨r,small,d⟩ := positive_price j
    have size := three_log (j+1)
    exact ((weight low).high.neg.div d).of_le (by omega)
  obtain ⟨t,form⟩ := cost
  let d := 2^(m-1)*t
  have twice : n=2*d := by
    rw [form,show d=2^(m-1)*t from rfl,← mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega)]
  have paid : 2^(m-1) ∣ d := dvd_mul_right _ _
  have main := (exact_two 1).high.mul
    (precise_odds paid (by omega : h+1 ≤ m-1) (by omega))
  have v := power_div paid
  have last := (((exact_two 4).high.mul ((v.mul v).mul v)).div (odds_exact d)).neg
  have combined := (main.of_le (by omega :
    2*(m:ℤ)+h ≤ ↑(1:ℕ)+(2*↑(m-1:ℕ)+↑(h+1:ℕ)))).add (last.of_le (by omega))
  convert combined.sub cut using 1
  rw [twice,odd_rest]
  unfold denom
  push_cast
  field_simp
  ring

theorem start_long (late : 28 ≤ m) (slack : h+2 ≤ m) (cap : h ≤ 28)
    (pay : 2^m ∣ n) (near : High (z:ℚ) ((m:ℤ)+q)) (gain : 8 ≤ q)
    (pos : 0 < n) (live : 0 < z) (span : 5*m ≤ J) (top : J < 2^m) (endAt : J ≤ n+1) :
    High (initialError n z J-z*change n z) (3*(m:ℤ)+q+h) := by
  have a := change_long late slack cap pay (near.of_le (by omega)) pos (by omega : 4*m ≤ J+7) top
  unfold diff at a
  rw [sum_sub_distrib,sum_sub_distrib,sum_ite_eq',ite_eq_left (mem_range.mpr
    (by omega : 0 < J))] at a
  have b := zero_long late slack cap pay span endAt
  unfold zeroRest at b
  have result := near.mul (a.add b)
  convert result.of_le (by omega : 3*(m:ℤ)+q+h ≤ (m+q)+(2*m+h)) using 1
  rw [initialError,upper,shortMoment,sum_range_succ',show w (n+1) 0=1 by simp [w]]
  have nonzero : (z:ℚ)≠0 := by exact_mod_cast live.ne'
  simp only [Nat.cast_zero,Int.cast_one,sub_zero]
  unfold change
  field_simp
  ring

end Stripes.Group3
