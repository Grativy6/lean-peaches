import TwinProducts

namespace Stripes.Stride

variable {N i j b m r : ℕ} {A B : ℤ}

def residual (N b j : ℕ) := plus N b * minus N j - 1

theorem peak_zero (pos : 0 < j) : Crosses 0 j j.log2 := by
  have low : 1 ≤ j/2^j.log2 :=
    (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by rw [one_mul];exact Nat.log2_self_le pos.ne')
  rw [Crosses,Nat.zero_div,Nat.zero_div,Nat.div_eq_of_lt Nat.lt_log2_self]
  exact ⟨low,rfl⟩

theorem middle (h : OrderTwo m (N:ℤ)) (pos : 0 < j) (small : j < 2^m) :
    OrderTwo (2*(m-j.log2)) (twin N j-1) := by
  have result := (twin_law h).interval (peak_zero pos) small
  rwa [(twin_law h).unit] at result

theorem extra (h : OrderTwo m (N:ℤ)) (low : max b j < 2^m)
    (peak : Crosses (min b j) (max b j) r) :
    OrderTwo (m-r) (plus N b*minus N j - twin N (min b j)) := by
  rcases le_total b j with le|le
  · rw [min_eq_left le,max_eq_right le] at peak
    rw [min_eq_left le,twin,← mul_sub]
    have a := (plus_law h).stays (lt_of_le_of_lt (le_max_left _ _) low)
    have z := (minus_law h).interval peak (lt_of_le_of_lt (le_max_right _ _) low)
    simpa using a.mul z
  · rw [min_eq_right le,max_eq_left le] at peak
    rw [min_eq_right le,twin,← sub_mul]
    have a := (minus_law h).stays (lt_of_le_of_lt (le_max_right _ _) low)
    have z := (plus_law h).interval peak (lt_of_le_of_lt (le_max_left _ _) low)
    simpa using z.mul a

/-- The two lengths share a quadratic part. The unmatched factors
    contribute a linear part. Only a tie can require further digits. -/
theorem unequal (h : OrderTwo m (N:ℤ)) (low : max b j < 2^m)
    (peak : Crosses (min b j) (max b j) r)
    (wins : min b j=0 ∨ m-r < 2*(m-(min b j).log2)) :
    OrderTwo (m-r) (residual N b j) := by
  have linear := extra h low peak
  rcases wins with eq|lt
  · rwa [eq,(twin_law h).unit] at linear
  have pay : (2:ℤ)^(m-r+1) ∣ twin N (min b j)-1 := by
    by_cases zero : min b j=0
    · simp [zero,(twin_law h).unit]
    have short := (min_le_max (a:=b) (b:=j)).trans_lt low
    exact dvd_trans (pow_dvd_pow _ lt) (middle h (by omega) short).lower
  simpa only [sub_add_sub_cancel,residual] using linear.add pay

theorem quadratic_wins (h : OrderTwo m (N:ℤ)) (low : max b j < 2^m)
    (peak : Crosses (min b j) (max b j) r)
    (wins : 2*(m-(min b j).log2) < m-r) :
    OrderTwo (2*(m-(min b j).log2)) (residual N b j) := by
  have pos : 0 < min b j := by
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad] at wins
    simp at wins
    omega
  have quad := middle h pos ((min_le_max (a:=b) (b:=j)).trans_lt low)
  simpa only [add_comm (twin N (min b j)-1),sub_add_sub_cancel,residual] using
    quad.add (dvd_trans (pow_dvd_pow _ wins) (extra h low peak).lower)

theorem equal_add {e : ℕ} (one : OrderTwo e A) (two : OrderTwo e B) :
    (2:ℤ)^(e+1) ∣ A+B := by
  obtain ⟨x,hx,odd⟩ := one.factors
  obtain ⟨y,hy,unit⟩ := two.factors
  rw [hx,hy,← mul_add,pow_succ]
  exact mul_dvd_mul (dvd_refl _) (by omega : (2:ℤ) ∣ x+y)

theorem tied (h : OrderTwo m (N:ℤ)) (low : max b j < 2^m)
    (peak : Crosses (min b j) (max b j) r) (pos : 0 < min b j)
    (tie : 2*(m-(min b j).log2)=m-r) :
    (2:ℤ)^(m-r+1) ∣ residual N b j := by
  have quad := middle h pos ((min_le_max (a:=b) (b:=j)).trans_lt low)
  rw [tie] at quad
  simpa only [sub_add_sub_cancel,residual] using equal_add (extra h low peak) quad

end Stripes.Stride
