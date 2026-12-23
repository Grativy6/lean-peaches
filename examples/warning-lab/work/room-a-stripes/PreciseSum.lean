import HighWeights

noncomputable section
namespace Stripes.SquareTest
open Center Finset Slide Expansion
open Moments (high_int)

variable {a b i j N m p q J : ℕ}

theorem two_spare (n : ℕ) (large : 8 ≤ n) : 2*Nat.log 2 n+2 ≤ n := by
  have h (r : ℕ) (low : 3 ≤ r) : 2*r+2 ≤ 2^r := by
    induction r,low using Nat.le_induction with
    | base => decide
    | succ j old ih => rw [pow_succ];omega
  exact (h _ (Nat.le_log_of_pow_le (by decide) (by omega : 2^3 ≤ n))).trans
    (Nat.pow_log_le_self _ (by omega))

theorem term_room (large : 4 ≤ p) (small : i < 2^(p+1)) (diff : i ≠ j)
    (short : q < p+3) (low : q ≤ Nat.log 2 (max i j)) :
    q+2*Nat.log 2 j ≤ p+j ∧
    (0 < j → 1+2*q+Nat.log 2 j ≤ 2*p+j) := by
  by_cases little : j < 2^(p+1)
  · have bound := low.trans_lt (Nat.log_lt_of_lt_pow (by omega) (by omega : max i j < 2^(p+1)))
    by_cases zero : j=0
    · simp [zero];omega
    have := Lift.log_bound (Nat.pos_of_ne_zero zero)
    omega
  have wide := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ p+1)
  have := two_spare j (by omega)
  omega

theorem sharper_term (tiny : b ≤ 1) (start : i ≤ J) (small : J < 2^(p+3))
    (enough : 4 ≤ p) (short : i < 2^(p+1)) (wide : 2*p ≤ i)
    (past : p+3 ≤ m) (positive : 0 < N) (dv : 2^m ∣ N)
    (near : (2:ℤ)^m ∣ (a:ℤ)-i) (dist : High ((a:ℚ)-i) ((m:ℤ)+i-((p:ℤ)+1)))
    (off : j ∈ (range (J+1)).erase i) :
    High ((w (N+b) j:ℚ)/((a:ℚ)-j)-(w b j:ℚ)/((i:ℚ)-j)-
      (N*(slopeWeight b j/((i:ℚ)-j))-((a:ℚ)-i)*((w b j:ℚ)/((i:ℚ)-j)^2)))
      (2*(m:ℤ)-p) := by
  obtain ⟨q,cap,x,y⟩ := off_price start small past near off
  have n : High (N:ℚ) m := by
    rw [← Int.cast_natCast,high_int]
    exact_mod_cast dv
  have div : (2:ℤ)^q ∣ (i:ℤ)-j :=
    high_int.mp (by rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast];exact x.high)
  have diff := (mem_erase.mp off).1.symm
  have size := index_bound diff div
  obtain ⟨one,two⟩ := term_room enough short diff cap size
  have index := (mem_range_succ_iff.mp (mem_erase.mp off).2).trans_lt small
  have first := (strong_weight tiny index past positive dv).div y
  have next : High (((a:ℚ)-i)*N*slopeWeight b j/(((a:ℚ)-j)*((i:ℚ)-j)))
      (2*(m:ℤ)-p) := by
    by_cases zero : j=0
    · simp [zero,High,slopeWeight]
    have := two (by omega)
    exact (((dist.mul n).mul (strong_slope tiny j)).div (y.mul x)).of_le (by omega)
  have last : High ((((a:ℚ)-i)^2*w b j)/(((a:ℚ)-j)*((i:ℚ)-j)^2)) (2*(m:ℤ)-p) := by
    by_cases live : j ≤ b
    · rw [max_eq_left (by omega : j ≤ i)] at size
      have := two_spare i (by omega)
      rw [sq ((a:ℚ)-i)]
      exact (((dist.mul dist).mul (int_high _)).div (y.mul x.sq)).of_le (by omega)
    · simp [High,w,Nat.choose_eq_zero_of_lt (by omega : b < j)]
  rw [fractional_identity x.ne y.ne (by ring)]
  exact ((first.of_le (by omega)).sub next).add last

theorem sharper_sum (low : b ≤ 1) (before : b < i) (start : i ≤ J) (small : J < 2^(p+3))
    (enough : 4 ≤ p) (short : i < 2^(p+1)) (wide : 2*p ≤ i)
    (past : p+3 ≤ m) (positive : 0 < N) (dv : 2^m ∣ N)
    (near : (2:ℤ)^m ∣ (a:ℤ)-i) (dist : High ((a:ℚ)-i) ((m:ℤ)+i-((p:ℤ)+1))) :
    High (regularError a b i J N) (2*(m:ℤ)-p) := by
  rw [regularError,rest,rest,velocity,pad before start,mul_sum,mul_sum,
    ← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib]
  exact High.sum fun _ mem => sharper_term low start small enough short wide past
    positive dv near dist mem

end Stripes.SquareTest
