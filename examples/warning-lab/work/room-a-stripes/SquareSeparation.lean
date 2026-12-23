import MomentOrders

noncomputable section
namespace Stripes.SquareTest
open Center Moments

variable {a b n : ℕ} {C : ℚ}

/-- Cancel a shared rational coefficient without assuming it is an
    integer or a unit. Each congruence has constant term one. -/
theorem compare_squares (left : High (C*(a:ℚ)^2-1) n)
    (right : High (C*(b:ℚ)^2-1) n) :
    (2:ℤ)^n ∣ ((a:ℤ)-b)*((a:ℤ)+b) := by
  have ia : High ((a:ℚ)^2) 0 := by
    have h : High (↑((a:ℤ)^2):ℚ) ((0:ℕ):ℤ) := high_int.mpr (by simp)
    simpa using h
  have ib : High ((b:ℚ)^2) 0 := by
    have h : High (↑((b:ℤ)^2):ℚ) ((0:ℕ):ℤ) := high_int.mpr (by simp)
    simpa using h
  have h := (left.mul ib).sub (right.mul ia)
  rw [add_zero] at h
  rw [← high_int]
  convert h using 1
  push_cast
  ring

theorem small_odd (oddA : Odd a) (oddB : Odd b) (room : a+b < 2^n)
    (meet : (2:ℤ)^(n+1) ∣ ((a:ℤ)-b)*((a:ℤ)+b)) : a=b := by
  have first : (2:ℤ) ∣ (a:ℤ)-b := by obtain ⟨i,h⟩ := oddA;obtain ⟨j,k⟩ := oddB;omega
  have last : (2:ℤ) ∣ (a:ℤ)+b := by obtain ⟨i,h⟩ := oddA;obtain ⟨j,k⟩ := oddB;omega
  have other : ¬(2:ℤ)^2 ∣ (a:ℤ)-b ∨ ¬(2:ℤ)^2 ∣ (a:ℤ)+b := by
    obtain ⟨i,h⟩ := oddA
    omega
  rw [add_comm n 1] at meet
  obtain ⟨i,h⟩ := oddA
  rcases other with l|r
  · have low : OrderTwo 1 ((a:ℤ)-b) := ⟨by simpa using first,l⟩
    have bound := Int.natAbs_dvd_natAbs.mpr (low.cancel_lower meet)
    rw [Int.natAbs_pow] at bound
    have cost := Nat.le_of_dvd (Int.natAbs_pos.mpr (by omega)) bound
    change 2^n ≤ _ at cost
    omega
  · have low : OrderTwo 1 ((a:ℤ)+b) := ⟨by simpa using last,r⟩
    rw [mul_comm] at meet
    by_contra ne
    have bound := Int.natAbs_dvd_natAbs.mpr (low.cancel_lower meet)
    rw [Int.natAbs_pow] at bound
    have cost := Nat.le_of_dvd (Int.natAbs_pos.mpr (by omega)) bound
    change 2^n ≤ _ at cost
    omega

theorem unique_offset (oddA : Odd a) (oddB : Odd b) (room : a+b < 2^n)
    (left : High (C*(a:ℚ)^2-1) (↑(n+1:ℕ)))
    (right : High (C*(b:ℚ)^2-1) (↑(n+1:ℕ))) : a=b :=
  small_odd oddA oddB room (compare_squares left right)

end Stripes.SquareTest
