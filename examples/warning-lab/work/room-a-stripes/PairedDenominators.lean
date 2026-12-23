import CentralDifference
import SpecialPole

namespace Stripes.Expansion
open Window.K

variable {i j b p q v : ℕ}

theorem start_zero (i : ℕ) : ways i 0=1 := by cases i <;> rfl

theorem start_one (i : ℕ) : ways i 1=i+1 := by
  rw [Lift.extra,start_zero,Nat.choose_one_right,add_comm]

theorem size_zero_one (small : b ≤ 1) : ways i b ≤ i+1 := by
  rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
  · rw [start_zero];omega
  · rw [start_one]

theorem low_price (small : b ≤ 1) (cost : 2^v ∣ ways i b) :
    v ≤ Nat.log 2 (i+1) :=
  Nat.le_log_of_pow_le (by decide)
    ((Nat.le_of_dvd (Window.K.positive _ _) cost).trans (size_zero_one small))

theorem cheap (small : b ≤ 1) (cost : 2^v ∣ ways i b)
    (low : i < 2^(p+1)) : v ≤ p+b := by
  rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
  · rw [start_zero] at cost
    have := Nat.le_of_dvd (by decide : 0<1) cost
    have := Nat.lt_two_pow_self (n:=v)
    omega
  · exact (low_price (by decide : 1 ≤ 1) cost).trans
      ((Nat.log_mono_right (by omega : i+1 ≤ 2^(p+1))).trans (Nat.log_pow (by decide) _).le)

theorem index_bound (diff : i ≠ j) (div : (2:ℤ)^q ∣ (i:ℤ)-j) :
    q ≤ Nat.log 2 (max i j) := by
  have pos : 0 < ((i:ℤ)-j).natAbs := Int.natAbs_pos.mpr (by omega)
  have dv := Int.natAbs_dvd_natAbs.mpr div
  rw [Int.natAbs_pow] at dv
  exact Nat.le_log_of_pow_le (by decide) (le_trans
    (show 2^q ≤ ((i:ℤ)-j).natAbs from Nat.le_of_dvd pos dv) (by omega))

/-- When b=1, any common cost divides i+1 and i-j and so divides
    j+1. At b=0 the common cost is zero. -/
theorem overlap (small : b ≤ 1) (cost : 2^v ∣ ways i b)
    (div : (2:ℤ)^q ∣ (i:ℤ)-j) : min v q ≤ Nat.log 2 (j+1) := by
  rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
  · rw [start_zero] at cost
    have := Nat.le_of_dvd (by decide : 0<1) cost
    have := Nat.lt_two_pow_self (n:=v)
    omega
  · rw [start_one] at cost
    have both := dvd_sub
      (dvd_trans (pow_dvd_pow (2:ℤ) (min_le_left v q)) (show (2:ℤ)^v ∣ (i:ℤ)+1 by exact_mod_cast cost))
      (dvd_trans (pow_dvd_pow _ (min_le_right v q)) div)
    rw [show (i:ℤ)+1-((i:ℤ)-j)=(j:ℤ)+1 by ring] at both
    exact Nat.le_log_of_pow_le (by decide) (Nat.le_of_dvd (Nat.succ_pos j) (by exact_mod_cast both))

theorem adjacent (j : ℕ) : Nat.log 2 j+Nat.log 2 (j+1) ≤ j := by
  have hi := Lift.log_bound (show 0 < j+1 by omega)
  by_cases z : j=0
  · simp [z]
  have lo := Lift.log_bound (Nat.pos_of_ne_zero z)
  omega

theorem shared_cost (small : b ≤ 1) (cost : 2^v ∣ ways i b)
    (low : i < 2^(p+1)) (diff : i ≠ j) (div : (2:ℤ)^q ∣ (i:ℤ)-j) :
    q+v+Nat.log 2 j ≤ j+p+b := by
  have pay := cheap small cost low
  have ix := index_bound diff div
  rcases lt_or_gt_of_ne diff with lt|lt
  · rw [max_eq_right lt.le] at ix
    have := Lift.log_bound (show 0 < j by omega)
    omega
  · rw [max_eq_left lt.le] at ix
    have hi := Nat.log_lt_of_lt_pow (by omega : i ≠ 0) low
    have joint := overlap small cost div
    have := adjacent j
    omega

theorem double_cost (small : b ≤ 1) (cost : 2^v ∣ ways i b)
    (big : 1 ≤ p) (old : j ≤ b) (new : b < i) (div : (2:ℤ)^q ∣ (i:ℤ)-j) :
    2*(q+v) ≤ i+j+p+b := by
  have ix := index_bound (by omega : i ≠ j) div
  rw [max_eq_left (by omega : j ≤ i)] at ix
  have first := low_price small cost
  have next := ix.trans (Nat.log_mono_right (show i ≤ i+1 by omega))
  have common := (overlap small cost div).trans (by have := adjacent j;omega :
    Nat.log 2 (j+1) ≤ j)
  have high := Lift.log_bound (show 0 < i+1 by omega)
  omega

end Stripes.Expansion
