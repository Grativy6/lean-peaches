import CleanPeaches.Translation.SeparateReports
import Mathlib.Tactic

/-! The same 17 eligible rows under different reporting arrangements. -/
open Finset CleanPeaches.OverlapBits CleanPeaches.SeparateReports

namespace CleanPeaches.Seventeen

abbrev A : Finset (Fin 17) := univ

theorem joint_eight (b : ℕ) :
    fitsAt (totals A) (common A) (8,8) b ↔ 4 ≤ b := by
  have h : 8 ≤ #A := by simp [A]
  rw [exact_bits h h, show #A = 17 by simp [A], show price 17 8 8 = 4 by decide]

theorem joint_sixteen (b : ℕ) :
    fitsAt (totals A) (common A) (16,16) b ↔ 1 ≤ b := by
  have h : 16 ≤ #A := by simp [A]
  rw [exact_bits h h, show #A = 17 by simp [A], show price 17 16 16 = 1 by decide]

theorem sides_eight (b c : ℕ) :
    fits A 8 8 b c ↔ 15 ≤ b ∧ 15 ≤ c := by
  have h : 8 < #A := by simp [A]
  have cost : Nat.clog 2 (Nat.choose 17 8) = 15 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide : 8 ≤ 17)]
    decide
  rw [fits_iff (by decide) h (by decide) h, show #A = 17 by simp [A], cost]

theorem sides_sixteen (b c : ℕ) :
    fits A 16 16 b c ↔ 5 ≤ b ∧ 5 ≤ c := by
  have h : 16 < #A := by simp [A]
  have cost : Nat.clog 2 (Nat.choose 17 16) = 5 := by
    rw [show Nat.choose 17 16 = 17 by norm_num]
    decide
  rw [fits_iff (by decide) h (by decide) h, show #A = 17 by simp [A], cost]

end CleanPeaches.Seventeen
