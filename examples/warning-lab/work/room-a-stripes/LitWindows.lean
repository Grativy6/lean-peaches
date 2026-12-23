import CommonDigits

namespace Stripes.Group3
open Expansion Stripes.Left

variable {m t s r : ℕ}

def lit (m t s r : ℕ) := ∃ j, s < j ∧ j ≤ s+r ∧ atDigit m t j=true

def pass (m t : ℕ) := lit m t 6 7 ∧
  ∀ j < levels m, lit m t (stage (j+1)-1) (j+10)

theorem lit_iff (room : s+r ≤ m) (t : ℕ) : lit m t s r ↔ ¬zeros m t s r := by
  rw [zeros_iff room,lit]
  push Not
  simp

theorem pass_iff (late : 28 ≤ m) (t : ℕ) : pass m t ↔ ¬hold m t := by
  rw [pass,hold,lit_iff (by omega : 6+7 ≤ m)]
  push Not
  apply and_congr_right
  intro _
  exact forall_congr' fun j => forall_congr' fun active => lit_iff (selected late active).2 t

theorem pass_full (late : 28 ≤ m) (fit : t ≤ 2^(m-1)) (ok : pass m t) : Full m t := by
  by_contra loss
  exact (pass_iff late _).mp ok (must_hold late fit loss)

theorem first_stage : stage 1 = 112 := by decide

theorem first_only (below : m < 128) : levels m = 0 := by
  have small : m.log2 < 7 := by
    by_cases z : m=0
    · rw [z];decide
    exact (Nat.log2_lt z).mpr below
  by_contra! bad
  have early := levels_need (by omega : 0 < levels m)
  rw [stage] at early
  omega

theorem next_only (start : 128 ≤ m) (below : m < 2^112) : levels m=1 := by
  have low := (Nat.le_log2 (by omega : m≠0)).mpr (by omega : 2^7 ≤ m)
  have high := (Nat.log2_lt (by omega : m≠0)).mpr below
  have live : 0 < levels m := by
    by_contra! bad
    have := levels_cut m
    rw [Nat.eq_zero_of_le_zero bad,stage] at this
    omega
  by_contra! bad
  have early := levels_need (by omega : 1 < levels m)
  rw [first_stage] at early
  omega

theorem seven_digits (late : 28 ≤ m) (below : m < 128) (fit : t ≤ 2^(m-1))
    (bright : ∃ j, 7 ≤ j ∧ j ≤ 13 ∧ atDigit m t j=true) : Full m t := by
  apply pass_full late fit
  rw [pass,first_only below]
  exact ⟨bright,fun j h => by omega⟩

theorem seventeen_digits (start : 128 ≤ m) (below : m < 2^112)
    (fit : t ≤ 2^(m-1))
    (first : ∃ j, 7 ≤ j ∧ j ≤ 13 ∧ atDigit m t j=true)
    (second : ∃ j, 112 ≤ j ∧ j ≤ 121 ∧ atDigit m t j=true) : Full m t := by
  apply pass_full (by omega) fit
  rw [pass,next_only start below]
  refine ⟨first,?_⟩
  intro j h
  rw [show j=0 by omega,first_stage]
  exact second

end Stripes.Group3
