import Endpoint8

-- A precision result for the specific pivot used in this certificate.
-- This concerns low-bit observations of the pivot, not all possible proofs.
namespace Eight

def pivotValue (i : I) (a : Fin 9) (b : Fin 5) (c : Fin 7) :=
  codes i 0 + codes i (a9 a).succ + codes i (a5 b).succ + codes i (a7 c).succ

set_option maxHeartbeats 4000000 in
theorem lost_at_seventeen : ∀ (i : I) (a : Fin 9) (b : Fin 5) (c : Fin 7),
    pivotValue i a b c % 131072 = 0 ↔
      (i = 1 ∧ (a = 2 ∨ a = 5 ∨ a = 8) ∧ b = 2 ∧ c = 3) := by
  decide +kernel

theorem seventeen_branch :
    seed 1 % 32 = 17 ∧ pivotValue 1 8 2 3 % 262144 = 131072 ∧
    f (17:ℤ) = 315 * 2^23 := by decide +kernel

-- Every one of these pivots is distinguishable from zero at a fixed
-- low-bit precision k exactly when k is at least 18.
theorem pivot_width (k : ℕ) :
    (∀ i a b c, pivotValue i a b c % 2^k ≠ 0) ↔ 18 ≤ k := by
  constructor
  · intro h
    by_contra! e
    have z : pivotValue 1 8 2 3 % 131072 = 0 :=
      (lost_at_seventeen 1 8 2 3).mpr (by decide)
    exact h 1 8 2 3 (Nat.mod_eq_zero_of_dvd (dvd_trans
      (Nat.pow_dvd_pow 2 (show k ≤ 17 by omega)) (Nat.dvd_of_mod_eq_zero z)))
  · intro ge i a b c bad
    exact all_pivots i a b c (Nat.mod_eq_zero_of_dvd (dvd_trans
      (Nat.pow_dvd_pow 2 ge) (Nat.dvd_of_mod_eq_zero bad)))

#print axioms lost_at_seventeen
#print axioms seventeen_branch
#print axioms pivot_width
end Eight
