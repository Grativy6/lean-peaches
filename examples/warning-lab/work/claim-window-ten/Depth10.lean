import Endpoint10

namespace Ten

def pivotValue (i : I) (a : Fin 9) (b : Fin 5) (c : Fin 7) :=
  codes i 0 + codes i (a9 a).succ + codes i (a5 b).succ + codes i (a7 c).succ

-- One and only one of the 3150 cases is still indistinguishable
-- from zero after reading fourteen low bits of this certificate.
set_option maxHeartbeats 4000000 in
theorem lost_at_fourteen : ∀ (i : I) (a : Fin 9) (b : Fin 5) (c : Fin 7),
    pivotValue i a b c % 16384 = 0 ↔ i = 4 ∧ a = 3 ∧ b = 1 ∧ c = 0 := by
  decide +kernel

theorem twenty_one_branch :
    seed 4 % 512 = 21 ∧ pivotValue 4 3 1 0 % 32768 = 16384 ∧
    (∀ t : Fin 315, (t.val%9 = 3 ∧ t.val%5 = 1 ∧ t.val%7 = 0) ↔ t.val = 21) ∧
    f (21:ℤ) = 14175*2^28 := by decide +kernel

theorem pivot_width (k : ℕ) :
    (∀ i a b c, pivotValue i a b c % 2^k ≠ 0) ↔ 15 ≤ k := by
  constructor
  · intro h
    by_contra! e
    have z : pivotValue 4 3 1 0 % 16384 = 0 :=
      (lost_at_fourteen 4 3 1 0).mpr (by decide)
    exact h 4 3 1 0 (Nat.mod_eq_zero_of_dvd (dvd_trans
      (Nat.pow_dvd_pow 2 (show k ≤ 14 by omega)) (Nat.dvd_of_mod_eq_zero z)))
  · intro ge i a b c bad
    exact all_pivots i a b c (Nat.mod_eq_zero_of_dvd (dvd_trans
      (Nat.pow_dvd_pow 2 ge) (Nat.dvd_of_mod_eq_zero bad)))

#print axioms lost_at_fourteen
#print axioms twenty_one_branch
#print axioms pivot_width
end Ten
