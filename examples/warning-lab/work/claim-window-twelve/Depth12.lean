import Endpoint12

namespace Twelve

def pivotValue (i : I) (a : Fin 9) (b : Fin 5) (c : Fin 7) (d : Fin 11) :=
  codes i 0 + codes i (a9 a).succ + codes i (a5 b).succ + codes i (a7 c).succ +
    codes i (a11 d).succ

-- At seventeen low bits exactly one of the 41,580 tests sees zero.
-- The number of bits concerns this certificate's projection.
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
theorem isolated_at_seventeen : ∀ (i : I) (a : Fin 9) (b : Fin 5) (c : Fin 7) (d : Fin 11),
    pivotValue i a b c d % 131072 = 0 ↔
    i = 6 ∧ a = 7 ∧ b = 0 ∧ c = 4 ∧ d = 3 := by
  decide +kernel

theorem twenty_five_branch :
    seed 6 % 1024 = 25 ∧ pivotValue 6 7 0 4 3 % 1048576 = 524288 ∧
    (∀ t : Fin 3465, (t.val%9 = 7 ∧ t.val%5 = 0 ∧ t.val%7 = 4 ∧ t.val%11 = 3) ↔ t.val = 25) ∧
    f (25:ℤ) = 467775*2^34 := by decide +kernel

theorem pivot_width (k : ℕ) :
    (∀ i a b c d, pivotValue i a b c d % 2^k ≠ 0) ↔ 20 ≤ k := by
  constructor
  · intro h
    by_contra! e
    have z : pivotValue 6 7 0 4 3 % 524288 = 0 :=
      by decide +kernel
    exact h 6 7 0 4 3 (Nat.mod_eq_zero_of_dvd (dvd_trans
      (Nat.pow_dvd_pow 2 (show k ≤ 19 by omega)) (Nat.dvd_of_mod_eq_zero z)))
  · intro ge i a b c d bad
    exact all_pivots i a b c d (Nat.mod_eq_zero_of_dvd (dvd_trans
      (Nat.pow_dvd_pow 2 ge) (Nat.dvd_of_mod_eq_zero bad)))

-- Exactly this range leaves the 25/25 class alone reading zero.
theorem last_alone (k : ℕ) :
    (∀ (i : I) (a : Fin 9) (b : Fin 5) (c : Fin 7) (d : Fin 11),
      pivotValue i a b c d % 2^k = 0 ↔
        i = 6 ∧ a = 7 ∧ b = 0 ∧ c = 4 ∧ d = 3) ↔ 17 ≤ k ∧ k < 20 := by
  have mon (x j l : ℕ) (le : j ≤ l) (h : x % 2^l = 0) : x % 2^j = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.pow_dvd_pow _ le) (Nat.dvd_of_mod_eq_zero h))
  have last : pivotValue 6 7 0 4 3 % 2^19 = 0 := by decide +kernel
  constructor
  · intro h
    constructor
    · by_contra! bad
      have alt : pivotValue 0 6 0 5 8 % 2^16 = 0 := by decide +kernel
      have := ((h 0 6 0 5 8).mp (mon _ k 16 (by omega) alt)).1
      exact (by decide : (0 : I) ≠ 6) this
    · by_contra! bad
      exact (pivot_width k).mpr bad 6 7 0 4 3 ((h 6 7 0 4 3).mpr (by decide))
  · rintro ⟨lo,hi⟩ i a b c d
    constructor
    · intro h
      exact (isolated_at_seventeen i a b c d).mp (mon _ 17 k lo h)
    · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩
      exact mon _ k 19 (by omega) last

#print axioms last_alone
#print axioms isolated_at_seventeen
#print axioms twenty_five_branch
#print axioms pivot_width
end Twelve
