import examples.paired.Sides
import Mathlib.Data.Nat.Choose.Lucas

/-! Two operational readings of the gcd of the interior of a Pascal row.
The row statements come from Mathlib. The tests of what a reduced fraction
still lets us read come from Sides.lean. -/

namespace Peaches.Sides

def interior (m : ℕ) := (Finset.Icc 1 (m-1)).gcd m.choose

theorem row_base {m : ℕ} (hm : 2 ≤ m) :
    1 < interior m ↔ IsPrimePow m := by
  by_cases h : IsPrimePow m
  · have e : interior m = m.minFac := Choose.gcd_choose_eq_minFac_of_isPrimePow h
    exact iff_of_true (by rw [e]; exact (Nat.minFac_prime (by omega)).one_lt) h
  · have e : interior m = 1 := Choose.gcd_choose_eq_one_of_not_isPrimePow (by omega) h
    simp [e,h]

theorem row_prime {m : ℕ} (hm : 2 ≤ m) :
    interior m = m ↔ m.Prime := by
  constructor
  · intro eq
    have h := (row_base hm).mp (by omega)
    have e : interior m = m.minFac := Choose.gcd_choose_eq_minFac_of_isPrimePow h
    have prime : m.minFac.Prime := Nat.minFac_prime (by omega)
    rwa [← e,eq] at prime
  · intro h
    exact (Choose.gcd_choose_eq_minFac_of_isPrimePow h.isPrimePow).trans h.minFac_eq

/-- Some side is always safe exactly when the row keeps a common prime. -/
theorem pascal_one_side {m : ℕ} (hm : 2 ≤ m) :
    1 < interior m ↔ ∀ u v : ℕ, 0 < u → 0 < v → Nat.Coprime u v →
      Reads m u ∨ Reads m v :=
  (row_base hm).trans (one_side hm)

/-- Every nonmultiple is safe exactly when the row keeps all of m. -/
theorem pascal_any_side {m : ℕ} (hm : 2 ≤ m) :
    interior m = m ↔ ∀ u : ℕ, 0 < u → ¬m ∣ u → Reads m u :=
  (row_prime hm).trans (any_nonmultiple hm)

open Lean in
run_cmd do
  for c in [``row_base,``row_prime,``pascal_one_side,``pascal_any_side] do
    let deps ← collectAxioms c
    for ax in deps do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{c} relies on {ax}"
    logInfo m!"{c} | {deps}"

end Peaches.Sides
